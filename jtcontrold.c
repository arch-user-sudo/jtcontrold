/*
 * jtcontrold - Wi-Fi bridge between remote control clients and jtlabwc.
 *
 * Runs on every PC that should be controllable.  It listens on a TCP port
 * for line-based commands, forwards the input commands to the local
 * jtlabwc control socket ($XDG_RUNTIME_DIR/jtlabwc-ctl.sock) and answers
 * UDP discovery probes so the Android app can list every PC on the
 * network and connect to the one the user picked.
 *
 * Each daemon identifies its machine with a stable id (derived from
 * /etc/machine-id) plus the hostname, so several PCs answering discovery
 * at once are never mixed up.
 *
 * Protocol (UTF-8, one command per line):
 *   client -> daemon:  AUTH <token>
 *                      pointer move|abs|button|scroll ...
 *                      key <keysym> down|up|tap
 *                      text <utf-8 text>
 *                      hub
 *                      PING
 *   daemon -> client:  JTCONTROL 1 <id> <name> <port> <accent> <auth> <rainbow>
 *                      OK | ERR <reason> | PONG
 *
 * Discovery: broadcast "JTCONTROL-DISCOVER" to UDP port 4713; every PC
 * replies "JTCONTROL-HERE 1 <id> <name> <port> <accent> <rainbow>".
 *
 * The accent and rainbow flag come from the JTLab system files
 * (/etc/jt/accent.conf and /etc/jt/rainbow.conf) so the app matches the
 * desktop theme.
 *
 * Options:
 *   -p PORT   TCP/UDP port (default 4713)
 *   -t TOKEN  require clients to send AUTH TOKEN first
 *   -n NAME   machine name shown in the app (default: hostname)
 *   -b ADDR   bind address for TCP/UDP (default: 0.0.0.0)
 *   -d        daemonize
 *   -h        show help
 * Configuration is also read from ~/.config/jt/jtcontrold.conf:
 *   port=4713
 *   token=
 *   name=
 *   bind=0.0.0.0
 * Command line options override the configuration file.
 */
#define _GNU_SOURCE

#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

#define JTCONTROL_PROTOCOL "1"
#define JTCONTROL_DEFAULT_PORT 4713
#define JTCONTROL_LINE_MAX 1024
#define JTCONTROL_MAX_CLIENTS 16
#define JTCONTROL_NAME_MAX 64
#define JTCONTROL_TOKEN_MAX 128
/* Datagrams handled per poll wake.  Draining the whole kernel queue in one
 * go lets a motion flood starve the TCP clients (keys, buttons, scroll) for
 * as long as the flood lasts; a bounded batch keeps every input fd served
 * on each iteration at the cost of a few more compositor writes. */
#define JTCONTROL_UDP_DRAIN_MAX 64

struct jtcontrol_client {
	int fd;
	bool authed;
	bool local; /* JTLab accent/rainbow feed, not a remote app */
	char session[9]; /* capability for the UDP motion fast path */
	uint32_t peer_addr; /* IPv4 address of the remote app */
	size_t len;
	char buf[JTCONTROL_LINE_MAX];
};

static int jt_port = JTCONTROL_DEFAULT_PORT;
static char jt_token[JTCONTROL_TOKEN_MAX];
static char jt_name[JTCONTROL_NAME_MAX];
static char jt_bind[64] = "0.0.0.0";
static int jt_ctl_fd = -1;
static volatile sig_atomic_t jt_running = 1;
static struct jtcontrol_client jt_clients[JTCONTROL_MAX_CLIENTS];

/* Live accent pushed by JTLab over jtcontrold-ctl.sock; falls back to
 * /etc/jt/accent.conf until the first push. */
static bool jt_accent_set;
static unsigned jt_accent;
static int jt_rainbow_override = -1; /* -1: follow /etc/jt/rainbow.conf */
static int jt_local_fd = -1;
static char jt_local_path[sizeof(((struct sockaddr_un *)0)->sun_path)];

/* -v diagnostics: foreground only, one compact stats line per timeout. */
static bool jt_verbose;
static unsigned long jt_stat_lines;
static unsigned long jt_stat_forwarded;
static unsigned long jt_stat_datagrams;
static unsigned long jt_stat_dropped;
static time_t jt_stat_last;

static void
jt_log(const char *fmt, ...)
{
	if (!jt_verbose) {
		return;
	}
	va_list args;
	va_start(args, fmt);
	fprintf(stderr, "jtcontrold: ");
	vfprintf(stderr, fmt, args);
	fputc('\n', stderr);
	va_end(args);
}

static void
jt_signal_stop(int signal)
{
	(void)signal;
	jt_running = 0;
}

/* C-locale isspace() without the locale table lookup; the daemon never
 * calls setlocale(), so this is exactly what isspace() returns. */
static inline bool
jt_isspace(char c)
{
	return c == ' ' || (c >= '\t' && c <= '\r');
}

static void
jt_trim(char *text)
{
	char *start = text;
	while (*start == ' ' || *start == '\t') {
		start++;
	}
	char *end = start + strlen(start);
	while (end > start) {
		char c = end[-1];
		if (c != ' ' && c != '\t' && c != '\r' && c != '\n') {
			break;
		}
		end--;
	}
	size_t len = (size_t)(end - start);
	if (start != text) {
		memmove(text, start, len);
	}
	text[len] = '\0';
}

/* ------------------------------------------------------------------ */
/* Identity                                                            */
/* ------------------------------------------------------------------ */

static void
jt_identity(char *id, size_t id_size, char *name, size_t name_size)
{
	static char cached_id[16];
	static char cached_name[JTCONTROL_NAME_MAX];
	static bool cached;
	if (!cached) {
		if (jt_name[0]) {
			snprintf(cached_name, sizeof(cached_name), "%s",
				jt_name);
		} else {
			char host[256] = {0};
			if (gethostname(host, sizeof(host) - 1) < 0
					|| !host[0]) {
				snprintf(host, sizeof(host), "jt-pc");
			}
			host[sizeof(host) - 1] = '\0';
			char *dot = strchr(host, '.');
			if (dot) {
				*dot = '\0';
			}
			for (char *p = host; *p; p++) {
				if (*p == ' ' || *p == '\t') {
					*p = '-';
				}
			}
			snprintf(cached_name, sizeof(cached_name), "%s", host);
		}

		cached_id[0] = '\0';
		FILE *file = fopen("/etc/machine-id", "r");
		if (!file) {
			file = fopen("/var/lib/dbus/machine-id", "r");
		}
		if (file) {
			char machine[64] = {0};
			if (fgets(machine, sizeof(machine), file)) {
				size_t used = 0;
				for (size_t i = 0; machine[i]
						&& used < sizeof(cached_id) - 1
						&& used < 12; i++) {
					if (isxdigit((unsigned char)machine[i])) {
						cached_id[used++] = (char)tolower(
							(unsigned char)machine[i]);
					}
				}
				cached_id[used] = '\0';
			}
			fclose(file);
		}
		if (!cached_id[0]) {
			/* Stable fallback: FNV-1a over the machine name. */
			uint32_t hash = 2166136261u;
			for (const char *p = cached_name; *p; p++) {
				hash ^= (uint8_t)*p;
				hash *= 16777619u;
			}
			snprintf(cached_id, sizeof(cached_id), "%08x", hash);
		}
		cached = true;
	}
	snprintf(id, id_size, "%s", cached_id);
	snprintf(name, name_size, "%s", cached_name);
}

/* ------------------------------------------------------------------ */
/* System accent (JTLab)                                               */
/* ------------------------------------------------------------------ */

static bool
jt_read_file(const char *path, char *buf, size_t size)
{
	FILE *file = fopen(path, "r");
	if (!file) {
		return false;
	}
	size_t n = fread(buf, 1, size - 1, file);
	fclose(file);
	buf[n] = '\0';
	return true;
}

static bool
jt_system_accent(char *out, size_t size)
{
	if (jt_accent_set) {
		snprintf(out, size, "#%06X", jt_accent & 0xFFFFFFu);
		return true;
	}
	char buf[256];
	if (!jt_read_file("/etc/jt/accent.conf", buf, sizeof(buf))) {
		return false;
	}
	const char *p = buf;
	while (*p && *p != '#') {
		if (*p == '\n') {
			return false;
		}
		p++;
	}
	if (*p != '#') {
		return false;
	}
	p++;
	for (int i = 0; i < 6; i++) {
		if (!isxdigit((unsigned char)p[i])) {
			return false;
		}
	}
	snprintf(out, size, "#%.6s", p);
	return true;
}

static bool
jt_system_rainbow(void)
{
	if (jt_rainbow_override >= 0) {
		return jt_rainbow_override == 1;
	}
	char buf[512];
	if (!jt_read_file("/etc/jt/rainbow.conf", buf, sizeof(buf))) {
		return false;
	}
	char *saveptr = NULL;
	for (char *line = strtok_r(buf, "\r\n", &saveptr); line;
			line = strtok_r(NULL, "\r\n", &saveptr)) {
		char *equals = strchr(line, '=');
		if (!equals) {
			continue;
		}
		*equals = '\0';
		jt_trim(line);
		char *value = equals + 1;
		jt_trim(value);
		if (strcmp(line, "rainbow")) {
			continue;
		}
		return !strcasecmp(value, "on") || !strcasecmp(value, "true")
			|| !strcmp(value, "1") || !strcasecmp(value, "yes");
	}
	return false;
}

/* ------------------------------------------------------------------ */
/* jtlabwc control socket                                              */
/* ------------------------------------------------------------------ */

static int
jt_ctl_connect(void)
{
	const char *runtime = getenv("XDG_RUNTIME_DIR");
	if (!runtime || !*runtime) {
		runtime = "/tmp";
	}
	int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
	if (fd < 0) {
		return -1;
	}
	struct sockaddr_un addr = { .sun_family = AF_UNIX };
	int n = snprintf(addr.sun_path, sizeof(addr.sun_path),
		"%s/jtlabwc-ctl.sock", runtime);
	if (n < 0 || (size_t)n >= sizeof(addr.sun_path)) {
		close(fd);
		return -1;
	}
	if (connect(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
		close(fd);
		return -1;
	}
	/* Small send buffer: if the compositor ever stalls, drop input
	 * instead of queueing seconds of stale events. */
	int sndbuf = 4096;
	setsockopt(fd, SOL_SOCKET, SO_SNDBUF, &sndbuf, sizeof(sndbuf));
	return fd;
}

static bool
jt_ctl_send(const char *line)
{
	if (jt_ctl_fd < 0) {
		jt_ctl_fd = jt_ctl_connect();
	}
	if (jt_ctl_fd < 0) {
		return false;
	}
	char message[JTCONTROL_LINE_MAX + 2];
	size_t length = strlen(line);
	if (length > sizeof(message) - 2) {
		length = sizeof(message) - 2;
	}
	memcpy(message, line, length);
	message[length++] = '\n';
	ssize_t written = send(jt_ctl_fd, message, length, MSG_NOSIGNAL);
	if (written >= 0 && (size_t)written == length) {
		jt_stat_forwarded++;
	}
	if (written < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
		/* jtlabwc is busy; dropping an input event beats stalling
		 * every client behind it. */
		return true;
	}
	if (written < 0 || (size_t)written != length) {
		close(jt_ctl_fd);
		jt_ctl_fd = jt_ctl_connect();
		if (jt_ctl_fd < 0) {
			return false;
		}
		written = send(jt_ctl_fd, message, length, MSG_NOSIGNAL);
		if (written < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
			return true;
		}
		if (written < 0 || (size_t)written != length) {
			close(jt_ctl_fd);
			jt_ctl_fd = -1;
			return false;
		}
	}
	return true;
}

/* Only input commands are forwarded; the theme/reload commands of the
 * local socket stay local. */
static bool
jt_allowed(const char *line)
{
	switch (line[0]) {
	case 'p':
		return !strncmp(line, "pointer ", 8);
	case 'k':
		return !strncmp(line, "key ", 4);
	case 't':
		return !strncmp(line, "text ", 5);
	case 'h':
		/* Opens the hub; a fixed command, not a remote shell. */
		return !strcmp(line, "hub");
	default:
		return false;
	}
}

/* ------------------------------------------------------------------ */
/* Clients                                                             */
/* ------------------------------------------------------------------ */

static void
jt_client_send(int fd, const char *line)
{
	size_t len = strlen(line);
	ssize_t n = send(fd, line, len, MSG_NOSIGNAL | MSG_DONTWAIT);
	(void)n; /* Replies are advisory; input commands are fire-and-forget. */
}

static void
jt_client_greeting(struct jtcontrol_client *client)
{
	char id[16];
	char name[JTCONTROL_NAME_MAX];
	jt_identity(id, sizeof(id), name, sizeof(name));
	char accent[16] = "-";
	jt_system_accent(accent, sizeof(accent));
	char line[256];
	snprintf(line, sizeof(line),
		"JTCONTROL %s %s %s %d %s %d %d %s\n", JTCONTROL_PROTOCOL,
		id, name, jt_port, accent, jt_token[0] ? 1 : 0,
		jt_system_rainbow() ? 1 : 0, client->session);
	jt_log("client connected, session %s", client->session);
	jt_client_send(client->fd, line);
}

static uint32_t jt_session_state;

static void
jt_session_new(char *out, size_t size)
{
	if (!jt_session_state) {
		jt_session_state =
			(uint32_t)time(NULL) ^ ((uint32_t)getpid() << 16);
		if (!jt_session_state) {
			jt_session_state = 1;
		}
	}
	do {
		jt_session_state ^= jt_session_state << 13;
		jt_session_state ^= jt_session_state >> 17;
		jt_session_state ^= jt_session_state << 5;
	} while (!jt_session_state);
	snprintf(out, size, "%08x", jt_session_state);
}

static bool
jt_session_in_use(const char *session)
{
	for (int i = 0; i < JTCONTROL_MAX_CLIENTS; i++) {
		if (jt_clients[i].fd >= 0 && !jt_clients[i].local
				&& !strcmp(jt_clients[i].session, session)) {
			return true;
		}
	}
	return false;
}

static void
jt_client_close(struct jtcontrol_client *client)
{
	if (client->fd >= 0) {
		close(client->fd);
	}
	client->fd = -1;
	client->len = 0;
}

static void
jt_broadcast(const char *line)
{
	for (int i = 0; i < JTCONTROL_MAX_CLIENTS; i++) {
		if (jt_clients[i].fd < 0 || jt_clients[i].local) {
			continue;
		}
		jt_client_send(jt_clients[i].fd, line);
	}
}

static int
jt_hex_nibble(char c)
{
	if (c >= '0' && c <= '9') {
		return c - '0';
	}
	if (c >= 'a' && c <= 'f') {
		return c - 'a' + 10;
	}
	if (c >= 'A' && c <= 'F') {
		return c - 'A' + 10;
	}
	return -1;
}

static bool
jt_parse_color(const char *text, unsigned *out)
{
	if (*text == '#') {
		text++;
	}
	unsigned value = 0;
	for (int i = 0; i < 6; i++) {
		int nibble = jt_hex_nibble(text[i]);
		if (nibble < 0) {
			return false;
		}
		value = (value << 4) | (unsigned)nibble;
	}
	char end = text[6];
	if (end && end != ' ' && end != '\r' && end != '\n') {
		return false;
	}
	*out = value;
	return true;
}

/* Lines from JTLab on jtcontrold-ctl.sock: "accent #RRGGBB" and
 * "rainbow on|off". They update what greetings/discovery report and are
 * relayed to connected apps immediately. */
static void
jt_local_line(char *line)
{
	if (!strncmp(line, "accent ", 7)) {
		unsigned color;
		if (!jt_parse_color(line + 7, &color)) {
			return;
		}
		jt_accent = color;
		jt_accent_set = true;
		char message[32];
		snprintf(message, sizeof(message), "ACCENT #%06X\n", color);
		jt_broadcast(message);
	} else if (!strncmp(line, "rainbow ", 8)) {
		const char *value = line + 8;
		int on = !strcasecmp(value, "on")
			|| !strcasecmp(value, "true") || !strcmp(value, "1");
		jt_rainbow_override = on;
		jt_broadcast(on ? "RAINBOW on\n" : "RAINBOW off\n");
	}
}

static void
jt_client_line(struct jtcontrol_client *client, char *line)
{
	jt_stat_lines++;
	jt_trim(line);
	if (!*line) {
		return;
	}
	if (client->local) {
		jt_local_line(line);
		return;
	}
	if (!strncmp(line, "AUTH ", 5)) {
		const char *token = line + 5;
		if (!jt_token[0] || !strcmp(token, jt_token)) {
			client->authed = true;
			jt_client_send(client->fd, "OK\n");
		} else {
			jt_client_send(client->fd, "ERR auth\n");
		}
		return;
	}
	if (jt_token[0] && !client->authed) {
		jt_client_send(client->fd, "ERR auth\n");
		return;
	}
	if (!strcmp(line, "PING")) {
		jt_client_send(client->fd, "PONG\n");
		return;
	}
	if (!jt_allowed(line)) {
		jt_client_send(client->fd, "ERR unknown\n");
		return;
	}
	if (!jt_ctl_send(line)) {
		jt_client_send(client->fd, "ERR compositor\n");
	}
}

/* Exact "%.2f" for |value| < 2^31 using integer math: the binary value is
 * scaled by 100 exactly and rounded to the nearest hundredth, ties to
 * even, exactly like printf.  Returns false when the value is outside that
 * range (huge, inf, nan) so the caller can fall back to printf. */
static bool
jt_format_hundredths(char *out, size_t size, double value)
{
	uint64_t bits;
	memcpy(&bits, &value, sizeof(bits));
	bool negative = (bits >> 63) != 0;
	int exponent = (int)((bits >> 52) & 0x7ff);
	uint64_t fraction = bits & ((1ull << 52) - 1);
	if (size < 24 || exponent == 0x7ff) {
		return false; /* inf/nan */
	}
	uint64_t mantissa;
	int exp;
	if (exponent == 0) {
		mantissa = fraction;
		exp = -1074;
	} else {
		mantissa = fraction | (1ull << 52);
		exp = exponent - 1075;
	}
	/* |value| = mantissa * 2^exp; only values below 2^31 are handled. */
	if (exp >= 0) {
		if (exp >= 31 || mantissa >= (1ull << (31 - exp))) {
			return false;
		}
	} else if (exp > -32 && mantissa >= (1ull << (31 - exp))) {
		return false;
	}
	uint64_t scaled = mantissa * 100;
	uint64_t hundredths;
	if (exp >= 0) {
		hundredths = scaled << exp;
	} else {
		int shift = -exp;
		if (shift >= 64) {
			hundredths = 0;
		} else {
			hundredths = scaled >> shift;
			uint64_t rest = scaled & ((1ull << shift) - 1);
			uint64_t divisor = 1ull << shift;
			/* Round to nearest, ties to even. */
			if (rest > divisor - rest
					|| (rest == divisor / 2
						&& (hundredths & 1))) {
				hundredths++;
			}
		}
	}
	char *p = out;
	if (negative) {
		*p++ = '-';
	}
	uint64_t whole = hundredths / 100;
	uint64_t cents = hundredths % 100;
	char digits[20];
	int used = 0;
	do {
		digits[used++] = (char)('0' + whole % 10);
		whole /= 10;
	} while (whole);
	while (used > 0) {
		*p++ = digits[--used];
	}
	*p++ = '.';
	*p++ = (char)('0' + cents / 10);
	*p++ = (char)('0' + cents % 10);
	*p = '\0';
	return true;
}

/* "<command> X Y<suffix>" with %.2f numbers; snprintf covers values the
 * integer path does not handle. */
static void
jt_format_motion(char *out, size_t size, const char *command,
		double x, double y, const char *suffix)
{
	char xs[24];
	char ys[24];
	if (size >= 64 && jt_format_hundredths(xs, sizeof(xs), x)
			&& jt_format_hundredths(ys, sizeof(ys), y)) {
		/* Worst case fits: 14 (command) + 14 + 14 (numbers)
		 * + 7 (suffix) + 2 spaces + NUL = 52. */
		char *p = stpcpy(out, command);
		*p++ = ' ';
		p = stpcpy(p, xs);
		*p++ = ' ';
		p = stpcpy(p, ys);
		stpcpy(p, suffix);
	} else {
		snprintf(out, size, "%s %.2f %.2f%s", command, x, y, suffix);
	}
}

static void
jt_client_flush_motion(double *move_x, double *move_y,
		double *scroll_x, double *scroll_y, bool *pending)
{
	if (!*pending) {
		return;
	}
	char line[64];
	if (*move_x != 0 || *move_y != 0) {
		jt_format_motion(line, sizeof(line), "pointer move",
			*move_x, *move_y, "");
		jt_ctl_send(line);
	}
	if (*scroll_x != 0 || *scroll_y != 0) {
		jt_format_motion(line, sizeof(line), "pointer scroll",
			*scroll_x, *scroll_y, " finger");
		jt_ctl_send(line);
	}
	*move_x = 0;
	*move_y = 0;
	*scroll_x = 0;
	*scroll_y = 0;
	*pending = false;
}

/* "pointer move X Y" / "pointer scroll X Y" -> number of coordinates
 * parsed (0, 1 or 2), same acceptance as sscanf("pointer %*s %lf %lf"). */
static int
jt_delta_scanf(const char *line, double *dx, double *dy)
{
	double scanf_x = 0, scanf_y = 0;
	int parsed = sscanf(line, "pointer %*s %lf %lf", &scanf_x, &scanf_y);
	*dx = scanf_x;
	*dy = scanf_y;
	return parsed;
}

/* strtod() fast path for plain decimals ("12.5", "-0.25"): the shape of
 * every pointer delta.  The value is exact: for a mantissa that fits in a
 * double and a power of ten that is exactly representable, one IEEE
 * division rounds the same exact real number strtod() rounds.  Anything
 * else (exponents, hex floats, inf/nan, huge or very precise numbers)
 * falls back to strtod() so the accepted grammar does not change. */
static double
jt_strtod_fast(const char *text, char **end)
{
	const char *p = text;
	while (jt_isspace(*p)) {
		p++;
	}
	bool neg = false;
	if (*p == '+' || *p == '-') {
		neg = *p == '-';
		p++;
	}
	uint64_t mantissa = 0;
	int digits = 0;
	int fraction = 0;
	while (*p >= '0' && *p <= '9') {
		if (mantissa > (UINT64_MAX - 9) / 10) {
			return strtod(text, end);
		}
		mantissa = mantissa * 10 + (uint64_t)(*p - '0');
		digits++;
		p++;
	}
	if (*p == '.') {
		p++;
		while (*p >= '0' && *p <= '9') {
			if (mantissa > (UINT64_MAX - 9) / 10) {
				return strtod(text, end);
			}
			mantissa = mantissa * 10 + (uint64_t)(*p - '0');
			digits++;
			fraction++;
			p++;
		}
	}
	if (digits == 0 || *p == 'e' || *p == 'E' || *p == 'x' || *p == 'X'
			|| mantissa > (1ULL << 53) || fraction > 22) {
		return strtod(text, end);
	}
	static const double pow10[] = {
		1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11,
		1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21,
		1e22,
	};
	double value = (double)mantissa;
	if (fraction) {
		value /= pow10[fraction];
	}
	*end = (char *)p;
	return neg ? -value : value;
}

static int
jt_parse_delta(const char *line, double *dx, double *dy)
{
	const char *value;
	if (!strncmp(line, "pointer move ", 13)) {
		value = line + 13;
	} else if (!strncmp(line, "pointer scroll ", 15)) {
		value = line + 15;
	} else {
		return 0;
	}
	/* strtod() is much cheaper than sscanf(), but it backtracks over
	 * incomplete numbers ("1e", "0x") that scanf rejects.  Whenever the
	 * number ends in anything but whitespace the input is malformed or
	 * unusual enough to let sscanf() decide. */
	char *end;
	double x = jt_strtod_fast(value, &end);
	if (end == value) {
		return 0;
	}
	if (*end && !jt_isspace(*end)) {
		return jt_delta_scanf(line, dx, dy);
	}
	value = end;
	double y = jt_strtod_fast(value, &end);
	if (end == value) {
		*dx = x;
		return 1;
	}
	if (*end && !jt_isspace(*end)) {
		return jt_delta_scanf(line, dx, dy);
	}
	*dx = x;
	*dy = y;
	return 2;
}

static void
jt_client_process(struct jtcontrol_client *client)
{
	size_t start = 0;
	double move_x = 0, move_y = 0, scroll_x = 0, scroll_y = 0;
	bool pending = false;
	while (start < client->len) {
		char *newline = memchr(client->buf + start, '\n',
			client->len - start);
		if (!newline) {
			break;
		}
		*newline = '\0';
		char *line = client->buf + start;
		start = (size_t)(newline - client->buf) + 1;
		if (!client->local) {
			double dx = 0, dy = 0;
			if (jt_parse_delta(line, &dx, &dy) == 2) {
				if (line[8] == 'm') {
					move_x += dx;
					move_y += dy;
				} else {
					scroll_x += dx;
					scroll_y += dy;
				}
				pending = true;
				continue;
			}
		}
		/* Order matters: a click must see the motion before it. */
		jt_client_flush_motion(&move_x, &move_y,
			&scroll_x, &scroll_y, &pending);
		jt_client_line(client, line);
	}
	jt_client_flush_motion(&move_x, &move_y, &scroll_x, &scroll_y, &pending);
	if (start > 0) {
		client->len -= start;
		memmove(client->buf, client->buf + start, client->len);
	}
	client->buf[client->len] = '\0';
}

static void
jt_client_readable(struct jtcontrol_client *client)
{
	while (true) {
		if (client->len >= sizeof(client->buf) - 1) {
			/* Reject overlong lines instead of executing a
			 * truncated tail as a command. */
			jt_client_send(client->fd, "ERR line\n");
			jt_client_close(client);
			return;
		}
		ssize_t n = recv(client->fd, client->buf + client->len,
			sizeof(client->buf) - client->len - 1, 0);
		if (n == 0) {
			jt_client_close(client);
			return;
		}
		if (n < 0) {
			if (errno == EINTR) {
				continue;
			}
			if (errno == EAGAIN || errno == EWOULDBLOCK) {
				return;
			}
			jt_client_close(client);
			return;
		}
		client->len += (size_t)n;
		client->buf[client->len] = '\0';
		jt_client_process(client);
	}
}

/* ------------------------------------------------------------------ */
/* Sockets                                                             */
/* ------------------------------------------------------------------ */

/* DSCP EF: the AP's Wi-Fi voice queue serves these tiny input packets
 * before best-effort traffic instead of behind it. */
static void
jt_low_latency_mark(int fd)
{
	int tos = 0xB8;
	setsockopt(fd, IPPROTO_IP, IP_TOS, &tos, sizeof(tos));
}

static int
jt_tcp_listen(void)
{
	int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
	if (fd < 0) {
		perror("jtcontrold: socket");
		return -1;
	}
	jt_low_latency_mark(fd);
	int one = 1;
	setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
	struct sockaddr_in addr = {
		.sin_family = AF_INET,
		.sin_port = htons((uint16_t)jt_port),
	};
	if (inet_pton(AF_INET, jt_bind, &addr.sin_addr) != 1) {
		fprintf(stderr, "jtcontrold: invalid bind address %s\n", jt_bind);
		close(fd);
		return -1;
	}
	if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
		perror("jtcontrold: bind tcp");
		close(fd);
		return -1;
	}
	if (listen(fd, 8) < 0) {
		perror("jtcontrold: listen");
		close(fd);
		return -1;
	}
	return fd;
}

static int
jt_udp_bind(void)
{
	int fd = socket(AF_INET, SOCK_DGRAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
	if (fd < 0) {
		perror("jtcontrold: socket udp");
		return -1;
	}
	jt_low_latency_mark(fd);
	int one = 1;
	setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
	setsockopt(fd, SOL_SOCKET, SO_BROADCAST, &one, sizeof(one));
	struct sockaddr_in addr = {
		.sin_family = AF_INET,
		.sin_port = htons((uint16_t)jt_port),
	};
	if (inet_pton(AF_INET, jt_bind, &addr.sin_addr) != 1
			|| bind(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
		perror("jtcontrold: bind udp");
		close(fd);
		return -1;
	}
	return fd;
}

/* Local feed for JTLab: $XDG_RUNTIME_DIR/jtcontrold-ctl.sock receives
 * "accent #RRGGBB" and "rainbow on|off". */
static int
jt_local_listen(void)
{
	const char *runtime = getenv("XDG_RUNTIME_DIR");
	if (!runtime || !*runtime) {
		return -1;
	}
	int n = snprintf(jt_local_path, sizeof(jt_local_path),
		"%s/jtcontrold-ctl.sock", runtime);
	if (n < 0 || (size_t)n >= sizeof(jt_local_path)) {
		jt_local_path[0] = '\0';
		return -1;
	}
	int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
	if (fd < 0) {
		jt_local_path[0] = '\0';
		return -1;
	}
	unlink(jt_local_path);
	struct sockaddr_un addr = { .sun_family = AF_UNIX };
	memcpy(addr.sun_path, jt_local_path, (size_t)n + 1);
	if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0
			|| listen(fd, 4) < 0) {
		close(fd);
		jt_local_path[0] = '\0';
		return -1;
	}
	chmod(jt_local_path, S_IRUSR | S_IWUSR);
	return fd;
}

/* Datagrams on the UDP port:
 *   JTCONTROL-DISCOVER             discovery probe
 *   PING <session>                 liveness probe for the fast path
 *   MOTION <session> <dx> <dy>     pointer motion
 *   SCROLL <session> <dx> <dy>     scroll
 * Everything queued is drained in one go and motion is coalesced, so a burst
 * of small moves becomes one compositor event instead of a kernel queue full
 * of stale deltas. */

/* Copies one word like sscanf("%<size-1>s"): at most size-1 chars, and a
 * word longer than that is left in place after the copied prefix. */
static const char *
jt_word(const char *text, char *out, size_t size)
{
	while (jt_isspace(*text)) {
		text++;
	}
	if (!*text) {
		return NULL;
	}
	size_t used = 0;
	while (*text && !jt_isspace(*text) && used + 1 < size) {
		out[used++] = *text++;
	}
	out[used] = '\0';
	return text;
}

/* Two doubles right after the command words -> number parsed, same
 * acceptance as sscanf("%lf %lf"). */
static int
jt_parse_pair(const char *text, double *dx, double *dy)
{
	const char *value = text;
	char *end;
	double x = jt_strtod_fast(value, &end);
	if (end == value) {
		return 0;
	}
	if (*end && !jt_isspace(*end)) {
		goto slow;
	}
	value = end;
	double y = jt_strtod_fast(value, &end);
	if (end == value) {
		*dx = x;
		return 1;
	}
	if (*end && !jt_isspace(*end)) {
		goto slow;
	}
	*dx = x;
	*dy = y;
	return 2;
slow:
	{
		double slow_x = 0, slow_y = 0;
		int parsed = sscanf(text, "%lf %lf", &slow_x, &slow_y);
		*dx = slow_x;
		*dy = slow_y;
		return parsed;
	}
}

static struct jtcontrol_client *
jt_udp_client(const char *session, const struct sockaddr_in *from)
{
	for (int i = 0; i < JTCONTROL_MAX_CLIENTS; i++) {
		struct jtcontrol_client *client = &jt_clients[i];
		if (client->fd < 0 || client->local) {
			continue;
		}
		if (!strcmp(client->session, session)) {
			return client;
		}
	}
	/* A client may reconnect while datagrams of the old session are
	 * still in flight; with a single connected client the source
	 * address is enough to attribute them. */
	if (!from) {
		return NULL;
	}
	struct jtcontrol_client *only = NULL;
	for (int i = 0; i < JTCONTROL_MAX_CLIENTS; i++) {
		struct jtcontrol_client *client = &jt_clients[i];
		if (client->fd < 0 || client->local) {
			continue;
		}
		if (only) {
			return NULL;
		}
		only = client;
	}
	if (only && only->peer_addr == from->sin_addr.s_addr) {
		return only;
	}
	return NULL;
}

static void
jt_udp_drain(int fd)
{
	double move_x[JTCONTROL_MAX_CLIENTS] = {0};
	double move_y[JTCONTROL_MAX_CLIENTS] = {0};
	double scroll_x[JTCONTROL_MAX_CLIENTS] = {0};
	double scroll_y[JTCONTROL_MAX_CLIENTS] = {0};
	bool touched[JTCONTROL_MAX_CLIENTS] = {false};

	int drained = 0;
	while (drained < JTCONTROL_UDP_DRAIN_MAX) {
		char buf[256];
		struct sockaddr_storage from;
		socklen_t from_len = sizeof(from);
		ssize_t n = recvfrom(fd, buf, sizeof(buf) - 1, 0,
			(struct sockaddr *)&from, &from_len);
		if (n <= 0) {
			break;
		}
		drained++;
		buf[n] = '\0';

		if (!strncmp(buf, "JTCONTROL-DISCOVER", 18)) {
			char id[16];
			char name[JTCONTROL_NAME_MAX];
			jt_identity(id, sizeof(id), name, sizeof(name));
			char accent[16] = "-";
			jt_system_accent(accent, sizeof(accent));
			char reply[256];
			int len = snprintf(reply, sizeof(reply),
				"JTCONTROL-HERE %s %s %s %d %s %d\n",
				JTCONTROL_PROTOCOL, id, name, jt_port,
				accent, jt_system_rainbow() ? 1 : 0);
			if (len > 0) {
				sendto(fd, reply, (size_t)len, 0,
					(struct sockaddr *)&from, from_len);
			}
			continue;
		}

		char type[8];
		char session[16];
		const char *word = jt_word(buf, type, sizeof(type));
		if (word) {
			word = jt_word(word, session, sizeof(session));
		}
		if (!word) {
			continue;
		}
		const struct sockaddr_in *from_in =
			from.ss_family == AF_INET
			? (const struct sockaddr_in *)&from : NULL;
		jt_stat_datagrams++;
		struct jtcontrol_client *client = jt_udp_client(session, from_in);
		if (!client) {
			jt_stat_dropped++;
			jt_log("udp %s session %s dropped (no matching client)", type, session);
			continue;
		}
		int index = (int)(client - jt_clients);

		if (!strcmp(type, "PING")) {
			char reply[32];
			int len = snprintf(reply, sizeof(reply),
				"PONG %s\n", client->session);
			sendto(fd, reply, (size_t)len, 0,
				(struct sockaddr *)&from, from_len);
			continue;
		}

		double dx = 0, dy = 0;
		if (jt_parse_pair(word, &dx, &dy) != 2) {
			continue;
		}
		if (!strcmp(type, "MOTION")) {
			move_x[index] += dx;
			move_y[index] += dy;
			touched[index] = true;
		} else if (!strcmp(type, "SCROLL")) {
			scroll_x[index] += dx;
			scroll_y[index] += dy;
			touched[index] = true;
		}
	}

	for (int i = 0; i < JTCONTROL_MAX_CLIENTS; i++) {
		if (!touched[i]) {
			continue;
		}
		char line[64];
		if (move_x[i] != 0 || move_y[i] != 0) {
			jt_format_motion(line, sizeof(line), "pointer move",
				move_x[i], move_y[i], "");
			jt_ctl_send(line);
		}
		if (scroll_x[i] != 0 || scroll_y[i] != 0) {
			jt_format_motion(line, sizeof(line),
				"pointer scroll", scroll_x[i], scroll_y[i],
				" finger");
			jt_ctl_send(line);
		}
	}
}

/* ------------------------------------------------------------------ */
/* Configuration                                                       */
/* ------------------------------------------------------------------ */

static void
jt_config_load(void)
{
	const char *home = getenv("HOME");
	if (!home || !*home) {
		return;
	}
	char path[512];
	snprintf(path, sizeof(path), "%s/.config/jt/jtcontrold.conf", home);
	FILE *file = fopen(path, "r");
	if (!file) {
		return;
	}
	char line[256];
	while (fgets(line, sizeof(line), file)) {
		jt_trim(line);
		if (!line[0] || line[0] == '#') {
			continue;
		}
		char *equals = strchr(line, '=');
		if (!equals) {
			continue;
		}
		*equals = '\0';
		char *key = line;
		char *value = equals + 1;
		jt_trim(key);
		jt_trim(value);
		if (!strcmp(key, "port")) {
			int port = atoi(value);
			if (port > 0 && port < 65536) {
				jt_port = port;
			}
		} else if (!strcmp(key, "token")) {
			snprintf(jt_token, sizeof(jt_token), "%s", value);
		} else if (!strcmp(key, "name")) {
			snprintf(jt_name, sizeof(jt_name), "%s", value);
		} else if (!strcmp(key, "bind")) {
			snprintf(jt_bind, sizeof(jt_bind), "%s", value);
		}
	}
	fclose(file);
}

static void
jt_usage(const char *program)
{
	fprintf(stderr,
		"usage: %s [-p PORT] [-t TOKEN] [-n NAME] [-b ADDR] [-d] [-v]\n"
		"  -p PORT   TCP/UDP port (default %d)\n"
		"  -t TOKEN  require clients to authenticate with AUTH TOKEN\n"
		"  -n NAME   machine name shown in the app (default: hostname)\n"
		"  -b ADDR   bind address (default 0.0.0.0)\n"
		"  -d        daemonize\n"
		"  -h        show this help\n",
		program, JTCONTROL_DEFAULT_PORT);
}

static void
jt_daemonize(void)
{
	pid_t pid = fork();
	if (pid < 0) {
		exit(EXIT_FAILURE);
	}
	if (pid > 0) {
		exit(EXIT_SUCCESS);
	}
	if (setsid() < 0) {
		exit(EXIT_FAILURE);
	}
	pid = fork();
	if (pid < 0) {
		exit(EXIT_FAILURE);
	}
	if (pid > 0) {
		exit(EXIT_SUCCESS);
	}
	if (chdir("/") < 0) {
		/* Not fatal. */
	}
	int null_fd = open("/dev/null", O_RDWR);
	if (null_fd >= 0) {
		dup2(null_fd, STDIN_FILENO);
		dup2(null_fd, STDOUT_FILENO);
		dup2(null_fd, STDERR_FILENO);
		if (null_fd > STDERR_FILENO) {
			close(null_fd);
		}
	}
}

static int
jt_client_slot(void)
{
	for (int i = 0; i < JTCONTROL_MAX_CLIENTS; i++) {
		if (jt_clients[i].fd < 0) {
			return i;
		}
	}
	return -1;
}

int
main(int argc, char *argv[])
{
	bool daemonize = false;
	jt_config_load();
	int option;
	while ((option = getopt(argc, argv, "p:t:n:b:dhv")) != -1) {
		switch (option) {
		case 'p':
			jt_port = atoi(optarg);
			break;
		case 't':
			snprintf(jt_token, sizeof(jt_token), "%s", optarg);
			break;
		case 'n':
			snprintf(jt_name, sizeof(jt_name), "%s", optarg);
			break;
		case 'b':
			snprintf(jt_bind, sizeof(jt_bind), "%s", optarg);
			break;
		case 'd':
			daemonize = true;
			break;
		case 'v':
			jt_verbose = true;
			break;
		case 'h':
			jt_usage(argv[0]);
			return 0;
		default:
			jt_usage(argv[0]);
			return 1;
		}
	}
	if (jt_port <= 0 || jt_port >= 65536) {
		fprintf(stderr, "jtcontrold: invalid port\n");
		return 1;
	}

	struct sigaction action = { .sa_handler = jt_signal_stop };
	sigemptyset(&action.sa_mask);
	sigaction(SIGINT, &action, NULL);
	sigaction(SIGTERM, &action, NULL);
	signal(SIGPIPE, SIG_IGN);

	int listen_fd = jt_tcp_listen();
	if (listen_fd < 0) {
		return 1;
	}
	int udp_fd = jt_udp_bind();
	if (udp_fd < 0) {
		close(listen_fd);
		return 1;
	}
	jt_local_fd = jt_local_listen();

	char id[16];
	char name[JTCONTROL_NAME_MAX];
	jt_identity(id, sizeof(id), name, sizeof(name));

	if (daemonize) {
		jt_daemonize();
	} else {
		fprintf(stderr, "jtcontrold: %s (%s) on port %d\n",
			name, id, jt_port);
	}

	for (int i = 0; i < JTCONTROL_MAX_CLIENTS; i++) {
		jt_clients[i].fd = -1;
	}

	while (jt_running) {
		struct pollfd fds[JTCONTROL_MAX_CLIENTS + 3];
		int nfds = 0;
		fds[nfds++] = (struct pollfd){ .fd = listen_fd, .events = POLLIN };
		fds[nfds++] = (struct pollfd){ .fd = udp_fd, .events = POLLIN };
		fds[nfds++] = (struct pollfd){ .fd = jt_local_fd, .events = POLLIN };
		const int first_client = nfds;
		int client_index[JTCONTROL_MAX_CLIENTS];
		for (int i = 0; i < JTCONTROL_MAX_CLIENTS; i++) {
			if (jt_clients[i].fd < 0) {
				continue;
			}
			client_index[nfds - first_client] = i;
			fds[nfds++] = (struct pollfd){
				.fd = jt_clients[i].fd, .events = POLLIN };
		}
		int ready = poll(fds, (nfds_t)nfds, jt_verbose ? 1000 : -1);
		if (ready == 0) {
			continue;
		}
		if (jt_verbose) {
			time_t now = time(NULL);
			if (now - jt_stat_last >= 5) {
				jt_stat_last = now;
				jt_log("stats: lines %lu forwarded %lu datagrams %lu dropped %lu",
					jt_stat_lines, jt_stat_forwarded,
					jt_stat_datagrams, jt_stat_dropped);
			}
		}
		if (ready < 0) {
			if (errno == EINTR) {
				continue;
			}
			perror("jtcontrold: poll");
			break;
		}
		if (fds[0].revents & POLLIN) {
			while (true) {
				int fd = accept4(listen_fd, NULL, NULL,
					SOCK_CLOEXEC | SOCK_NONBLOCK);
				if (fd < 0) {
					break;
				}
				jt_low_latency_mark(fd);
				int one = 1;
				setsockopt(fd, IPPROTO_TCP, TCP_NODELAY,
					&one, sizeof(one));
				int slot = jt_client_slot();
				if (slot < 0) {
					close(fd);
					continue;
				}
				struct sockaddr_in peer = {0};
				socklen_t peer_len = sizeof(peer);
				getpeername(fd, (struct sockaddr *)&peer, &peer_len);
				jt_clients[slot] = (struct jtcontrol_client){
					.fd = fd, .peer_addr = peer.sin_addr.s_addr };
				char session[sizeof(jt_clients[slot].session)];
				do {
					jt_session_new(session, sizeof(session));
				} while (jt_session_in_use(session));
				snprintf(jt_clients[slot].session,
					sizeof(jt_clients[slot].session), "%s",
					session);
				jt_client_greeting(&jt_clients[slot]);
			}
		}
		if (fds[1].revents & POLLIN) {
			jt_udp_drain(udp_fd);
		}
		if (jt_local_fd >= 0 && (fds[2].revents & POLLIN)) {
			while (true) {
				int fd = accept4(jt_local_fd, NULL, NULL,
					SOCK_CLOEXEC | SOCK_NONBLOCK);
				if (fd < 0) {
					break;
				}
				int slot = jt_client_slot();
				if (slot < 0) {
					close(fd);
					continue;
				}
				jt_clients[slot] = (struct jtcontrol_client){
					.fd = fd, .authed = true, .local = true };
			}
		}
		for (int i = first_client; i < nfds; i++) {
			if (!(fds[i].revents & (POLLIN | POLLHUP | POLLERR))) {
				continue;
			}
			struct jtcontrol_client *client =
				&jt_clients[client_index[i - first_client]];
			if (client->fd < 0) {
				continue;
			}
			jt_client_readable(client);
		}
	}

	for (int i = 0; i < JTCONTROL_MAX_CLIENTS; i++) {
		if (jt_clients[i].fd >= 0) {
			close(jt_clients[i].fd);
		}
	}
	if (jt_ctl_fd >= 0) {
		close(jt_ctl_fd);
	}
	if (jt_local_fd >= 0) {
		close(jt_local_fd);
	}
	if (jt_local_path[0]) {
		unlink(jt_local_path);
	}
	close(udp_fd);
	close(listen_fd);
	return 0;
}
