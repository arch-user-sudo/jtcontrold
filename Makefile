CFLAGS ?= -march=native -O2 -Wall -Wextra
CFLAGS += -D_FORTIFY_SOURCE=2 -fstack-protector-strong
LDFLAGS +=

PREFIX ?= /usr/local

all: jtcontrold

jtcontrold: jtcontrold.c
	$(CC) $(CFLAGS) -o $@ $< $(LDFLAGS)

test: jtcontrold
	python3 test_jtcontrold.py ./jtcontrold

clean:
	rm -f jtcontrold

install: jtcontrold
	mkdir -p $(DESTDIR)$(PREFIX)/bin
	cp -f jtcontrold $(DESTDIR)$(PREFIX)/bin
	chmod 755 $(DESTDIR)$(PREFIX)/bin/jtcontrold

uninstall:
	rm -f $(DESTDIR)$(PREFIX)/bin/jtcontrold

.PHONY: all test clean install uninstall
