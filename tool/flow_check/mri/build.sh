#!/bin/sh
# Extract and instrument a fresh MRI tree. Never patch the installed Ruby.
set -eu
archive=${1:?path to ruby-4.1.0-preview2.tar.xz}
dir=${2:?new build directory}
sha=bb628540825971ec4fa3773553e548e7ddf1280061bcd654fc556c6e73ee464a
printf '%s  %s\n' "$sha" "$archive" | sha256sum -c -
mkdir "$dir"
tar -xJf "$archive" --strip-components=1 -C "$dir"
ruby "$(dirname "$0")/instrument.rb" "$dir"
cd "$dir"
./configure --disable-install-doc --disable-yjit --disable-zjit optflags=-O1 debugflags=-g0
make -j3 miniruby
