#!/bin/sh
# Recheck only the source-complete Boolean Q3 annex, independent of the older 4.36.0 proof.
# Requires a preinstalled official Lean 4.33.1 and standard GNU sha256sum.
set -eu
: "${LEAN_BIN:?Set LEAN_BIN to the preinstalled Lean 4.33.1 executable}"
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd -- "$here"
v=$("$LEAN_BIN" --version)
printf '%s\n' "$v"
case "$v" in
  *4.33.1*819816b2e0a3bf405af45ae5c7af2491d8f5bee6*) ;;
  *) printf '%s\n' 'Expected Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6' >&2; exit 70 ;;
esac
printf '%s  %s\n' '26215899fb4de18e43c5020960dec771886df87daecc5e1b52c683ffd38975ce' BooleanQ3SourceComplete.lean | sha256sum -c -
unset LEAN_PATH LEAN_SRC_PATH
exec "$LEAN_BIN" --stdin --memory=1800 --threads=1 < BooleanQ3SourceComplete.lean
