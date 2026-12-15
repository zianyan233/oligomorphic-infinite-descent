#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec python3 - "$@" <<'PY'
import fcntl, os, pathlib, re, subprocess, sys

with open("/tmp/math-sprint-lean-build.lock", "a") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    commands = [["lean", "--version"], ["lake", "build"],
                ["lake", "env", "lean", "-DautoImplicit=false",
                 "-DwarningAsError=true", "Audit.lean"]]
    if sys.argv[1:] == ["--develop"]:
        commands = [["lake", "env", "lean", "-DautoImplicit=false",
                     "-DwarningAsError=true", "BooleanMoments.lean"]]
    local_prefix = str(pathlib.Path.cwd()) + "/"
    status = 0
    with open("build.log", "w", encoding="utf-8") as log:
        for cmd in commands:
            print("$ " + " ".join(cmd), file=log, flush=True)
            proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            output = proc.stdout.replace(local_prefix, "")
            output = re.sub(r"/(?:Users|home)/[^\s:'\"]+", "<local path>", output)
            print(output, file=log, end="", flush=True)
            status = proc.returncode
            if status:
                break
        print(f"exit={status}", file=log)
    print(pathlib.Path("build.log").read_text(), end="")
    sys.exit(status)
PY
