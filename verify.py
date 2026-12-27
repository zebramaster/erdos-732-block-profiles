"""Clean Lean 4.33.1 build, explicit axiom checks, and combined kernel replay."""
import argparse
import concurrent.futures as cf
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Lean"
REPLAY = ROOT / "Replay.lean"
REQUIRED = {"E732.fixed_k_bounds", "E732.fixed_k_limit"}
STANDARD = {"Classical.choice", "propext", "Quot.sound"}
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)")
REPORT = re.compile(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+([\w.]+)")
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|ofReduceBool)\b")


def rel(name, ext=".lean"):
    return Path(*name.split(".")).with_suffix(ext)


def lean_code(data):
    """Blank out comments (including nested doc comments) and string literals."""
    s = data.decode("utf-8-sig")
    tokens = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
    out, start, depth = [], 0, 0
    while start < len(s):
        match = (re.compile(r'/-|-/') if depth else tokens).search(s, start)
        end = match.start() if match else len(s)
        part = s[start:end]
        out.append("\n" * part.count("\n") if depth else part)
        if not match:
            break
        token = match.group()
        if token == "/-":
            depth += 1
        elif token == "-/" and depth:
            depth -= 1
        out.append(" " + "\n" * token.count("\n"))
        start = match.end()
    if depth:
        raise RuntimeError("Unterminated Lean block comment")
    return "".join(out)


def sources(entry="FinalAudit"):
    """Resolve the local import closure, including dotted PNT+ modules."""
    files, graph, reports = {}, {}, {}

    def visit(m):
        if m in files:
            return
        data = files[m] = (SRC / rel(m)).read_bytes()
        code = lean_code(data)
        hit = FORBIDDEN.search(code)
        if hit:
            raise RuntimeError(f"Unexpected token in {m}: {hit.group()}")
        reports[m] = REPORT.findall(code)
        graph[m] = {dep for dep in IMPORT.findall(code)
                    if dep.split(".")[0] != "Mathlib" and dep != "Batteries.Tactic.Lemma"}
        for dep in sorted(graph[m]):
            visit(dep)

    visit(entry)
    if entry == "FinalAudit":
        missing = REQUIRED.difference(reports[entry])
        if missing:
            raise RuntimeError(f"Missing audit entries: {missing}")
    return files, graph, reports


def audit(module, names, log):
    if re.search(r"declaration uses .sorry.", log):
        raise RuntimeError("Lean reported a proof gap in " + module)
    for name in names:
        pat = "'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        hit = re.search(pat, log)
        if not hit:
            raise RuntimeError("Missing axiom report for " + name + " in " + module)
        used = {x.strip() for x in (hit.group(1) or "").split(",") if x.strip()}
        if not used <= STANDARD:
            raise RuntimeError(f"Unexpected axioms in {name}: {used - STANDARD}")


def rebuild(graph, reports, jobs, build):
    done, queue, todo = set(), {}, dict(graph)
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while todo or queue:
            for name in list(todo):
                if todo[name] <= done:
                    queue[pool.submit(build, name)] = name
                    del todo[name]
            if not queue:
                raise RuntimeError("Cyclic dependencies")
            for job in cf.wait(queue, return_when=cf.FIRST_COMPLETED)[0]:
                name = queue.pop(job)
                log = job.result()
                if log.strip():
                    print(log, flush=True)
                audit(name, reports[name], log)
                print("PASS", name, flush=True)
                done.add(name)
    print("PASS axiom audit", sum(map(len, reports.values())), "#print axioms reports", flush=True)


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--packages", type=Path, help="Lake packages directory (otherwise use LEAN_PATH)")
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--per-module", action="store_true", help="add individual leanchecker runs")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--replay-only", action="store_true", help="diagnostic using existing .oleans in Lean/")
    mode.add_argument("--plan", action="store_true", help="list source closure without building")
    args = p.parse_args()
    if args.jobs < 1:
        p.error("--jobs must be positive")
    files, graph, reports = sources()
    replay_src = REPLAY.read_bytes()
    for m in sorted(files):
        print(hashlib.sha256(files[m]).hexdigest(), rel(m).as_posix())
    print(hashlib.sha256(replay_src).hexdigest(), "Replay.lean")
    print("FinalAudit import closure:", len(files), "local modules including",
          sum(m.startswith("PrimeNumberTheoremAnd.") for m in files), "PNT+ modules")
    if args.plan:
        print("FinalAudit #print axioms:", ", ".join(reports["FinalAudit"]))
        return

    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    version = subprocess.check_output([lean, "--version"], encoding="utf-8").strip()
    print(version)
    if "version 4.33.1," not in version:
        raise RuntimeError("Wrong Lean version")
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], encoding="utf-8").strip())
    checker = prefix / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
    if args.packages:
        dirs = sorted(d.resolve() for d in args.packages.glob("*/.lake/build/lib/lean") if d.is_dir())
    else:
        dirs = [Path(f).resolve() for f in os.environ.get("LEAN_PATH", "").split(os.pathsep)
                if f and Path(f).is_dir()]
    deps = [d for d in dirs if not any((d / rel(m, ".olean")).is_file() for m in files)]
    for ext in ["Mathlib", "Batteries.Tactic.Lemma"]:
        if not any((d / rel(ext, ".olean")).is_file() for d in deps):
            raise RuntimeError("Missing compiled dependency: " + ext)

    with tempfile.TemporaryDirectory(prefix="pbd-lean-") as folder:
        d = Path(folder)
        search = [SRC if args.replay_only else d, *deps]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)), LEAN_NUM_THREADS="2")
        flags = [lean, "-j2", "-t0"]

        def run(cmd):
            proc = subprocess.run(cmd, cwd=d, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if proc.returncode:
                print(proc.stdout, flush=True)
                raise RuntimeError(f"{cmd[0]} exited with {proc.returncode} while running {cmd[-1]}")
            return proc.stdout

        def build(m):
            pflags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if m.startswith("PrimeNumberTheoremAnd.") else []
            return run([*flags, *pflags, "-o", str(rel(m, ".olean")), str(rel(m))])

        if args.replay_only:
            print("Diagnostic replay only. Existing .oleans may differ from source.")
            modules = sorted(m for m in files if (SRC / rel(m, ".olean")).is_file())
            for m in sorted(files.keys() - set(modules)):
                print("No existing .olean for", m)
        else:
            modules = sorted(files)
            print("Rebuilding", len(files), "local modules with -t0 and", args.jobs, "workers")
            for m in modules:
                dest = d / rel(m)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(files[m])
            rebuild(graph, reports, args.jobs, build)

        (d / "Replay.lean").write_bytes(replay_src)
        log = run([*flags, "--run", "Replay.lean", *modules])
        print(log, flush=True)
        for marker in ["PASS combined kernel replay", "PASS transitive axiom audit"]:
            if marker not in log:
                raise RuntimeError("Missing replay result: " + marker)
        if args.per_module:
            for m in modules:
                log = run([str(checker), "-v", m])
                if "replaying " + m not in log:
                    raise RuntimeError("Replay not confirmed for " + m)
                print("PASS kernel replay", m)
        for m, data in files.items():
            if (SRC / rel(m)).read_bytes() != data:
                raise RuntimeError("Source changed: " + m)
        if REPLAY.read_bytes() != replay_src:
            raise RuntimeError("Replay.lean changed during verification")
        if not args.replay_only:
            print("PASS clean build", len(modules), "modules")


if __name__ == "__main__":
    main()
