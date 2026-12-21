"""Build the Fourier proof in a fresh directory and audit the compiled results."""
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

os.chdir(Path(__file__).resolve().parent)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TESTS = ["ExternalCheck.answer", "ExternalCheck.critical"]
DEFS = ["Weighted.RealWave", "EPeak.lp", "EPeak.B", "Erdelyi.peak",
        "Erdelyi.ratios", "Erdelyi.best", "Erdelyi.sharp",
        "Weighted.Certificate", "Weighted.Family"]


def run(*args):
    result = subprocess.run(["lean", *args], text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode or "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
        print(result.stdout, flush=True)
        raise RuntimeError(f"Lean check failed for {args}")
    return result.stdout


def check_reports(output, names):
    print(output, flush=True)
    for name in names:
        entries = re.findall(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
        if len(entries) != 1 or not {t.strip() for t in entries[0].split(",")} <= ALLOWED:
            raise ValueError(f"Missing or unexpected axiom report for {name}")


def dependencies():
    names = set(Path("modules.txt").read_text().splitlines())
    if {p.stem for p in Path(".").glob("*.lean")} != names | {"ReplayProject"}:
        raise ValueError("The proof files differ from modules.txt")
    graph = {}
    for name in names:
        src = Path(name + ".lean").read_text()
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", src):
            raise ValueError(f"Review source of {name}")
        imports = set(re.findall(r"^import\s+(\S+)", src, re.M))
        graph[name] = {m for m in imports if m.split(".")[0] != "Mathlib"}
        if not graph[name] <= names:
            raise ValueError(f"Unlisted dependencies of {name} {graph[name] - names}")
    closure = {"Erdelyi"}
    while True:
        extended = closure.union(*(graph[m] for m in closure))
        if extended == closure:
            break
        closure = extended
    if closure != names:
        raise ValueError(f"Unreachable modules {names - closure}")
    return graph


def compile_modules(directory, graph):
    def build(name):
        out = run("-t0", "-o", str(directory / (name + ".olean")), name + ".lean")
        return name, out

    workers = int(os.getenv("JOBS", "3"))
    with cf.ThreadPoolExecutor(max_workers=workers) as pool:
        pending, done, busy = set(graph), set(), set()
        while pending or busy:
            ready = sorted(m for m in pending if graph[m] <= done)
            for name in ready[:workers-len(busy)]:
                pending.remove(name)
                busy.add(pool.submit(build, name))
            if not busy:
                raise ValueError("Dependency cycle")
            finished, busy = cf.wait(busy, return_when=cf.FIRST_COMPLETED)
            for job in finished:
                name, out = job.result()
                done.add(name)
                if "warning:" in out:
                    print(out)
                print(f"PASS {name} ({out.count('warning:')} warnings)", flush=True)


def main():
    version = run("--version")
    print(version, end="", flush=True)
    if "version 4.19.0," not in version:
        raise RuntimeError("Select the Lean release specified by lean-toolchain")
    targets = Path("targets.txt").read_text().splitlines()
    if "Erdelyi.sharp_orders" not in targets or "Weighted.uniform_certificate" not in targets:
        raise ValueError("Missing main proof targets")
    graph = dependencies()
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        os.environ["LEAN_PATH"] = tmp + os.pathsep + os.getenv("LEAN_PATH", "")
        os.environ["LEAN_NUM_THREADS"] = "1"
        compile_modules(directory, graph)
        query = directory / "AuditStatements.lean"
        query.write_text("import Erdelyi\n" +
                         "".join(f"#print {n}\n" for n in DEFS) +
                         "".join(f"#check {n}\n#print axioms {n}\n" for n in targets))
        check_reports(run("-t0", str(query)), targets)
        replay = run("-t0", "--run", "ReplayProject.lean", tmp)
        print(replay, flush=True)
        if any(f"Kernel replay passed for {name}\n" not in replay for name in targets):
            raise ValueError("Incomplete replay")
        check_reports(run("-t0", "tests/Statement.lean"), TESTS)
    print("PASS. Kernel replay, named axiom reports and both statement checks succeeded.")


if __name__ == "__main__":
    main()
