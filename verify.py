"""Rebuild the proof, check axiom dependencies, replay and run the finite tests.

Use Python 3.10+ with assertions enabled. Comparator is a separate check.
"""
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*cmd, quiet=False):
    print("$", " ".join(cmd), flush=True)
    proc = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if not quiet or proc.returncode:
        print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout


def check_module_headers():
    """Palomar checks the whole source tree, including standalone test programs."""
    sources = []
    for directory, dirs, names in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake"})
        for name in sorted(names):
            if name.endswith(".lean") and name != "lakefile.lean":
                path = Path(directory) / name
                require(not path.is_symlink(), f"Unexpected Lean symlink: {path}")
                sources.append(str(path.relative_to(ROOT)))

    # Let Lean distinguish a real header from comments or a later token.
    entries = json.loads(run("lean", "--deps-json", *sources, quiet=True))["imports"]
    require(len(entries) == len(sources), "Incomplete Lean header report")
    for path, entry in zip(sources, entries):
        require(not entry.get("errors"), f"{path}: {entry.get('errors')}")
        require(entry["result"]["isModule"], f"{path}: missing module header")
    print(f"Checked module headers in {len(sources)} Lean files.")


def preflight():
    audit = (ROOT / "Audit.lean").read_text()
    targets = re.findall(r"^#check (\S+)", audit, re.M)
    results = re.findall(r"^#print axioms (\S+)", audit, re.M)
    require(targets and len(set(targets)) == len(targets), "Invalid target list")
    require(len(results) == len(set(results)) and set(targets) <= set(results),
            "Duplicate results or missing targets in Audit.lean")

    config = json.loads((ROOT / "comparator.json").read_text())
    require(config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution"
            and sorted(config["theorem_names"]) == sorted(targets)
            and not config["definition_names"] and sorted(config["permitted_axioms"]) == sorted(STANDARD),
            "Unexpected Comparator configuration")
    challenge = (ROOT / "Challenge.lean").read_text()
    imports = re.findall(r"^(?:public )?import (\S+)", challenge, re.M)
    require(imports and all(m.startswith("Mathlib.") for m in imports),
            "Challenge must import only Mathlib")
    questions = re.findall(r"^(?:theorem|lemma) (\w+)", challenge, re.M)
    require(sorted("Six." + n for n in questions) == sorted(targets)
            and len(re.findall(r"\bsorry\b", challenge)) == len(targets),
            "Unexpected challenge declarations or placeholders")

    # The proof modules each use a single namespace and top-level statements.
    # Replay independently checks these names against compiled declarations.
    modules, public = set(), []
    sources = [*ROOT.glob("*.lean"), *ROOT.glob("Six/*.lean"), *ROOT.glob("Connected/*.lean")]
    for path in sorted(sources):
        text = path.read_text()
        if path.name == "Challenge.lean":
            continue
        require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|implemented_by)\b", text),
                f"Unexpected proof shortcut in {path.name}")
        if path.name in {"Audit.lean", "Replay.lean"}:
            continue
        modules.add(".".join(path.relative_to(ROOT).with_suffix("").parts))
        names = re.findall(r"^(?:public )?(?:theorem|lemma) ([\w'.]+)", text, re.M)
        if names:
            ns = re.findall(r"^namespace (\S+)", text, re.M)
            require(len(ns) == 1, f"Check namespace handling for {path.name}")
            public.extend(ns[0] + "." + name for name in names)
    require(set(public) <= set(results), f"Update Audit.lean for {set(public) - set(results)}")
    require(len(public) == len(set(public)), "Duplicate declaration")
    print(f"Also auditing {len(results)-len(public)} projections and generated equations.")
    print(f"Checked {len(modules)} proof modules, {len(public)} public results and {len(targets)} targets.")
    return modules, set(results)


def audit(public):
    out = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    seen = re.findall(r"'([^']+)' does not depend on any axioms", out)
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
        seen.append(name)
        extra = {a.strip() for a in raw.split(",") if a.strip()} - STANDARD
        require(not extra, f"Unexpected axioms for {name}: {extra}")
    require(sorted(seen) == sorted(public), f"Incomplete axiom report: {set(seen) ^ public}")
    print(f"Axiom audit passed for {len(public)} public results.")


def replay(modules, public):
    out = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Replay.lean")
    imported = set(re.findall(r"^Module (\S+)$", out, re.M))
    checked = set(re.findall(r"^  OK  (\S+)$", out, re.M))
    require("Kernel replay passed." in out and imported == modules,
            f"Missing replay result or module mismatch: {imported ^ modules}")
    require(public <= checked, f"Missing theorems after replay: {public - checked}")
    require(checked == public, f"Unexpected audited declarations: {checked ^ public}")


def compare(log, *cmd):
    out = run(*cmd, quiet=True)
    expected = (ROOT / "checks" / log).read_text()
    require(out == expected and "PASS" in out, f"Output differs from checks/{log}")
    print(out, end="", flush=True)


def finite_tests():
    compare("counts.log", sys.executable, "-B", "checks/check_runner_up.py")
    compare("cutoff_attack.log", sys.executable, "-B", "checks/cutoff_attack.py")
    data = run("lake", "env", "lean", "-DwarningAsError=true", "--run",
               "checks/Intervals.lean", quiet=True)
    t = subprocess.run([sys.executable, "-B", "checks/intervals.py"], cwd=ROOT,
                       input=data, text=True, capture_output=True)
    require(t.returncode == 0 and t.stdout == (ROOT / "checks/intervals.log").read_text(),
            "Interval cross-check failed. " + t.stderr)
    print(t.stdout, end="", flush=True)


if __name__ == "__main__":
    require("version 4.37.0," in run("lean", "--version"), "Use the pinned Lean toolchain")
    check_module_headers()
    modules, public = preflight()
    run("lake", "build")
    run("lake", "build", "Challenge")  # Intentional placeholders in the specification only.
    audit(public)
    out = run("lake", "env", "lean", "-DwarningAsError=true", "checks/Alignment.lean")
    require("Alignment.draft" in out and "sorryAx" not in out, "Draft alignment failed")
    finite_tests()
    replay(modules, public)
    print("All local checks passed. Run Comparator separately.")
