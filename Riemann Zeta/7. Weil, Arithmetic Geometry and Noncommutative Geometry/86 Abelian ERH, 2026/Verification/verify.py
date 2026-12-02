"""Run node 86 from its default Lake target through local kernel verification."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

from prepare import ROOT, RH, LEAN_REV, checked_patch, checkout, output

CHECKER = "5dc36dc15b7bee891a02406b78a8ac816a47baad"
DIAGNOSTIC = re.compile(r"(?:^|:\s)(?:warning|error)(?:\([^)]*\))?:|Try this:|declaration uses 'sorry'|Found [1-9]\d* errors? in")
FORBIDDEN = re.compile(r"\b(?:sorryAx|sorry|admit|native_decide|implemented_by|unsafe|axiom|trustCompiler|ofReduceBool)\b|^\s*(?:private\s+|protected\s+)?constant\s+", re.M)
NODE_FORBIDDEN = re.compile(r"\b(?:run_tac|extern)\b")


def sha256(path):
    with path.open("rb") as fh:
        return hashlib.file_digest(fh, "sha256").hexdigest()


def stripped(source):
    """Ignore comments and strings while scanning Lean tokens, including nested comments."""
    # A character-level comment walk is only needed when the raw text has a candidate.
    i = 0
    depth = 0
    result = []
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif source.startswith("--", i):
            i = source.find("\n", i)
            if i < 0:
                break
        elif source.startswith("/-", i):
            depth = 1
            result.append(" ")
            i += 2
        elif source[i] == '"':
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            i += 1
            result.append(" ")
        else:
            result.append(source[i])
            i += 1
    return "".join(result)


def scan_sources(rh):
    imports = (ROOT / ".lake/node86-imports.txt").read_text().splitlines()
    roots = {"RH": rh / "src", "Artin": ROOT / ".lake/local/Artin",
             "Erdos985": ROOT / ".lake/packages/Erdos985", "node": ROOT / "Proof"}
    counts = {k: 0 for k in roots}
    for module in [*imports, "Node86"]:
        rel = Path(*module.split(".")).with_suffix(".lean")
        for kind, base in roots.items():
            path = base / rel
            if not path.is_file():
                continue
            counts[kind] += 1
            text = path.read_text(encoding="utf-8")
            if FORBIDDEN.search(text) and (match := FORBIDDEN.search(stripped(text))):
                raise ValueError(f"{path}: prohibited source token {match.group()!r}")
            if kind == "node" and NODE_FORBIDDEN.search(text) and NODE_FORBIDDEN.search(stripped(text)):
                raise ValueError(f"{path}: prohibited runtime proof shortcut")
    if counts["RH"] < 1 or counts["Artin"] < 1 or counts["node"] != len(list((ROOT / "Proof").rglob("*.lean"))):
        raise ValueError(f"Incomplete import coverage: {counts}")
    return counts


def logged(cmd, path, cwd=ROOT, expected=0, stdout=None):
    print("+", " ".join(map(str, cmd)), flush=True)
    with path.open("w", encoding="utf-8") as log:
        run = subprocess.run(cmd, cwd=cwd, stdout=stdout if stdout is not None else log,
                             stderr=log if stdout is not None else subprocess.STDOUT)
    text = path.read_text(encoding="utf-8", errors="replace")
    print(text, end="", flush=True)
    if run.returncode != expected or any(DIAGNOSTIC.search(s) for s in text.splitlines()):
        raise RuntimeError(f"{path.name} failed (exit {run.returncode}, expected {expected})")
    return text


def export(mods, names, dest, log, cwd=ROOT):
    tmp = dest.with_suffix(".partial")
    with tmp.open("wb") as stream:
        logged(["lake", "env", "leanexport", *mods, "--", *names], log, stdout=stream, cwd=cwd)
    tmp.replace(dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, help="fresh directory for this run's logs")
    args = parser.parse_args()
    logs = (args.evidence or ROOT / ".lake/runs" / datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")).resolve()
    logs.mkdir(parents=True, exist_ok=False)
    start = time.monotonic()
    store = Path(os.environ.get("NODE86_STORE", ROOT / ".lake/dependencies")).resolve()
    record = {"status": "RUNNING", "lean": LEAN_REV, "rh": RH, "checker": CHECKER}
    try:
        os.environ.pop("LEAN_PATH", None)
        os.environ["LEAN_ABORT_ON_PANIC"] = "1"
        logged([sys.executable, "-B", str(ROOT / "Verification/prepare.py")], logs / "dependencies.txt")
        rh = store / "rh"
        inventory = json.loads((ROOT / "Sources/source-files.json").read_bytes())
        canonical = json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode()
        if hashlib.sha256(canonical).hexdigest() != "088c4cbe6a887b465b1267efce9355773d9d953a9a3b6a6afc51fa3df7e5f80e":
            raise ValueError("Upstream source inventory differs from its pin")
        for name, digest in inventory["sha256"].items():
            if sha256(ROOT / "Extension" / name) != digest:
                raise ValueError(f"Original source differs from its pin: {name}")
        record["upstream_files"] = len(inventory["sha256"])
        build = logged(["lake", "--wfail", "--fail-fast", "build"], logs / "default-build.txt")
        modules = set(re.findall(r"NODE86_MODULE (\S+)", build))
        owned = {".".join(p.relative_to(ROOT / "Proof").with_suffix("").parts) for p in (ROOT / "Proof").rglob("*.lean")}
        if modules != owned - {"Node86"} or build.count("All linting checks passed!") != 2:
            raise ValueError("Default build omitted a production module or a declaration linter")
        audited = re.findall(r"NODE86_THEOREM (\S+) \[([^\]]*)\]", build)
        count = re.findall(r"NODE86_AUDITED (\d+)", build)
        if len(count) != 1 or int(count[0]) != len(audited) or len({n for n, _ in audited}) != len(audited):
            raise ValueError("Declaration audit output is incomplete or duplicated")
        record.update(theorems=len(audited), source_modules=scan_sources(rh), warnings=0)
        print("Source coverage:", record["source_modules"], flush=True)
        exports = ROOT / ".lake/exports"
        exports.mkdir(parents=True, exist_ok=True)
        requests = {
            "reduction": (["AbelianERH"], ["AbelianERH.abelianERH_of_GRH", "AbelianERH.cyclotomicERH_of_GRH"]),
            "analytic": (["GroundTheory.GlobalFields.TateThesis.DedekindZetaContinuation",
            "Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.ClassFieldRamification.KwHom"],
            ["GroundTheory.Global.differentiableOn_continuedDedekindZeta", "GroundTheory.Global.continuedDedekindZeta_eq", "UpperTheory.V.CF.kwHom"])}
        for key, (modules, names) in requests.items():
            path = exports / (key + ".ndjson")
            export(modules, names, path, logs / (key + "-export.txt"))
            logged(["con-ron", "--verified", "--jobs=6", str(path)], logs / (key + "-kernel.txt"))
            required = [arg for name in names for arg in ("--theorem", name)]
            logged([sys.executable, str(ROOT / "Verification/export_axioms.py"), str(path), *required], logs / (key + "-axioms.txt"))
            record[key + "_sha256"] = sha256(path)
        mutant = logs / "mutant.ndjson"
        logged([sys.executable, str(ROOT / "Verification/corrupt_export.py"), str(exports / "reduction.ndjson"), str(mutant)], logs / "mutation.txt")
        reject = logged(["con-ron", "--verified", "--jobs=6", str(mutant)], logs / "tamper.txt", expected=1)
        if "type mismatch" not in reject or "AbelianERH.cyclotomicERH_of_GRH" not in reject:
            raise ValueError("Incorrect negative-control failure")
        mutant.unlink()
        checker = store / "packages/con-leche"
        checkout(checker, CHECKER, "https://github.com/leanprover/con-leche.git")
        checked_patch(checker, ROOT / "Verification/con-leche.patch", {
            "ConLeche/Verify/Cached/DiscC4.lean": "9a7ad2916f15facd4efd200157cf41ecf42946b9433ad81a93beb785a4b895e7"})
        logged(["lake", "--wfail", "build"], logs / "checker-build.txt", checker)
        record["checker_binary_sha256"] = sha256(checker / ".lake/build/bin/con-leche")
        binary = str(checker / ".lake/build/bin/con-leche")
        grh_target = "LFunction_eq_zero_re"
        # The isolated negative control gives a definition the solution theorem's name
        # but the wrong type. This comparison must reject before the genuine replay.
        fixture = ROOT / ".lake/build/lib/lean/Verification/GrhSignature.olean"
        fixture.parent.mkdir(parents=True, exist_ok=True)
        logged(["lake", "env", "lean", "-o", str(fixture), "Verification/GrhSignature.lean"], logs / "signature-build.txt")
        signature = exports / "signature.ndjson"
        export(["Verification.GrhSignature"], [grh_target], signature, logs / "signature-export.txt")
        spec = exports / "grh-specification.ndjson"
        logged([sys.executable, str(ROOT / "Verification/comparison.py"), str(signature), str(spec)], logs / "signature-specification.txt")
        wrong = logged([binary, "--verified", "--jobs=6", "--compare", str(spec), str(signature)],
                       logs / "wrong-grh-type.txt", expected=1)
        if grh_target not in wrong or "has another type" not in wrong:
            raise ValueError("Incorrect GRH negative-control failure")
        dirs = output(["lake", "env", "printenv", "LEAN_PATH"]).split(os.pathsep)
        search = os.pathsep.join(str(Path(d).resolve()) for d in dirs)
        targets = sorted({name for name, _ in audited} | {grh_target})
        scope = ["--constant=" + name for name in targets]
        native = logged([binary, "--verified", "--jobs=6", "--progress=60s", "--olean",
                         "--search-path=" + search, *scope, "Node86.Endpoint"], logs / "full-kernel.txt")
        accepted = re.search(r"^con-leche: accepted (\d+) declarations \(--verified\)$", native, re.M)
        if not accepted or int(accepted[1]) < len(targets):
            raise ValueError("Incomplete full-kernel receipt")
        record.update(full_kernel_declarations=int(accepted[1]), kernel_targets=targets)
        record["status"] = "PASS"
    except BaseException as exc:
        record.update(status="FAIL", error=str(exc))
        raise
    finally:
        record["elapsed_seconds"] = round(time.monotonic() - start, 1)
        (logs / "result.json").write_text(json.dumps(record, indent=2) + "\n")
        print(json.dumps(record), flush=True)


if __name__ == "__main__":
    main()
