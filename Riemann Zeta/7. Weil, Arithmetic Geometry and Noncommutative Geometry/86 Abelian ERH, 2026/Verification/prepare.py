"""Materialize pinned dependencies in a single Lake package graph on Linux."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
RH = "507a75d91d131d627b380df4e32f6e9fb21dd067"
ARTIN = "5263600d910226549b32ed2146871ace6112f79b"
ARTIN_URL = "https://github.com/senamakel/conjectures-lean.git"
RH_URL = "https://github.com/leanprover-community/riemann-hypothesis.git"
LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def output(args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True, encoding="utf-8").strip()


def checkout(path, rev, url, local_source=None):
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "init", "-q", str(path)], check=True)
        subprocess.run(["git", "remote", "add", "origin", url], cwd=path, check=True)
    if subprocess.run(["git", "rev-parse", "--verify", "--quiet", "HEAD"], cwd=path,
                      stdout=subprocess.DEVNULL).returncode:
        source = str(local_source) if local_source is not None and local_source.is_dir() else "origin"
        subprocess.run(["git", "fetch", "-q", "--depth=1", source, rev], cwd=path, check=True)
        subprocess.run(["git", "checkout", "-q", "--detach", rev], cwd=path, check=True)
    if output(["git", "rev-parse", "HEAD"], path) != rev:
        raise RuntimeError(f"Unexpected revision at {path}")


def pristine(path, rev):
    if output(["git", "rev-parse", "HEAD"], path) != rev:
        raise RuntimeError(f"Unexpected revision at {path}")
    if output(["git", "status", "--porcelain", "--untracked-files=normal"], path):
        raise RuntimeError(f"Unexpected source change at {path}")


def link(path, dest):
    if path.exists() or path.is_symlink():
        if path.resolve() != dest.resolve():
            raise RuntimeError(f"Dependency path {path} points elsewhere")
    else:
        path.symlink_to(dest.resolve(), target_is_directory=True)


def checked_patch(path, patch, approved):
    if not output(["git", "status", "--porcelain", "--untracked-files=normal"], path):
        subprocess.run(["git", "apply", str(patch)], cwd=path, check=True)
    changed = set(output(["git", "diff", "--name-only", "HEAD"], path).splitlines())
    if changed != set(approved) or output(["git", "ls-files", "--others", "--exclude-standard"], path):
        raise RuntimeError(f"Unapproved source changes in {path}")
    for name, digest in approved.items():
        if hashlib.sha256((path / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Unexpected patched source: {path / name}")


def prepare():
    os.environ.pop("LEAN_PATH", None)
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    version = output(["lean", "--version"])
    if "version 4.36.0," not in version or LEAN_REV not in version:
        raise RuntimeError(f"Unexpected Lean binary: {version}")
    print(version, flush=True)
    local = ROOT / ".lake/local"
    packages = ROOT / ".lake/packages"
    local.mkdir(parents=True, exist_ok=True)
    packages.mkdir(parents=True, exist_ok=True)
    store = Path(os.environ.get("NODE86_STORE", ROOT / ".lake/dependencies")).resolve()
    rh = store / "rh"
    checkout(rh, RH, RH_URL)
    pristine(rh, RH)
    link(local / "tree", rh)
    root_lock = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    rh_lock = json.loads((rh / "lake-manifest.json").read_bytes())["packages"]
    rh_revs = {p["name"]: p["rev"] for p in rh_lock}
    for p in root_lock:
        if p["name"] in rh_revs and p["rev"] != rh_revs[p["name"]]:
            raise RuntimeError(f"Conflicting dependency pin: {p['name']}")
    if set(rh_revs) != {p["name"] for p in root_lock if p["name"] not in {"Artin", "tree", "Erdos985"}}:
        raise RuntimeError("RH and node dependency inventories differ")
    # For a cold installation restore the pinned source build's compiled inputs.
    # All mathematical checks run on this machine.
    if not (rh / ".lake/build/lib/lean/Main.olean").is_file():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=rh, check=True)
    for p in root_lock:
        name = p["name"]
        if p["type"] == "path":
            continue
        dest = rh / ".lake/packages" / name if name in rh_revs else store / "packages" / name
        if name not in rh_revs:
            old = store / "abelian/.lake/packages" / name
            if old.is_dir() and not dest.exists():
                dest = old
            checkout(dest, p["rev"], p["url"])
        pristine(dest, p["rev"])
        link(packages / name, dest)
    patch = ROOT / "Verification/Artin.patch"
    artin = local / "Artin"
    checkout(artin, ARTIN, ARTIN_URL, store / "abelian/.lake/packages/Artin")
    approved = json.loads((ROOT / "Verification/artin-files.json").read_bytes())
    checked_patch(artin, patch, approved)
    actual = [Path(p).resolve() for p in output(["lake", "env", "printenv", "LEAN_PATH"]).split(os.pathsep)]
    stdlib = Path(output(["lean", "--print-prefix"])) / "lib/lean"
    dependency_dirs = [local / "tree", artin] + [packages / p["name"] for p in root_lock if p["type"] == "git"]
    expected = {(p / ".lake/build/lib/lean").resolve() for p in [ROOT, *dependency_dirs]} | {stdlib.resolve()}
    if set(actual) != expected or len(actual) != len(expected):
        raise RuntimeError(f"Unexpected LEAN_PATH entries: {set(actual) ^ expected}")
    print(f"Verified {len(root_lock)} dependency revisions and every resolved LEAN_PATH directory.", flush=True)
    return rh


if __name__ == "__main__":
    prepare()
