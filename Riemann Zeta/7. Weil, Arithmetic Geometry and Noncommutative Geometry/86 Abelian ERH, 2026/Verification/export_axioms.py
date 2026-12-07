"""Check the actual axiom declarations and requested theorem names in a Lean export."""
import argparse
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("export", type=Path)
parser.add_argument("--theorem", action="append", default=[])
args = parser.parse_args()
allowed = {"Classical.choice", "Quot.sound", "propext"}
wanted = set(args.theorem)
prefixes = set()
for name in allowed | wanted:
    segments = name.split(".")
    prefixes.update(".".join(segments[:i]) for i in range(1, len(segments) + 1))

# Only ancestors of a required name need to be retained, even for a multi-GB proof.
labels = {0: ""}
theorems = set()
axioms = []
with args.export.open("rb") as stream:
    header = json.loads(next(stream))["meta"]
    if header["lean"]["githash"] != "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9":
        raise SystemExit("Export produced by a different Lean build")
    for line in stream:
        if b'"in"' in line and b'"str"' in line:
            rec = json.loads(line)
            part = rec["str"]
            parent = labels.get(part["pre"])
            if parent is not None:
                full = parent + "." + part["str"] if parent else part["str"]
                if full in prefixes:
                    labels[rec["in"]] = full
        elif line.startswith(b'{"axiom":'):
            ax = json.loads(line)["axiom"]
            name = labels.get(ax["name"])
            if ax["isUnsafe"] or name not in allowed:
                raise SystemExit(f"Unexpected axiom at name ID {ax['name']}")
            axioms.append(name)
        elif wanted and line.startswith(b'{"thm":'):
            name = labels.get(json.loads(line)["thm"]["name"])
            if name in wanted:
                theorems.add(name)
if sorted(axioms) != sorted(allowed):
    raise SystemExit(f"Unexpected axiom inventory: {axioms}")
if theorems != wanted:
    raise SystemExit(f"Missing theorem declarations: {wanted - theorems}")
print(f"{args.export.name} axioms: {', '.join(sorted(axioms))}")
print(f"Verified theorem declarations: {', '.join(sorted(theorems))}")
