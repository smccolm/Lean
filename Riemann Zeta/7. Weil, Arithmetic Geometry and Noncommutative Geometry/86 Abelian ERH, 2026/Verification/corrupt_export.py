"""Copy a Lean NDJSON export and replace only the final theorem's proof by its type."""
import argparse
import json
from pathlib import Path
import shutil

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("export", type=Path)
parser.add_argument("disposable_copy", type=Path)
args = parser.parse_args()

with args.export.open("rb") as source:
    source.seek(0, 2)
    start = max(0, source.tell() - 8192)
    source.seek(start)
    tail = source.read().rstrip(b"\n")
    offset = tail.rfind(b"\n") + 1
    if start and not offset:
        raise ValueError("Could not locate the final record")
    record = json.loads(tail[offset:])
    theorem = record["thm"]
    old = theorem["value"]
    if old == theorem["type"]:
        raise ValueError("The input already contains the intended mutation")
    theorem["value"] = theorem["type"]
    source.seek(0)
    with args.disposable_copy.open("xb") as output:
        shutil.copyfileobj(source, output)
        output.seek(start + offset)
        output.write(json.dumps(record, separators=(",", ":")).encode() + b"\n")
        output.truncate()
print(f"Only last theorem changed, name ID {theorem['name']}; proof expression {old} -> {theorem['type']}.")
