"""Turn only the final proposition definition into an open specification for --compare."""
import json
from pathlib import Path
import sys

source, destination = map(Path, sys.argv[1:])
with source.open("rb") as src, destination.open("wb") as out:
    previous = next(src)
    for line in src:
        out.write(previous)
        previous = line
    declaration = json.loads(previous)["def"]
    if declaration["safety"] != "safe" or declaration["levelParams"]:
        raise ValueError("Unexpected comparison fixture")
    spec = {"axiom": {"isUnsafe": False, "levelParams": [], "name": declaration["name"],
                      "type": declaration["value"]}}
    out.write(json.dumps(spec, separators=(",", ":")).encode() + b"\n")
