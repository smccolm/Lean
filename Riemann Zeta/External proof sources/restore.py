"""Fetch and verify the complete pinned upstream archive for a source in Sources.json."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile
import urllib.request

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", help="id from Sources.json")
parser.add_argument("directory", type=Path, help="directory for the verified tar.gz")
args = parser.parse_args()
rows = json.loads(Path(__file__).with_name("Sources.json").read_text(encoding="utf-8"))
for record in rows.copy():
    alternate=record.get("additional_submission")
    if alternate:
        rows.append({"id":record["id"]+"-simple","repo":record["repo"],
                     "revision":alternate["archive_url"].rsplit("/",1)[-1],
                     "bytes":alternate["archive_bytes"],"archive_sha256":alternate["archive_sha256"],
                     "archive_url":alternate["archive_url"]})
row = next((r for r in rows if r["id"] == args.source), None)
if row is None:
    parser.error("Available IDs: " + ", ".join(r["id"] for r in rows))
args.directory.mkdir(parents=True, exist_ok=True)
name = row["repo"].split("/")[-1] + "-" + row["revision"] + ".tar.gz"
destination = args.directory / name
if destination.exists():
    with destination.open("rb") as src:
        if destination.stat().st_size != row["bytes"] or hashlib.file_digest(src, "sha256").hexdigest() != row["archive_sha256"]:
            raise SystemExit(f"Existing file has an unexpected checksum: {destination}")
else:
    request = urllib.request.Request(row["archive_url"], headers={"User-Agent":"roadmap-source-restore"})
    with tempfile.NamedTemporaryFile(dir=args.directory, delete=False) as fp:
        temp = Path(fp.name)
    try:
        digest = hashlib.sha256()
        with urllib.request.urlopen(request, timeout=180) as src, temp.open("wb") as out:
            while block := src.read(1024 * 1024):
                digest.update(block)
                out.write(block)
        if digest.hexdigest() != row["archive_sha256"] or temp.stat().st_size != row["bytes"]:
            raise SystemExit("Downloaded archive did not match the lock")
        temp.replace(destination)
    finally:
        temp.unlink(missing_ok=True)
print(destination)
