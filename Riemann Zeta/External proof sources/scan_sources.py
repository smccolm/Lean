"""Scan installed Lean source for proof shortcuts, ignoring nested comments and strings."""
import json
import hashlib
from pathlib import Path
import re

def uncomment(src):
    out=[]
    i=0
    depth=0
    string=False
    while i<len(src):
        ch=src[i]
        token=src[i:i+2]
        if not string and token=="/-":
            depth+=1
            out.append("  ")
            i+=2
            continue
        if depth and token=="-/":
            depth-=1
            out.append("  ")
            i+=2
            continue
        if not depth and not string and token=="--":
            stop=src.find("\n",i)
            if stop<0:
                break
            out.append(" "*(stop-i))
            i=stop
            continue
        if not depth and ch=='"':
            string=not string
            out.append(" ")
        elif string and ch=="\\" and i+1<len(src):
            out.append("  ")
            i+=2
            continue
        else:
            out.append("\n" if ch=="\n" else (" " if depth or string else ch))
        i+=1
    return "".join(out)

pattern=re.compile(r'\b(sorry|sorryAx|admit|native_decide|implemented_by|unsafe)\b|^\s*(?:(?:private|protected|public)\s+)*(?:axiom|constant)\s+|\bset_option\s+(?:linter\.\S+|warningAsError|warn\.sorry)\s+false\b|@\[\s*nolint\b',re.M)

def scan(root,paths):
    findings=[]
    digests={}
    for path in paths:
        relative=path.relative_to(root).as_posix()
        content=path.read_text(encoding="utf-8")
        digests[relative]=hashlib.sha256(content.encode("utf-8")).hexdigest()
        stripped=uncomment(content)
        for match in pattern.finditer(stripped):
            findings.append({"file":relative,"line":stripped.count("\n",0,match.start())+1,"token":match[0].strip()})
    return findings,digests

if __name__=="__main__":
    base=Path(__file__).resolve().parent
    receipt=base/"Verification/lean-source-scan.json"
    if receipt.is_file():
        root=base.parent
        expected=json.loads(receipt.read_text(encoding="utf-8"))["sha256_lf_normalized"]
        paths=[(root/name).resolve(strict=True) for name in expected]
        if any(not path.is_relative_to(root) for path in paths):
            raise SystemExit("Source list contains a path outside the roadmap")
        found,digests=scan(root,paths)
        if digests!=expected:
            raise SystemExit("A delivered Lean source differs from the verification snapshot")
    else:
        root=base/"install/Riemann Zeta"
        if not root.is_dir():
            raise SystemExit("Expected Verification/lean-source-scan.json alongside this script")
        found,digests=scan(root,sorted(root.rglob("*.lean")))
        data={"scope":"Loose Lean files installed by this survey, including standalone audits. Original study archives are separately labeled.",
              "checks":["proof placeholders","unsafe or native shortcuts","project postulates","linter suppression"],
              "files":len(digests),"findings":found,"sha256_lf_normalized":digests}
        (base/"evidence/extra/lean-source-scan.json").write_text(json.dumps(data,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
    print(f"Scanned {len(digests)} Lean files. Found {len(found)} source findings.")
    if found:
        raise SystemExit(json.dumps(found,indent=2))
