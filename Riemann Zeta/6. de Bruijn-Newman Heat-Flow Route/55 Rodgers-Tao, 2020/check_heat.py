"""Check node 55 against the exact RH checkout used by the roadmap."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("rh_project",type=Path,help="built leanprover-community/riemann-hypothesis checkout")
parser.add_argument("--heat-project",type=Path,default=Path(__file__).resolve().parent/"Extension")
parser.add_argument("--proof",type=Path,default=Path(__file__).resolve().with_name("HeatFlowConsequence.lean"))
args=parser.parse_args()
rh=args.rh_project.resolve(strict=True)
heat=args.heat_project.resolve(strict=True)
def output(cmd,cwd):
    return subprocess.check_output(cmd,cwd=cwd,text=True,encoding="utf-8").strip()
expected="507a75d91d131d627b380df4e32f6e9fb21dd067"
if output(["git","rev-parse","HEAD"],rh)!=expected:
    raise SystemExit("The RH checkout differs from the verified revision "+expected)
for project in (rh,heat):
    if (project/"lean-toolchain").read_text().strip()!="leanprover/lean4:v4.36.0":
        raise SystemExit(f"Unexpected Lean version in {project}")
    manifest=json.loads((project/"lake-manifest.json").read_text(encoding="utf-8"))
    mathlib=next(p for p in manifest["packages"] if p["name"]=="mathlib")
    if mathlib["rev"]!="fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
        raise SystemExit(f"Unexpected Mathlib revision in {project}")
lib=rh/".lake/build/lib/lean"
if not (lib/"Main.olean").is_file() or not (heat/".lake/build/lib/lean/Dbn.olean").is_file():
    raise SystemExit("Build Main in the pinned RH checkout and Dbn in the heat-flow package first.")
prefix=Path(output(["lake","env","lean","--print-prefix"],heat))
lean=prefix/"bin"/("lean.exe" if os.name=="nt" else "lean")
paths=output(["lake","env","printenv","LEAN_PATH"],heat) if os.name!="nt" else output(
    ["lake","env","cmd","/d","/c","set LEAN_PATH"],heat).split("=",1)[1]
env=os.environ|{"LEAN_PATH":os.pathsep.join([str(lib),*[str((heat/part).resolve()) for part in paths.split(os.pathsep) if part]])}
proc=subprocess.run([str(lean),str(args.proof.resolve(strict=True))],cwd=heat,env=env,
                    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding="utf-8",errors="replace")
print(proc.stdout,end="")
if proc.returncode or re.search(r"(?im)warning:|error:|Try this:",proc.stdout):
    raise SystemExit("The combined proof did not pass cleanly")
for name in ("deBruijnNewmanConstant_eq_zero","onlyRealZeros_iff"):
    ax=re.search(re.escape("'Roadmap.HeatFlow."+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",proc.stdout)
    if not ax or {s.strip() for s in ax[1].split(",")}-{"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("The combined endpoint did not pass its axiom audit: "+name)
print("PASS combined heat-flow consequences")
