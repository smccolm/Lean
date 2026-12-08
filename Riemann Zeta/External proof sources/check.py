"""Replay a documented verification scope against a local upstream package."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PAPERS = {"gaps", "moments", "tan"}
ENDPOINTS = {
    "li": ["li_criterion", "li_coefficients_eq_zero_sum"],
    "lamzouri": ["ZetaZeros.Challenge.thm_simple_numeric", "ZetaZeros.Challenge.thm_distinct_numeric",
                 "ZetaZeros.pairCorrelationFormula"],
}
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
arg = argparse.ArgumentParser(description=__doc__)
arg.add_argument("source", choices=sorted(PAPERS | set(ENDPOINTS) | {"dbn","region","varlamov","spectral","turing","murphy","speiser","curves","hardy"}))
arg.add_argument("package", type=Path, help="unpacked package root containing its toolchain or numerical scripts")
args = arg.parse_args()
root = args.package.resolve(strict=True)

def run(argv, cwd=root):
    proc = subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding="utf-8", errors="replace")
    print(proc.stdout, end="")
    if proc.returncode:
        raise SystemExit(proc.returncode)
    if re.search(r"(?im)^\s*(?:⚠\s+.*|(?:warning|error):|.*?:\d+:\d+: (?:warning|error):)|Try this:|\binformational tactic diagnostic\b|declaration uses ['`]?sorry",proc.stdout):
        raise SystemExit("Diagnostics in the checked scope")
    return proc.stdout

def require_axioms(output, names):
    for name in names:
        found = re.search(re.escape("'"+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",output)
        if found is None:
            if "'"+name+"' does not depend on any axioms" in output:
                continue
            raise SystemExit("Missing axiom output for "+name)
        used = {x.strip() for x in found[1].split(",") if x.strip()}
        if used - ALLOWED:
            raise SystemExit("Unexpected axiom for "+name+": "+str(used-ALLOWED))

with tempfile.TemporaryDirectory(prefix="roadmap-check-") as scratch_name:
    scratch = Path(scratch_name)
    if args.source in PAPERS:
        run(["lake","build"])
        receipt=run(["lake","exe","axioms","--root","Papers"])
        if "0 valid PaperLib megatheorem(s)" not in receipt or "no duplicate declarations" not in receipt:
            raise SystemExit("Expected duplicate and axiom checks are missing")
    elif args.source in ENDPOINTS:
        names=ENDPOINTS[args.source]
        run(["lake","build","Solution"])
        audit=scratch/"EndpointAudit.lean"
        audit.write_text("import Solution\n"+"".join("#print axioms "+n+"\n" for n in names),encoding="utf-8")
        require_axioms(run(["lake","env","lean",str(audit)]),names)
        if args.source=="lamzouri" and (root/"CriticalLineProportions.lean").is_file():
            run(["lake","build","CriticalLineProportions"])
            receipt=run(["lake","env","lean","-DwarningAsError=true","CriticalLineAudit.lean"])
            require_axioms(receipt,["ZetaZeros.riemannVonMangoldt"]+["Roadmap.CriticalLine."+n for n in (
                "simpleOnLineCount_le_onLineCount","onLineCount_le_zeroCount","proportionsExceed_of_lt",
                "ProportionsExceed.liminf","selberg_positive","levinson_one_third","conrey_two_fifths",
                "zeroCount_asymptotic","simple_count_log_lower","hardy_littlewood_linear_lower",
                "open_height_counts","ProportionsExceed.open_height","selberg_open_height_count",
                "hardy_littlewood_open_height_count",
                "bui_conrey_young_41_percent","feng_4128_permyriad","pratt_et_al_five_twelfths")])
    elif args.source=="dbn":
        run(["lake","--no-cache","build"])
        require_axioms(run(["lake","env","lean","Verify.lean"]),["DBN."+n for n in
            ["riemannHypothesis_iff","newman_conjecture_infinite","newman_conjecture","onlyRealZeros_H_iff",
             "deBruijnNewmanConstant_eq_zero","summable_Φ_series","integrableOn_H_integrand"]])
        report=run(["lake","env","lean",str(HERE/"Verification"/"dbn-audit-all.lean")])
        if "PASS: 1148 declarations, 1054 theorems, 63 imported modules" not in report:
            raise SystemExit("Full library inventory differs from the recorded revision")
    elif args.source=="region":
        run(["lake","build","Solution"])
        require_axioms(run(["lake","env","lean","Audit.lean"]),["AlpogeRHCore1.zeroFreeRegion"])
    elif args.source=="hardy":
        modules=["RiemannHypothesisProject.Hardy.CriticalLineZeroInfinitude",
                 "RiemannHypothesisProject.LiCriterion.ZetaBombieriLagariasCriterion"]
        names=["RiemannHypothesisProject.Hardy.nontrivial_criticalLine_zetaZero_set_infinite",
               "RiemannHypothesisProject.ComplexCompactExhaustion.mathlib_RH_iff_fullZetaLiCoefficient_nonneg"]
        run(["lake","build",*modules])
        audit=scratch/"HardyEndpoints.lean"
        audit.write_text("".join("import "+m+"\n" for m in modules)+"".join("#print axioms "+n+"\n" for n in names),encoding="utf-8")
        require_axioms(run(["lake","env","lean",str(audit)]),names)
    elif args.source in {"turing","murphy","speiser","curves"}:
        module,names={
            "turing":("Zeta.Main",["Zeta.riemannHypothesisUpTo_10011","Zeta.simpleZerosUpTo_10011"]),
            "murphy":("DBNNewman",["dbn_newman"]),
            "speiser":("SpeiserRectangles",["Roadmap.Speiser.upper_deriv_ne_zero","Roadmap.Speiser.lower_deriv_ne_zero"]),
            "curves":("RiemannHypothesisCurves.RiemannHypothesisHEC",["riemann_hypothesis_hec"]),
        }[args.source]
        run(["lake","build",module])
        audit=scratch/"RoadmapAudit.lean"
        audit.write_text("import "+module+"\n"+"".join("#print axioms "+n+"\n" for n in names),encoding="utf-8")
        require_axioms(run(["lake","env","lean",str(audit)]),names)
    elif args.source=="varlamov":
        import flint
        if flint.__version__!="0.8.0":
            raise SystemExit("This check requires python-flint 0.8.0")
        data=json.loads(run([sys.executable,str(root/"verify.py")]))
        if data.get("status")!="PASS" or data.get("band_count")!=7:
            raise SystemExit("The seven-band certificate failed")
    else:
        run([sys.executable,str(root/"src"/"replica_zst_80.py")],scratch)
        actual=json.loads((scratch/"replica_zst_80.json").read_text())
        reference=json.loads((root/"results"/"replica_zst_80.json").read_text())
        if actual!=reference or set(actual)!={"13","14"} or any(len(row)!=50 for row in actual.values()):
            raise SystemExit("The 100 recorded numerical values differ")
print("PASS",args.source)
