-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Cast
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.PageTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Truth on names -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections Arith Simulation
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] (q : Quill R C)
  {X Y : C} (x : Point R)

/-- In name, `Name` denotes `Cast q.JT`. See `FundamentalCurve.Quill.one_beat`, `FundamentalCurve.Quill.Reel.bass`. -/
abbrev Name := Cast q.JT

/-- In name, `sign` denotes `⟨a,q.inc a⟩`. See `FundamentalCurve.Quill.doff`, `FundamentalCurve.Quill.fray`. -/
abbrev sign (a : q.D) : q.Name (q.P a) := ⟨a,q.inc a⟩

/-- In name, `film` denotes `q.F.seq x.rep.F`. See `FundamentalCurve.Quill.stiff`, `FundamentalCurve.Quill.charge_u`. -/
abbrev film := q.F.seq x.rep.F

/-- In name, `ash` denotes `(q.U.map n.f).range.quot`. See `FundamentalCurve.Quill.Reel.bass`, `FundamentalCurve.Quill.ash_joint`. -/
def ash (n : q.Name X) : R.C := (q.U.map n.f).range.quot

variable [Abel C]

/-- In name, `ops` denotes `castOps q.JT`. See `FundamentalCurve.Quill.doff`, `FundamentalCurve.Quill.fray`. -/
abbrev ops := castOps q.JT

/-- Construction for name used in `FundamentalCurve.Quill.face_size`, `FundamentalCurve.Quill.true_size`. -/
def truth : Truth (q.film x) q.ops where
  cut n := (x.rep.F.map (q.U.map n.f)).range
  old _ := rfl
  push g n := by
    change (x.rep.F.map (q.U.map (n.f ≫ₐ _))).range = _
    rw [AF.map_seq,AF.map_seq,Mor.range_seq]
    rfl
  plus n m := splitRange (q.U.seq x.rep.F.toAF) _ _
  both {X Y} n m := by
    change (x.rep.F.map (q.U.map (n.f ⊗ₐ m.f ≫ₐ _))).range = _
    rw [AF.map_seq]
    change (x.rep.F.map (q.U.map n.f ⊗ₐ q.U.map m.f ≫ₐ (q.F.mul X Y).hom)).range = _
    rw [x.rep.F.map_seq, ← (x.rep.F.mul ..).hom_epic.range_seq,← Mor.seq_assoc,
      ← x.rep.F.mul_nat,Mor.seq_assoc,Mor.range_seq,Mor.range_tensor]
    rfl

theorem true_size (n : q.Name X) :
    (q.truth x).size n = len x.rep.D (q.film x X) - x (q.ash n) := by
  change (len x.rep.D).rk (x.rep.F.map (q.U.map n.f)) = _
  rw [x.rk_map_rep,eq_sub_iff_add_eq]
  exact (x.arrow_add (q.U.map n.f).exact_range (Sb.proj_epic _)).trans (x.len_rep _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
