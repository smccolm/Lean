-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Stack
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# A drum: grading with centers on a sheet

This defines the centered vertical price of all regularly split cuts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} [Fintype ι] [LinearOrder ι]

variable (S ι) in
/-- Data for drum with fields `s`, `g`. See `FundamentalCurve.Spindle.Lit.cap`, `FundamentalCurve.Spindle.Drum.rng`. -/
structure Drum (X Y : C) where
  /-- Field of `Drum` with type `Sheet S X`. See `FundamentalCurve.Spindle.Drum.stack`, `FundamentalCurve.Spindle.Drum.cash_eq`. -/
  s : Sheet S X
  /-- Field of `Drum` with type `Grading X Y ι`. See `FundamentalCurve.Spindle.Drum.rng`, `FundamentalCurve.Spindle.Drum.stack`. -/
  g : Grading X Y ι
  /-- Field of `Drum` with type `ι → M.Sq s.slot`. See `FundamentalCurve.Spindle.Drum.cash_eq`, `FundamentalCurve.Spindle.Drum.μ_tensor`. -/
  μ : ι → M.Sq s.slot

namespace Drum

variable {X Y : C} (d : Drum S ι X Y)

/-- In drum, `block` denotes `d.g.split.block`. See `FundamentalCurve.Spindle.Drum.rng`, `FundamentalCurve.Spindle.Drum.at_cyl`. -/
abbrev block := d.g.split.block

/-- In drum, `waist` denotes `Belt (d.block i)`. See `FundamentalCurve.Spindle.Drum.Good.lo`, `FundamentalCurve.Spindle.Drum.Good.call`. -/
abbrev waist (i) := Belt (d.block i)

/-- In drum, `atCut` denotes `beltAt d.g.split i`. See `FundamentalCurve.Spindle.Drum.at_cyl`, `FundamentalCurve.Spindle.Drum.at_sup`. -/
abbrev atCut (i) := beltAt d.g.split i

/-- In drum, `hit` denotes `d.s.reg ((d.g.cut i).pull k.val)`. See `FundamentalCurve.Spindle.Drum.Good.lo`, `FundamentalCurve.Spindle.Drum.Good.local_cyl`. -/
def hit (i) (k : d.waist i) :=
  d.s.reg ((d.g.cut i).pull k.val)

/-- In drum, `reg` denotes `d.g.split.Stable K ∧ ∀ i, d.hit i (d.atCut i K)`. See `FundamentalCurve.Spindle.Drum.reg_iff`, `FundamentalCurve.Spindle.Drum.reg_one`. -/
def reg (K : Sb Y) :=
  d.g.split.Stable K ∧ ∀ i, d.hit i (d.atCut i K)

variable [Measured C]

/-- In drum, `bill` denotes `feeCell d.s (d.g.cut i) k.val - rk k • d.μ i`. See `FundamentalCurve.Spindle.Drum.local_bill`, `FundamentalCurve.Spindle.Drum.Good.local_cyl`. -/
def bill (i) (k : d.waist i) :=
  feeCell d.s (d.g.cut i) k.val - rk k • d.μ i

/-- In drum, `cash` denotes `∑ i, d.bill i (d.atCut i K)`. See `FundamentalCurve.Spindle.Drum.cash_eq`, `FundamentalCurve.Spindle.Drum.cash_bot`. -/
def cash (K : Sb Y) :=
  ∑ i, d.bill i (d.atCut i K)

/-- In drum, `localPrice` denotes `(cellPrice d.s (d.g.cut i) (d.block i) P).shift (M.eval (d.μ i) P)`. See `FundamentalCurve.Spindle.Drum.stack`, `FundamentalCurve.Spindle.Drum.Good.call`. -/
def localPrice (P : M.Sq d.s.slot) (i) : Office (d.waist i) :=
  (cellPrice d.s (d.g.cut i) (d.block i) P).shift (M.eval (d.μ i) P)

/-- In drum, `price` denotes `⟨d.reg, fun K => M.eval (d.cash K) P⟩`. See `FundamentalCurve.Spindle.Drum.stack`, `FundamentalCurve.Spindle.Drum.Good.call`. -/
def price (P : M.Sq d.s.slot) : Office (Sb Y) :=
  ⟨d.reg, fun K => M.eval (d.cash K) P⟩

/-- Conditions for drum with fields `board`, `cell`. See `FundamentalCurve.Spindle.Drum.Good.lo`, `FundamentalCurve.Spindle.Drum.Good.bot`. -/
structure Good : Prop where
  board : Board d.s
  cell : ∀ i, Cell d.s (d.g.cut i)
  net : ∀ i, sumCell d.s (d.g.cut i) = rk (d.block i) • d.μ i
  herm : ∀ i, (d.μ i).IsHermitian

lemma local_bill (P : M.Sq d.s.slot) (i) (k : d.waist i) :
    M.eval (d.bill i k) P = (d.localPrice P i).d k := by
  simp only [bill,localPrice,cellPrice, Office.shift, M.sub_eval, M.smul_eval,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_comm]

lemma stack (P : M.Sq d.s.slot) :
    d.price P = Office.stack d.g.split (d.localPrice P) := by
  unfold price Office.stack
  congr 1
  funext K
  simp only [cash, M.sum_eval,LinearMap.sum_apply, d.local_bill]

namespace Good

variable {d} (h : d.Good)
include h

lemma lo (i) : d.hit i ⊥ := by
  rw [hit,RankIcc.val_bot, RelA.pull_bot]
  exact (h.cell i).lo

lemma bot : d.reg ⊥ :=
  ⟨d.g.split.stable_bot, fun i => by rw [atCut,beltAt_bot]; exact h.lo i⟩

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

lemma live_local {P : M.Sq d.s.slot} (hp : M.PSD P) (i) :
    (d.localPrice P i).Live := by
  refine Office.Live.shift ⟨h.lo i, - M.eval (d.s.g (d.g.cut i).ker) P, ?_⟩ _
  intro k hk
  simp only [cellPrice, feeCell,M.sub_eval,LinearMap.sub_apply]
  simpa only [zero_sub] using sub_le_sub_right
    (show M.eval (d.s.g ((d.g.cut i).pull k.val)) P ≤ 0 from Booth.laws.semistable hk hp)
    (M.eval (d.s.g (d.g.cut i).ker) P)

lemma live {P : M.Sq d.s.slot} (hp : M.PSD P) : (d.price P).Live := by
  rw [d.stack]
  exact Office.live_stack (h.live_local hp)

lemma call {P : M.Sq d.s.slot} (hp : M.PSD P) (J : CutTilt (Sb Y))
    (hJ : J.Uses d.reg) (z) :
    (d.price P).call J z =
      ∑ i, (d.localPrice P i).call (J.refMap (d.atCut i)) z := by
  rw [d.stack]
  exact Office.stack_call (h.live_local hp) _ (hJ.mono fun _ x => x.1) _

end Good
end Drum
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
