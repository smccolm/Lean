-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.UFrame.SeqCat
public import OAI.NumberTheory.Langlands.FullSub.FullPre

/-!
# Category of admissible families

Given closure under sum and tensor, which will follow from ordinary slope
convolution. Also generic sequence category `GSeq` (no hypotheses).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith}

/-- In arith lim seq, `GSeq` denotes `U.SeqCat fun i => (R i).G`. See `ArithmeticIntersections.Arith.ALim.g_len`, `ArithmeticIntersections.Arith.ALim.factorG`. -/
abbrev GSeq (U : UFrame I) (R : I → Arith) := U.SeqCat fun i => (R i).G

/-- Conditions for arith lim seq with fields `zero`, `unit`. See `ArithmeticIntersections.Arith.UISeq.ui`, `ArithmeticIntersections.Arith.Good.of_ui`. -/
structure UIClosed (U : UFrame I) (R : I → Arith) : Prop where
  zero : UI U (R := R) (fun _ => 0)
  unit : UI U (fun i => (R i).unit)
  bip {A B : ∀ i, (R i).Bundle} :
    UI U A → UI U B → UI U (fun i => (A i).bip (B i))
  tensor {A B : ∀ i, (R i).Bundle} :
    UI U A → UI U B → UI U (fun i => (A i).tensor (B i))

/-- Construction for arith lim seq used in `ArithmeticIntersections.Arith.UIClosed.gen_bipFrame`, `ArithmeticIntersections.Arith.GoodSeq.promote`. -/
@[instance_reducible]
def UIClosed.sub (h : UIClosed U R) : FullSub (Ac.pi fun i => (R i).B) where
  mem X := UI U X
  zero := h.zero
  add := h.bip

instance (h : UIClosed U R) : h.sub.MulClosed := ⟨h.tensor⟩

instance (h : UIClosed U R) : h.sub.UnitClosed := ⟨h.unit⟩

/-- In arith lim seq, `UISeq` denotes `h.sub.cat`. See `ArithmeticIntersections.Arith.UISeq.ui`, `ArithmeticIntersections.Arith.GoodSeq.lan_sub`. -/
abbrev UISeq (h : UIClosed U R) := h.sub.cat

namespace UISeq

variable {h : UIClosed U R}

/-- In arith lim seq, `of` denotes `⟨A,u⟩`. See `ArithmeticIntersections.Arith.NSeq.incl`, `ArithmeticIntersections.Arith.ALimData.iso`. -/
@[instance_reducible]
def of {A : ∀ i, (R i).Bundle} (h : UIClosed U R) (u : UI U A) : UISeq h := ⟨A,u⟩

/-- In arith lim seq, `bd` denotes `A.1 i`. See `ArithmeticIntersections.Arith.UISeq.ui`, `ArithmeticIntersections.Arith.Passage.source_map`. -/
@[instance_reducible]
def bd (A : UISeq h) (i : I) : (R i).Bundle := A.1 i

/-- Construction for arith lim seq used in `ArithmeticIntersections.Arith.Bridge.Loc.points_mor`, `ArithmeticIntersections.Arith.Bridge.arr`. -/
def mor (A B : UISeq h) (f : ∀ i, Mor (bd A i).obj (bd B i).obj) : Mor A B :=
  Ac.piMor (X := A.1) (Y := B.1) f

theorem ui (A : UISeq h) : UI U (bd A) := A.2

end UISeq

/-- In arith lim seq, `genT` denotes `(U.seqSub _).liftT (h.sub.preT (TFun.piMap fun i => (R i).genT)) fun A => (UISeq.ui A).rank`. See `ArithmeticIntersections.Arith.UIClosed.gen_bipFrame`, `ArithmeticIntersections.Arith.Bridge.loc_left_iff`. -/
@[instance_reducible]
def UIClosed.genT (h : UIClosed U R) : TFun (UISeq h) (GSeq U R) :=
  (U.seqSub _).liftT (h.sub.preT (TFun.piMap fun i => (R i).genT))
    fun A => (UISeq.ui A).rank

/-- In arith lim seq, `gen` denotes `⟨fun i => (A i).gen, u.rank⟩`. See `ArithmeticIntersections.Arith.Tail.edge_bip`, `ArithmeticIntersections.Arith.Tail.edge_cut`. -/
@[instance_reducible]
def UI.gen {A : ∀ i, (R i).Bundle} (u : UI U A) : GSeq U R := ⟨fun i => (A i).gen, u.rank⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
