-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Data.EReal.Basic

/-!
# Arithmetic categories and bundles

Basic definitions (Paper 1, Part I).

* `R : Arith` arithmetic category, Def. `amb:coherent`; to include standing metric/usc
  hypotheses of `amb:cuts` also use `[Coherent R]` from Metric.
* `A : R.Bundle` bundle; write `A.obj : R.C` and `A.gen : R.G`.
* `A.Cut` generic cuts (`Sb A.gen`), with degree `A.d`.
* For integral arrows use `Mor A.obj B.obj`. `A.map B` to generic arrows
  `Mor A.gen B.gen`; predicate `A.Integral B` on generic arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

/-- Detect maps into X. Used on the generic-fiber functor to express that X has no nonzero
torsion subobject: a map is generically zero iff its image is torsion. -/
def DetectInto {C G : Ac} (F : AF C G) (X : C) : Prop :=
  ∀ ⦃T⦄ ⦃f : Mor T X⦄, F.map f = 0 → f = 0

/-- Definition `amb:coherent` of Paper 1. For the metric hypotheses use `Coherent`. -/
structure Arith where
  /-- Field of `Arith` with type `Ac.{0}`. See `ArithmeticIntersections.Arith.rk_sb`, `ArithmeticIntersections.Arith.rk_bip`. -/
  C : Ac.{0}
  /-- Field of `Arith` with type `Ac.{0}`. See `ArithmeticIntersections.Arith.full_gb`, `ArithmeticIntersections.Arith.full_ng`. -/
  G : Ac.{0}
  [abelC : Abel C]
  [abelG : Abel G]
  [qlinearC : QLinear C]
  [qlinearG : QLinear G]
  [tensorC : Tensor C]
  [tensorG : Tensor G]
  /-- Field of `Arith` with type `TFun C G`. See `ArithmeticIntersections.Arith.Bundle.η_unit`, `ArithmeticIntersections.Arith.Bundle.tensor_map_eq`. -/
  ηT : TFun C G
  exact : ηT.toAF.Exact
  rightExact_left : ∀ X : C, (tLeft X).RightExact
  exact_leftG : ∀ P : G, (tLeft P).Exact
  /-- Field of `Arith` with type `C → ℝ`. See `ArithmeticIntersections.Arith.rk_sb`, `ArithmeticIntersections.Arith.deg_bip`. -/
  deg : C → ℝ
  /-- Field of `Arith` with type `G → ℝ`. See `ArithmeticIntersections.Arith.rank_bip`, `ArithmeticIntersections.Arith.rank_iso`. -/
  rank : G → ℝ
  rank_exact : ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ShortExactA f g →
    rank Y = rank X + rank Z
  rank_pos : ∀ ⦃P⦄, ¬ IsZeroA P → 0 < rank P
  rank_unit : rank (tUnit G) = 1
  rank_tensor : ∀ P Q, rank (P ⊗ₒ Q) = rank P * rank Q
  deg_exact : ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ShortExactA f g →
    deg Y = deg X + deg Z
  tors_max' : ∀ X : C, ∃ U : Sb X, IsZeroA (ηT U.obj) ∧
    ∀ V : Sb X, IsZeroA (ηT V.obj) → V ≤ U
  cover' : ∀ X : C, ∃ (A : C) (p : Mor A X), DetectInto ηT.toAF A ∧ p.Epic
  unit_bundle' : DetectInto ηT.toAF (tUnit C)
  deg_pos' : ∀ X : C, IsZeroA (ηT X) → ¬ IsZeroA X → 0 < deg X
  exact_left' : ∀ A, DetectInto ηT.toAF A → (tLeft A).Exact
  bundle_tensor' : ∀ A B, DetectInto ηT.toAF A → DetectInto ηT.toAF B →
    DetectInto ηT.toAF (A ⊗ₒ B)
  deg_tensor' : ∀ A X, DetectInto ηT.toAF A →
    deg (A ⊗ₒ X) = rank (ηT A) * deg X + deg A * rank (ηT X)

namespace Arith

attribute [instance] abelC abelG qlinearC qlinearG tensorC tensorG
attribute [simp] rank_unit rank_tensor

variable {R : Arith}

/-- Generic fiber. -/
abbrev η (R : Arith) : AF R.C R.G := R.ηT.toAF

/-- Generic rank. -/
protected def rk (R : Arith) (X : R.C) := R.rank (R.η X)

/-- Torsion, i.e., rank zero. -/
class IsTorsion (X : R.C) : Prop where
  zero : IsZeroA (R.η X)

/-- Has no nonzero torsion subobject; formulated here as detection by generic fiber. -/
class IsBundle (X : R.C) : Prop where
  detectInto : DetectInto R.η X

theorem IsBundle.detect {X Y : R.C} [IsBundle Y] {f : Mor X Y} (h : R.η.map f = 0) :
    f = 0 := IsBundle.detectInto h

instance : IsBundle (0 : R.C) := ⟨fun _ f _ => (IsZeroA.zero _).eq_to f⟩
instance : IsBundle (tUnit R.C) := ⟨R.unit_bundle'⟩

instance {X Y : R.C} [hx : IsBundle X] [hy : IsBundle Y] : IsBundle (X ⊗ₒ Y) :=
  ⟨R.bundle_tensor' X Y hx.detectInto hy.detectInto⟩

instance {X Y : R.C} [IsBundle X] [IsBundle Y] : IsBundle (bip X Y) := by
  constructor
  intro T f hf
  apply bip.ext_in
  all_goals rw [Mor.zero_seq]; apply IsBundle.detect; simp [hf]

/-- Bundle with a specified identification of its generic fiber. This lets us
control definitional equality on the generic side. -/
structure Bundle (R : Arith) where
  /-- Field of `Bundle` with type `R.C`. See `ArithmeticIntersections.Arith.Bundle.d_le`, `ArithmeticIntersections.Arith.Bundle.map_hn`. -/
  obj : R.C
  /-- Field of `Bundle` with type `R.G`. See `ArithmeticIntersections.Arith.Bundle.d_bot`, `ArithmeticIntersections.Arith.Bundle.d_top`. -/
  gen : R.G
  /-- Field of `Bundle` with type `IsoA (R.η obj) gen`. See `ArithmeticIntersections.Arith.Bundle.η_unit`, `ArithmeticIntersections.Arith.Bundle.map_eq_iff`. -/
  iso : IsoA (R.η obj) gen
  isBundle : IsBundle obj

attribute [instance] Bundle.isBundle

/-- Tensor unit. -/
@[instance_reducible] def unit (R : Arith) : R.Bundle :=
  ⟨tUnit R.C, tUnit R.G, R.ηT.unit.symm, inferInstance⟩

namespace Bundle

/-- In arith basic, `of` denotes `⟨X, _, IsoA.refl _, inferInstance⟩`. See `ArithmeticIntersections.Arith.Bundle.map_of`, `ArithmeticIntersections.Arith.Bundle.sub`. -/
@[instance_reducible] def of (X : R.C) [IsBundle X] : R.Bundle :=
  ⟨X, _, IsoA.refl _, inferInstance⟩

instance : Zero R.Bundle := ⟨⟨0, 0, R.η.zeroIso, inferInstance⟩⟩

variable (A B : R.Bundle)

/-- Transport generic identification. -/
@[instance_reducible] def reframe {P : R.G} (e : IsoA A.gen P) : R.Bundle :=
  ⟨A.obj, P, A.iso.trans e, inferInstance⟩

/-- Direct sum. -/
@[instance_reducible] def bip : R.Bundle :=
  ⟨Langlands.bip A.obj B.obj, Langlands.bip A.gen B.gen,
   (R.η.bipIso ..).trans (_root_.OAI.NumberTheory.Langlands.bip.iso A.iso B.iso), inferInstance⟩

/-- Tensor product. -/
@[instance_reducible] def tensor : R.Bundle :=
  ⟨A.obj ⊗ₒ B.obj, A.gen ⊗ₒ B.gen,
   (R.ηT.mul ..).symm.trans (A.iso.tensor B.iso), inferInstance⟩

/-- In arith basic, `deg` denotes `R.deg A.obj`. See `ArithmeticIntersections.Arith.Bundle.d_top`, `ArithmeticIntersections.Arith.Bundle.deg_form`. -/
def deg : ℝ := R.deg A.obj
/-- In arith basic, `rank` denotes `R.rank A.gen`. See `ArithmeticIntersections.Arith.Bundle.deg_shift`, `ArithmeticIntersections.Arith.Bundle.rank_eq_rk`. -/
def rank : ℝ := R.rank A.gen

/-- Generic fiber of an arrow. -/
def map (f : Mor A.obj B.obj) : Mor A.gen B.gen :=
  A.iso.inv ≫ₐ R.η.map f ≫ₐ B.iso.hom

/-- Predicate on generic arrows. -/
def Integral (g : Mor A.gen B.gen) : Prop :=
  ∃ f, A.map B f = g

/-- In arith basic, `Cut` denotes `Sb A.gen`. See `ArithmeticIntersections.Arith.Bundle.d_le`, `ArithmeticIntersections.Arith.Bundle.d_bot`. -/
abbrev Cut := Sb A.gen

/-- Generic fiber of a subobject. -/
def fiber (U : Sb A.obj) : A.Cut :=
  A.iso.hom.push (R.η.sub U)

/-- In arith basic, `Rational` denotes `∃ U, A.fiber U = X`. See `ArithmeticIntersections.Arith.Bundle.dense`, `ArithmeticIntersections.Arith.Bundle.d_eq_bot`. -/
def Rational (X : A.Cut) : Prop := ∃ U, A.fiber U = X

/-- Degree, −∞ on non-rational cuts. -/
def d (X : A.Cut) : EReal := ⨆ U : Sb A.obj, ⨆ (_ : A.fiber U = X), (R.deg U.obj : EReal)

/-- In arith basic, `IsSat` denotes `A.fiber U = X ∧ IsBundle U.quot`. See `ArithmeticIntersections.Arith.Bundle.isSat_ker`, `ArithmeticIntersections.Arith.Bundle.IsSat.d_eq`. -/
def IsSat (X : A.Cut) (U : Sb A.obj) : Prop :=
  A.fiber U = X ∧ IsBundle U.quot

/-- Saturation of a rational cut (bottom if irrational). -/
def sat (X : A.Cut) : Sb A.obj :=
  open Classical in if h : ∃ U, A.IsSat X U then h.choose else ⊥

/-- Semistable of slope zero. -/
structure Neutral (A : R.Bundle) : Prop where
  deg : A.deg = 0
  nonpos (X : A.Cut) : A.d X ≤ 0

/-- Use on neutral bundles. -/
def Clear (X : A.Cut) : Prop := A.d X = 0

end Bundle
end Arith
end OAI.NumberTheory.Langlands.ArithmeticIntersections
