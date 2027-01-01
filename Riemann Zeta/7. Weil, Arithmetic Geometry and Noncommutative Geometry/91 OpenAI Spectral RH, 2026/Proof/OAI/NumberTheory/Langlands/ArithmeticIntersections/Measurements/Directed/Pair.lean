-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Deck
public import OAI.NumberTheory.Langlands.Shape
public import OAI.Probability.Langlands.Capped

/-!
# Pair pricing via relaxed two-bath tests

For D:pair. This file contains the API for the old-vertical (Scroll) sides
of both inequalities.

The lower bound uses a different row-column amplification than D:amplify.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

/-- A relaxed test. X,U use input color; Y,V output color. L shared labels. -/
structure PairTest (A B : C) where
  /-- Field of `PairTest` with type `C`. See `ArithmeticIntersections.Measurements.Directed.PairTest.pad_eval`, `ArithmeticIntersections.Measurements.Directed.PairTest.fork_eval`. -/
  X : C
  /-- Field of `PairTest` with type `C`. See `ArithmeticIntersections.Measurements.Directed.PairTest.pad_eval`, `ArithmeticIntersections.Measurements.Directed.PairTest.fork_eval`. -/
  Y : C
  /-- Field of `PairTest` with type `C`. See `ArithmeticIntersections.Measurements.Directed.PairTest.pad_eval`, `ArithmeticIntersections.Measurements.Directed.PairTest.fork_eval`. -/
  U : C
  /-- Field of `PairTest` with type `C`. See `ArithmeticIntersections.Measurements.Directed.PairTest.pad_eval`, `ArithmeticIntersections.Measurements.Directed.PairTest.fork_eval`. -/
  V : C
  /-- Field of `PairTest` with type `Type`. See `ArithmeticIntersections.Measurements.Directed.PairTest.term_link`, `ArithmeticIntersections.Measurements.Directed.PairTest.Good.call_bound`. -/
  L : Type
  [finite : Fintype L]
  /-- Field of `PairTest` with type `L → Mor X (U ⊗ₒ A)`. See `ArithmeticIntersections.Measurements.Directed.PairTest.term_link`, `ArithmeticIntersections.Measurements.Directed.PairTest.pad`. -/
  enter : L → Mor X (U ⊗ₒ A)
  /-- Field of `PairTest` with type `L → Mor (B ⊗ₒ Y) V`. See `ArithmeticIntersections.Measurements.Directed.PairTest.term_link`, `ArithmeticIntersections.Measurements.Directed.PairTest.pad`. -/
  exit : L → Mor (B ⊗ₒ Y) V

attribute [instance] PairTest.finite

namespace PairTest

open Probability.Langlands

section
variable {A B : C} (T : PairTest A B)

/-- In pair, `src` denotes `.pair (.leaf T.X c) (.leaf T.Y e)`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Good.src`, `ArithmeticIntersections.Measurements.Directed.PairTest.src_rank`. -/
abbrev src (c e : ℝ≥0) : Dress C := .pair (.leaf T.X c) (.leaf T.Y e)
/-- In pair, `tgt` denotes `.pair (.leaf T.U c) (.leaf T.V e)`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Good.tgt`, `ArithmeticIntersections.Measurements.Directed.PairTest.tgt_rank`. -/
abbrev tgt (c e : ℝ≥0) : Dress C := .pair (.leaf T.U c) (.leaf T.V e)

/-- In pair, `term` denotes `T.enter l ▷ₐ T.Y ≫ₐ (tAssoc ..).hom ≫ₐ T.U ◁ₐ (f ▷ₐ T.Y) ≫ₐ T.U ◁ₐ T.exit l`. See `ArithmeticIntersections.Measurements.Directed.PairTest.term_link`, `ArithmeticIntersections.Measurements.Directed.PairTest.eval`. -/
def term (f : Mor A B) (l : T.L) : Mor (T.X ⊗ₒ T.Y) (T.U ⊗ₒ T.V) :=
  T.enter l ▷ₐ T.Y ≫ₐ (tAssoc ..).hom ≫ₐ T.U ◁ₐ (f ▷ₐ T.Y) ≫ₐ T.U ◁ₐ T.exit l

/-- In pair, `eval` denotes `∑ l, T.term f l`. See `ArithmeticIntersections.Measurements.Directed.PairTest.pad_eval`, `ArithmeticIntersections.Measurements.Directed.PairTest.fork_eval`. -/
def eval (f : Mor A B) : Mor (T.X ⊗ₒ T.Y) (T.U ⊗ₒ T.V) := ∑ l, T.term f l

/-- In pair, `law` denotes `s.law (T.src c e) (T.tgt c e) (T.eval f)`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Good.capped`, `ArithmeticIntersections.Measurements.Directed.PairTest.Good.call_bound`. -/
def law (s : Scroll C) (c e : ℝ≥0) (f : Mor A B) : Measure ℝ :=
  s.law (T.src c e) (T.tgt c e) (T.eval f)

/-- In pair, `source` denotes `k.rank T.X * k.rank T.Y`. See `ArithmeticIntersections.Measurements.Directed.PairTest.src_rank`, `ArithmeticIntersections.Measurements.Directed.PairTest.Good.source_pos`. -/
def source (k : Kit C) : ℝ := k.rank T.X * k.rank T.Y

/-- In pair, `target` denotes `k.rank T.U * k.rank T.V`. See `ArithmeticIntersections.Measurements.Directed.PairTest.tgt_rank`, `ArithmeticIntersections.Measurements.Directed.PairTest.Good.target_pos`. -/
def target (k : Kit C) : ℝ := k.rank T.U * k.rank T.V

/-- In pair, `ratio` denotes `T.target k / T.source k`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Good.ratio_pos`. -/
def ratio (k : Kit C) : ℝ := T.target k / T.source k

/-- In pair, `right` denotes `k.rank T.V / k.rank T.Y`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Good.right_pos`. -/
def right (k : Kit C) : ℝ := k.rank T.V / k.rank T.Y

/-- Conditions for pair with fields including `good_X`, `good_Y`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Good.src`, `ArithmeticIntersections.Measurements.Directed.PairTest.Good.tgt`. -/
structure Good (k : Kit C) : Prop where
  good_X : k.good T.X
  good_Y : k.good T.Y
  good_U : k.good T.U
  good_V : k.good T.V
  pos_X : 0 < k.rank T.X
  pos_Y : 0 < k.rank T.Y
  pos_U : 0 < k.rank T.U
  pos_V : 0 < k.rank T.V
  enter (l) : k.Free (T.enter l)
  exit (l) : k.Free (T.exit l)

end

variable {I : Type} (t : Timer I) (k : Kit C) (o : Observation I C)

section
variable {A B : I → C}

/-- Relaxed test bounds. -/
structure RelaxBound (T : ∀ i, PairTest (A i) (B i)) (β ε : ℝ) : Prop where
  good : ∀ᶠ i in t.fl, (T i).Good k
  ratio : ∃ a b, 0 < a ∧ ∀ᶠ i in t.fl, (T i).ratio k ∈ Set.Icc a b
  rate : Tendsto (fun i => Real.log ((T i).right k) / t.N i) t.fl (𝓝 β)
  slack : ∀ η, ε < η → ∀ᶠ i in t.fl, Fintype.card (T i).L ≤ Real.exp (t.N i * η)

/-- Macroscopic call. -/
def Gain (c e : ℝ≥0) (f : Arr A B) (T : ∀ i, PairTest (A i) (B i)) (u : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in o.fl,
    let i := o.proj j
    δ * t.N i * (T i).source k ≤ callPayoff ((T i).law (o.read j) c e (f i)) (t.N i * u)

end

/-- In pair, `powers` denotes `fun i => (p i).eval (fun _ => A)`. See `ArithmeticIntersections.Measurements.Directed.PairTest.powersMap`. -/
abbrev powers {I : Type} (p : I → Shape) (A : C) : I → C :=
  fun i => (p i).eval (fun _ => A)

/-- In pair, `powersMap` denotes `fun i => (p i).map (fun _ => f)`. -/
abbrev powersMap (p : I → Shape) {A B : C} (f : Mor A B) :
    Arr (powers p A) (powers p B) :=
  fun i => (p i).map (fun _ => f)

/-- Characterize heat formula via relaxed tests. -/
structure Formula (p : I → Shape) (c e : ℝ≥0) {A B : C} (f : Mor A B) (d : ℝ) : Prop where
  upper {T u β ε} :
    RelaxBound t k T β ε → Gain t k o c e (powersMap p f) T u →
    ↑(u + d * (β - ε)) ≤ thermal (o.base.law (.leaf A c) (.leaf B e) f) d
  lower (z : ℝ) :
    ↑z < thermal (o.base.law (.leaf A c) (.leaf B e) f) d →
    ∃ T u β ε, 0 ≤ ε ∧ RelaxBound t k T β ε ∧ Gain t k o c e (powersMap p f) T u ∧
      z < u + d * (β - ε)

end PairTest

/-- Predicate for pair in terms of `Ac`, `Tensor`. -/
def RowPriceTheorem : Prop :=
  ∀ {C : Ac.{0}} [Tensor C] {I : Type} {t : Timer I} {k : Kit C} {o : Observation I C},
    o.Law t k →
    ∀ {p : I → Shape}, (∀ i, Fintype.card (p i).pos = t.n i) →
    ∀ (c e) {A B} (_ : k.good A) (_ : k.good B) (f : Mor A B) {d : ℝ}, 0 ≤ d →
      PairTest.Formula t k o p c e f d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
