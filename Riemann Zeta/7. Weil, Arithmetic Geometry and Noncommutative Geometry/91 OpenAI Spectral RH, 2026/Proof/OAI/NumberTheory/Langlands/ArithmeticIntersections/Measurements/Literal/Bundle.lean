-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Logic.Equiv.Prod
public import OAI.NumberTheory.Langlands.OC.Space

/-!
# Bundles for literal matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC Filter

variable {s : Scale}

/-- Bounded scores on one port, modulo tails. Used with plus sign on both input
and output. -/
structure Scores (X : Space s) where
  /-- Field of `Scores` with type `∀ k, X.basis k → ℝ`. See `ArithmeticIntersections.Measurements.Literal.grid`, `ArithmeticIntersections.Measurements.Literal.Bundle.score_leaf`. -/
  val : ∀ k, X.basis k → ℝ
  bound : ∃ C, ∀ᶠ k in s.U, ∀ i, |val k i| ≤ C

instance {X : Space s} : Zero (Scores X) :=
  ⟨⟨fun _ _ => 0, 0, .of_forall fun _ _ => (abs_zero).le⟩⟩

instance {X : Space s} : Neg (Scores X) := ⟨fun c =>
  ⟨fun k i => -c.val k i, c.bound.imp fun _ h => h.mono fun _ b i =>
    (abs_neg _).trans_le (b i)⟩⟩

/-- Arbitrary finite collections of timed, scored ports, with arbitrary
presentation of total coordinate space. -/
structure Bundle (s : Scale) where
  /-- Field of `Bundle` with type `Type`. See `ArithmeticIntersections.Measurements.Literal.Bundle.grade_place`, `ArithmeticIntersections.Measurements.Literal.Bundle.grade_rescore`. -/
  Slot : Type
  [finite : Finite Slot]
  /-- Field of `Bundle` with type `Slot → Space s`. See `ArithmeticIntersections.Measurements.Literal.Bundle.grade_place`, `ArithmeticIntersections.Measurements.Literal.Bundle.grade_rescore`. -/
  wire : Slot → Space s
  /-- Field of `Bundle` with type `s.ι → Type`. See `ArithmeticIntersections.Measurements.Literal.Bundle.score_pi`, `ArithmeticIntersections.Measurements.Literal.Bundle.score_one`. -/
  Row : s.ι → Type
  /-- Field of `Bundle` with type `∀ k, Row k ≃ (∀ i, (wire i).basis k)`. See `ArithmeticIntersections.Measurements.Literal.Iso.symm_aux`, `ArithmeticIntersections.Measurements.Literal.Bundle.pi`. -/
  tuple : ∀ k, Row k ≃ (∀ i, (wire i).basis k)
  /-- Field of `Bundle` with type `Slot → ℝ`. See `ArithmeticIntersections.Measurements.Literal.Bundle.At`, `ArithmeticIntersections.Measurements.Literal.Bundle.On`. -/
  time : Slot → ℝ
  /-- Field of `Bundle` with type `∀ i, Scores (wire i)`. See `ArithmeticIntersections.Measurements.Literal.Bundle.scores_ofSlots`, `ArithmeticIntersections.Measurements.Literal.Bundle.pi`. -/
  scores : ∀ i, Scores (wire i)

attribute [instance] Bundle.finite

namespace Bundle

instance (A : Bundle s) (k) : Finite (A.Row k) := .of_equiv _ (A.tuple k).symm

/-- In bundle, `grade` denotes `∑ᶠ i, (A.wire i).grade`. See `ArithmeticIntersections.Measurements.Literal.Bundle.grade_pi`, `ArithmeticIntersections.Measurements.Literal.Bundle.grade_one`. -/
def grade (A : Bundle s) : ℕ := ∑ᶠ i, (A.wire i).grade

/-- In bundle, `score` denotes `∑ᶠ i, (A.scores i).val k (A.tuple k a i)`. See `ArithmeticIntersections.Measurements.Literal.Bundle.score_pi`, `ArithmeticIntersections.Measurements.Literal.Bundle.score_one`. -/
def score (A : Bundle s) (k) (a : A.Row k) : ℝ :=
  ∑ᶠ i, (A.scores i).val k (A.tuple k a i)

/-- In bundle, `At` denotes `∀ i, A.time i = t`. -/
def At (A : Bundle s) (t : ℝ) : Prop := ∀ i, A.time i = t

/-- Construction for bundle used in `ArithmeticIntersections.Measurements.Literal.Bundle.grade_place`, `ArithmeticIntersections.Measurements.Literal.Bundle.rescore`. -/
abbrev place (A : Bundle s) (t : A.Slot → ℝ)
    (c : ∀ i, Scores (A.wire i)) : Bundle s :=
  { A with time := t, scores := c }

/-- In bundle, `rescore` denotes `A.place A.time`. See `ArithmeticIntersections.Measurements.Literal.Bundle.grade_rescore`, `ArithmeticIntersections.Measurements.Literal.Bundle.opp`. -/
abbrev rescore (A : Bundle s) := A.place A.time

/-- In bundle, `clear` denotes `A.rescore (fun _ => 0)`. See `ArithmeticIntersections.Measurements.Literal.Bundle.grade_clear`, `ArithmeticIntersections.Measurements.Literal.Bundle.score_clear`. -/
abbrev clear (A : Bundle s) := A.rescore (fun _ => 0)

/-- Oppose scores, typically needed for a bundle in the middle of a composition. -/
abbrev opp (A : Bundle s) := A.rescore (fun i => -(A.scores i))

/-- Construction for bundle used in `ArithmeticIntersections.Measurements.Literal.Bundle.grade_one`, `ArithmeticIntersections.Measurements.Literal.Bundle.score_one`. -/
abbrev one : Bundle s where
  Slot := Empty
  wire := Empty.elim
  Row _ := Unit
  tuple _ := Equiv.ofUnique _ _
  time := Empty.elim
  scores i := Empty.elim i

/-- Construction for bundle used in `ArithmeticIntersections.Measurements.Literal.Bundle.grade_leaf`, `ArithmeticIntersections.Measurements.Literal.Bundle.score_leaf`. -/
abbrev leaf (X : Space s) (t : ℝ) (c : Scores X := 0) : Bundle s where
  Slot := Unit
  wire _ := X
  Row := X.basis
  tuple _ := ⟨fun a _ => a, fun r => r (), fun _ => rfl, fun _ => rfl⟩
  time _ := t
  scores _ := c

/-- Construction for bundle used in `ArithmeticIntersections.Measurements.Literal.Bundle.grade_pair`, `ArithmeticIntersections.Measurements.Literal.Bundle.score_pair`. -/
abbrev pair (A B : Bundle s) : Bundle s where
  Slot := A.Slot ⊕ B.Slot
  wire := Sum.elim A.wire B.wire
  Row k := A.Row k × B.Row k
  tuple k := ((A.tuple k).prodCongr (B.tuple k)).trans
    (Equiv.sumPiEquivProdPi (fun i => (Sum.elim A.wire B.wire i).basis k)).symm
  time := Sum.elim A.time B.time
  scores := Sum.rec A.scores B.scores

/-- The split model (rows are tuples of indices). -/
abbrev split {ι : Type} [Finite ι]
    (X : ι → Space s) (t : ι → ℝ) (c : ∀ i, Scores (X i)) : Bundle s where
  Slot := ι
  wire := X
  Row k := ∀ i, (X i).basis k
  tuple _ := .refl _
  time := t
  scores := c

/-- In bundle, `select` denotes `split (fun i => A.wire (f i)) (fun i => A.time (f i)) (fun i => A.scores (f i))`. See `ArithmeticIntersections.Measurements.Literal.Bundle.sub`. -/
abbrev select (A : Bundle s) {ι : Type} [Finite ι] (f : ι → A.Slot) : Bundle s :=
  split (fun i => A.wire (f i)) (fun i => A.time (f i)) (fun i => A.scores (f i))

/-- In bundle, `sub` denotes `A.select (fun i : Subtype P => i)`. See `ArithmeticIntersections.Measurements.Literal.DAG.input`, `ArithmeticIntersections.Measurements.Literal.DAG.inputs`. -/
abbrev sub (A : Bundle s) (P : A.Slot → Prop) : Bundle s :=
  A.select (fun i : Subtype P => i)

/-- Construction for bundle used in `ArithmeticIntersections.Measurements.Literal.Bundle.grade_pi`, `ArithmeticIntersections.Measurements.Literal.Bundle.score_pi`. -/
abbrev pi {ι : Type} [Finite ι] (A : ι → Bundle s) : Bundle s where
  Slot := Σ i, (A i).Slot
  wire p := (A p.1).wire p.2
  Row k := ∀ i, (A i).Row k
  tuple k := (Equiv.piCongrRight (fun i => (A i).tuple k)).trans (Equiv.piCurry _).symm
  time p := (A p.1).time p.2
  scores p := (A p.1).scores p.2

end Bundle

/-- Notation for `Bundle.pair`. -/
scoped infixr:85 " ⊗ᵦ " => Bundle.pair

variable {M I J : Type} [AddCommMonoid M] [Finite I] [Finite J]

lemma finsum_sum_type (f : I ⊕ J → M) :
    ∑ᶠ i, f i = (∑ᶠ i, f (.inl i)) + ∑ᶠ j, f (.inr j) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

lemma finsum_sigma {α : I → Type} [∀ i, Finite (α i)] (f : (Σ i, α i) → M) :
    ∑ᶠ p, f p = ∑ᶠ i, ∑ᶠ a, f ⟨i, a⟩ := by
  let := Fintype.ofFinite I
  let := fun i => Fintype.ofFinite (α i)
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma]

namespace Bundle

variable (A B : Bundle s)

@[simp] lemma grade_one : grade (one (s := s)) = 0 := by simp [grade, one, finsum_eq_sum_of_fintype]

@[simp] lemma score_one (k a) : score (one (s := s)) k a = 0 := by
  simp [score, one, finsum_eq_sum_of_fintype]

@[simp] lemma grade_leaf (X : Space s) (t c) : grade (leaf X t c) = X.grade := by
  simp [grade, leaf, finsum_eq_sum_of_fintype]

@[simp] lemma score_leaf (X : Space s) (t c k a) :
    score (leaf X t c) k a = c.val k a := by simp [score, leaf, finsum_eq_sum_of_fintype]

@[simp] lemma grade_pair : (A ⊗ᵦ B).grade = A.grade + B.grade :=
  finsum_sum_type (fun i => ((A ⊗ᵦ B).wire i).grade)

@[simp] lemma score_pair (k a) :
    (A ⊗ᵦ B).score k a = A.score k a.1 + B.score k a.2 :=
  finsum_sum_type (fun i => ((A ⊗ᵦ B).scores i).val k ((A ⊗ᵦ B).tuple k a i))

@[simp] lemma grade_pi (A : I → Bundle s) : (pi A).grade = ∑ᶠ i, (A i).grade :=
  finsum_sigma (fun i => ((pi A).wire i).grade)

@[simp] lemma score_pi (A : I → Bundle s) (k a) :
    (pi A).score k a = ∑ᶠ i, (A i).score k (a i) :=
  finsum_sigma (fun i => ((pi A).scores i).val k ((pi A).tuple k a i))

@[simp] lemma grade_place (t c) : (A.place t c).grade = A.grade := rfl

@[simp] lemma grade_rescore (c) : (A.rescore c).grade = A.grade := rfl

@[simp] lemma grade_clear : A.clear.grade = A.grade := rfl

@[simp] lemma grade_opp : A.opp.grade = A.grade := rfl

@[simp] lemma score_clear (k a) : A.clear.score k a = 0 := by
  change ∑ᶠ _ : A.Slot, (0 : ℝ) = 0
  simp

@[simp] lemma score_opp (k a) : A.opp.score k a = -A.score k a :=
  finsum_neg_distrib (fun i => (A.scores i).val k (A.tuple k a i))

end Bundle

/-- Local row map between bundles, ignoring scores. Used contravariantly,
e.g. for restrictions along inclusions of coordinate spaces. -/
structure Route (A B : Bundle s) where
  /-- Field of `Route` with type `B.Slot ≃ A.Slot`. See `ArithmeticIntersections.Measurements.Literal.Route.pair`, `ArithmeticIntersections.Measurements.Literal.Route.trans`. -/
  slot : B.Slot ≃ A.Slot
  grade : ∀ i, (A.wire (slot i)).grade = (B.wire i).grade
  time : ∀ i, A.time (slot i) = B.time i
  /-- Field of `Route` with type `∀ k i, (A.wire (slot i)).basis k → (B.wire i).basis k`. See `ArithmeticIntersections.Measurements.Literal.Route.pair`, `ArithmeticIntersections.Measurements.Literal.Route.trans`. -/
  wire : ∀ k i, (A.wire (slot i)).basis k → (B.wire i).basis k
  /-- Field of `Route` with type `∀ k, A.Row k → B.Row k`. See `ArithmeticIntersections.Measurements.Literal.Route.pair`, `ArithmeticIntersections.Measurements.Literal.Route.trans`. -/
  row : ∀ k, A.Row k → B.Row k
  reads : ∀ k a i, B.tuple k (row k a) i = wire k i (A.tuple k a (slot i))

/-- Local reconfiguration preserving grades, times and total scores. -/
structure Iso (A B : Bundle s) where
  /-- Field of `Iso` with type `B.Slot ≃ A.Slot`. See `ArithmeticIntersections.Measurements.Literal.Iso.symm_aux`, `ArithmeticIntersections.Measurements.Literal.Iso.pair`. -/
  slot : B.Slot ≃ A.Slot
  grade : ∀ i, (A.wire (slot i)).grade = (B.wire i).grade
  time : ∀ i, A.time (slot i) = B.time i
  /-- Field of `Iso` with type `∀ k i, (A.wire (slot i)).basis k ≃ (B.wire i).basis k`. See `ArithmeticIntersections.Measurements.Literal.Iso.pair`, `ArithmeticIntersections.Measurements.Literal.Iso.route`. -/
  wire : ∀ k i, (A.wire (slot i)).basis k ≃ (B.wire i).basis k
  /-- Field of `Iso` with type `∀ k, A.Row k ≃ B.Row k`. See `ArithmeticIntersections.Measurements.Literal.Iso.symm_aux`, `ArithmeticIntersections.Measurements.Literal.Iso.pair`. -/
  row : ∀ k, A.Row k ≃ B.Row k
  reads : ∀ k a i, B.tuple k (row k a) i = wire k i (A.tuple k a (slot i))
  score : ∀ k a, B.score k (row k a) = A.score k a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
