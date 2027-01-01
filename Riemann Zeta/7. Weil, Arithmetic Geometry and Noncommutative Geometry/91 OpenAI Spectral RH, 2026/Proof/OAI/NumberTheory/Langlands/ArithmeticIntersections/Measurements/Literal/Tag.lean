-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Book
public import OAI.NumberTheory.Langlands.Tensor.Format.Local

/-!
# Tags: small scored legs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open Tensor (Format)

/-- Small-layout packet: a finite index type, sparse format and scores. -/
structure Tags (X : Type) where
  /-- Field of `Tags` with type `Type`. See `ArithmeticIntersections.Measurements.Literal.Tags.pi_eqAt`, `ArithmeticIntersections.Measurements.Literal.Tags.score_pi`. -/
  Val : Type
  [finite : Finite Val]
  /-- Field of `Tags` with type `Format X Val`. See `ArithmeticIntersections.Measurements.Literal.Tags.pi_eqAt`, `ArithmeticIntersections.Measurements.Literal.Tags.pair_eqAt`. -/
  fmt : Format X Val
  /-- Field of `Tags` with type `Val → ℝ`. See `ArithmeticIntersections.Measurements.Literal.Tags.score_pi`, `ArithmeticIntersections.Measurements.Literal.Tags.score_one`. -/
  score : Val → ℝ
  ok : fmt.LocalSum score

attribute [instance] Tags.finite

/-- In tag, `Tag` denotes `Tags (Book N)`. See `ArithmeticIntersections.Measurements.Literal.Entries`, `ArithmeticIntersections.Measurements.Literal.Reader.price`. -/
abbrev Tag (N : Type) := Tags (Book N)

namespace Tags

variable {X Y : Type}

/-- Construction for tag used in `ArithmeticIntersections.Measurements.Literal.Tags.score_one`, `ArithmeticIntersections.Measurements.Literal.Reader.cost`. -/
abbrev one : Tags X where
  Val := Unit
  fmt := .triv
  score := fun _ => 0
  ok := .const _

/-- Construction for tag used in `ArithmeticIntersections.Measurements.Literal.Tags.single_eqAt`, `ArithmeticIntersections.Measurements.Template.Deck.tag`. -/
abbrev single {I : Type} [Finite I] (x : X) (score : I → ℝ) : Tags X where
  Val := I
  fmt := .single x
  score := score
  ok := .single ..

/-- Construction for tag used in `ArithmeticIntersections.Measurements.Literal.Tags.pair_eqAt`, `ArithmeticIntersections.Measurements.Literal.Tags.score_pair`. -/
abbrev pair (T U : Tags X) : Tags X where
  Val := T.Val × U.Val
  fmt := T.fmt.prod U.fmt
  score i := T.score i.1 + U.score i.2
  ok := T.ok.prod U.ok

/-- Construction for tag in terms of `ArithmeticIntersections.Measurements.Literal.Tags`, `ArithmeticIntersections.Measurements.Literal.Tags.Val`. -/
abbrev map (T : Tags X) (f : X → Y) : Tags Y where
  Val := T.Val
  fmt := T.fmt.map f
  score := T.score
  ok := T.ok.map _

/-- Construction for tag in terms of `ArithmeticIntersections.Measurements.Literal.Tags`, `ArithmeticIntersections.Measurements.Literal.Tags.Val`. -/
abbrev shift (T : Tags X) (c : ℝ) : Tags X where
  Val := T.Val
  fmt := T.fmt
  score i := T.score i + c
  ok := T.ok.add (.const _)

theorem score_one (i) : (one (X := X)).score i = 0 := rfl

theorem score_pair (T U : Tags X) (i) :
    (T.pair U).score i = T.score i.1 + U.score i.2 := rfl

theorem single_eqAt {I : Type} [Finite I] (x : X) (s : I → ℝ) (y : X) (a b : I) :
    (single x s).fmt.eqAt y a b ↔ (y = x → a = b) :=
  Format.single_eqAt ..

theorem pair_eqAt (T U : Tags X) (x a b) :
    (T.pair U).fmt.eqAt x a b ↔ T.fmt.eqAt x a.1 b.1 ∧ U.fmt.eqAt x a.2 b.2 :=
  Iff.rfl

variable {J : Type} [Finite J]

theorem sum_local {I : Type} (F : Format X I) (s : J → I → ℝ)
    (h : ∀ j, F.LocalSum (s j)) : F.LocalSum (fun i => ∑ᶠ j, s j i) := by
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype]
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using Format.LocalSum.const (A := F) 0
  | cons j S _ ih => simpa only [Finset.sum_cons] using (h j).add ih

/-- Construction for tag used in `ArithmeticIntersections.Measurements.Literal.Tags.pi_eqAt`, `ArithmeticIntersections.Measurements.Literal.Tags.score_pi`. -/
abbrev pi (T : J → Tags X) : Tags X where
  Val := ∀ j, (T j).Val
  fmt := .pi fun j => (T j).fmt
  score i := ∑ᶠ j, (T j).score (i j)
  ok := by
    refine sum_local (.pi fun j => (T j).fmt) (fun j i => (T j).score (i j)) fun j => ?_
    exact (T j).ok.comp (B := .pi fun j => (T j).fmt) (fun i => i j)
      fun x => ⟨x, fun _ _ h => h j⟩

theorem score_pi (T : J → Tags X) (i) :
    (pi T).score i = ∑ᶠ j, (T j).score (i j) := rfl

theorem pi_eqAt (T : J → Tags X) (x a b) :
    (pi T).fmt.eqAt x a b ↔ ∀ j, (T j).fmt.eqAt x (a j) (b j) :=
  Iff.rfl

end Tags

/-- Notation for `Tags.pair`. -/
scoped infixr:85 " ⊗ₜₛ " => Tags.pair

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
