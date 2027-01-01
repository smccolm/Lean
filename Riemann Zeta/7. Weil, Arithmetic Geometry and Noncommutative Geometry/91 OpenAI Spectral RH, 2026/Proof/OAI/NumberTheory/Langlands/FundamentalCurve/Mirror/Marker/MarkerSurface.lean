-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker

/-!
# Criterion for fullness via determinant saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

namespace Marker

open Matrix

variable {n Λ : Type} [Fintype n]

/-- In marker surface, `Shifts` denotes `Λ → Matrix n n ℤ`. See `FundamentalCurve.Mirror.Marker.System.full`, `FundamentalCurve.Mirror.Marker.shifted_symm`. -/
abbrev Shifts (Λ n : Type) := Λ → Matrix n n ℤ
/-- In marker surface, `Rows₂` denotes `Matrix n (Fin 2) ℤ`. See `FundamentalCurve.Mirror.Marker.deckLaw`, `FundamentalCurve.Mirror.Marker.plot_col`. -/
abbrev Rows₂ (n : Type) := Matrix n (Fin 2) ℤ
/-- In marker surface, `W₂` denotes `Matrix (Fin 2) (Fin 2) ℤ`. See `FundamentalCurve.Mirror.Marker.deckLaw`, `FundamentalCurve.Mirror.Marker.plot_col`. -/
abbrev W₂ := Matrix (Fin 2) (Fin 2) ℤ

/-- In marker surface, `wide` denotes `fun p d => 0 < d - deg (T l) p ∧ ∀ l', 0 < d - deg (T l) p + deg (T l') p`. See `FundamentalCurve.Mirror.Marker.System.full`, `FundamentalCurve.Mirror.Marker.Suitable.wide`. -/
def wide (T : Shifts Λ n) (l : Λ) : Range n := fun p d =>
  0 < d - deg (T l) p ∧ ∀ l', 0 < d - deg (T l) p + deg (T l') p

/-- In marker surface, `Positive` denotes `0 < B.det ∧ ∀ p ≠ 0, 0 < deg B p`. See `FundamentalCurve.Mirror.Marker.plot_col`, `FundamentalCurve.Mirror.Marker.plot_grid`. -/
def Positive (B : W₂) : Prop :=
  0 < B.det ∧ ∀ p ≠ 0, 0 < deg B p

/-- In marker surface, `shifted` denotes `B + Lᵀ * T l * L`. See `FundamentalCurve.Mirror.Marker.shifted_symm`, `FundamentalCurve.Mirror.Marker.Suitable.wide`. -/
def shifted (T : Shifts Λ n) (L : Rows₂ n) (B : W₂) (l : Λ) :=
  B + Lᵀ * T l * L

/-- Conditions for marker surface with fields `cols`, `symm`. See `FundamentalCurve.Mirror.Marker.Suitable.wide`, `FundamentalCurve.Mirror.Marker.suitable_diag`. -/
structure Suitable (T : Shifts Λ n) (L : Rows₂ n) (B : W₂) : Prop where
  cols (i) : (fun j => L j i) ≠ 0
  symm : B.IsSymm
  pos : Positive B
  each (l) : Positive (shifted T L B l)

variable [Division] [TorsionData] [Phases] {C : Ac.{0}} [Abel C] [Space C]

/-- All line restrictions of a surface tape admitted along the corresponding curve. -/
def Section {X : C} (A : Curves n X) (L : Rows₂ n) (B : W₂) (S : Tape Square X) : Prop :=
  ∀ p ≠ 0, ∀ a, ∀ f ∈ S,
    Line A (L *ᵥ p) (deg B p) (twist B 0 p a) (fun t => f (along p a t))

/-- Hypotheses of the multi-label saturation argument. -/
structure System [Measured C] [Fintype Λ] (T : Shifts Λ n)
    {X : Λ → C} (A : ∀ l, Curves n (X l)) : Prop where
  high (l) : High (wide T l) (A l)
  symm (l) : (T l).IsSymm
  moment {L B} (h : Suitable T L B) :
    ∑ l, ((shifted T L B l).det : ℝ) * len C (X l) =
      (B.det : ℝ) * ∑ l, len C (X l)
  surface {L B} (h : Suitable T L B) :
    ∃ S : ∀ l, Tape Square (X l),
      (∀ l, Section (A l) L (shifted T L B l) (S l)) ∧
      (B.det : ℝ) * (∑ l, len C (X l)) ≤ ∑ l, (S l).mass

/-- Conditions for marker surface with fields `upper`, `full`. See `FundamentalCurve.Mirror.Marker.saturation`, `FundamentalCurve.Mirror.awningLaw`. -/
class Saturation : Prop where
  upper {n : Type} [Fintype n] {C : Ac.{0}} [Abel C] [Space C] [Measured C]
      {X : C} {W} {A : Curves n X} (h : High W A) {L} {B : W₂} {S}
      (hs : Section A L B S) (hb : B.IsSymm) (hp : Positive B)
      (hw : ∀ p ≠ 0, L *ᵥ p ≠ 0 → W (L *ᵥ p) (deg B p)) :
    S.mass ≤ (B.det : ℝ) * len C X
  full {n Λ : Type} [Fintype n] [Fintype Λ] {C : Ac.{0}} [Abel C] [Space C] [Measured C]
      {X : Λ → C} {T : Shifts Λ n} {A : ∀ l, Curves n (X l)} (h : System T A) (l) :
    Full (wide T l) (A l)

end Marker

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
