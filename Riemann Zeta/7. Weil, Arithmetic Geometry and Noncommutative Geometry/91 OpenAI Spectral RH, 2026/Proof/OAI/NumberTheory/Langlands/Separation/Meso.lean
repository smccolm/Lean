-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AbelArray
public import OAI.NumberTheory.Langlands.Separation.Words

/-!
# Mesoscopic input condition for tuning

Variant of the conclusion in Paper 1 `measurements:lem:meso`. No requirement
that the auxiliary rank equal 1. This alternative starting condition for the
Gaussian flags theorem allows constructing a separating arithmetic via the
Kraft upgrade.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.Separation

/-- In meso, `ClassPred` denotes `∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C], Prop`. See `Separation.UniformMeso.light`, `Separation.Batch.uniformNormal`. -/
abbrev ClassPred := ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C], Prop

/-- In meso, `Gate` denotes `MatIso (Words L n) (Words L n)`. See `Separation.extract`, `Separation.slot_cost`. -/
abbrev Gate (L n : ℕ) := MatIso (Words L n) (Words L n)

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]

/-- In meso, `WordScore` denotes `Score (Sb (copies (Words L n) E))`. See `Separation.back_eq`, `Separation.extract`. -/
abbrev WordScore (L n : ℕ) (E : C) := Score (Sb (copies (Words L n) E))

/-- Normalized displacement exchanging slot i with a fresh copy. -/
def slotSwitch {L m : ℕ} {E : C} (F : WordScore L m E) (i : Fin m) : ℝ :=
  (F.replicate (Bits L)).nd2 (F.tile (exchange (Bits L) i))

variable [QLinear C]

/-- Conditions for meso with fields `range`, `switch`. See `Separation.MesoAt`. -/
structure MesoFlag {L m : ℕ} {E : C} (γ H c ε : ℝ)
    (s : Finset (Gate L m)) (F : WordScore L m E) : Prop where
  range : F.InRange (-H) H
  switch : γ ≤ F.switch
  slots : ∑ i, slotSwitch F i ^ 2 ≤ c
  motion : ∀ g ∈ s, F.nd2 (g.act F) ≤ ε

variable (C)

/-- Predicate for meso used in `Separation.UniformMeso`. -/
def MesoAt (γ H c : ℝ) (m t L : ℕ) (ε : ℝ) : Prop :=
  ∀ s : Finset (Gate L m), s.card ≤ t →
    ∃ E : C, ∃ F : WordScore L m E, 0 < len C E ∧ MesoFlag γ H c ε s F

/-- Predicate for meso used in `Separation.UniformMeso.light`, `Separation.NormalAPI`. -/
def UniformMeso (P : ClassPred) : Prop :=
  ∃ γ > 0, ∃ H c : ℝ, ∀ m > 0, ∀ t, ∀ ε > 0, ∀ᶠ L in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      P C → MesoAt C γ H c m t L ε

end OAI.NumberTheory.Langlands.Separation
