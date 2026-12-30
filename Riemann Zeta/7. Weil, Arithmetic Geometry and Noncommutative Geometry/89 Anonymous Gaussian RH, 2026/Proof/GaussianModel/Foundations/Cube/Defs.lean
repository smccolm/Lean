-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.RingAction
import GaussianModel.Foundations.Cube.Height.Defs
import GaussianModel.Foundations.Cube.Volumes.Defs
import GaussianModel.Foundations.Flag.Defs

noncomputable section
namespace GaussianFoundations.Cube
open GaussianFoundations.Cost MeasureTheory
open scoped symmDiff

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P]

/-- `MonoidAlgebra A (Equiv.Perm (s → Bool))`, as used in `Cube.Space.Θ_sh`, `Cube.Space.Θ_local`. -/
abbrev Op (A s : Type) [Ring A] := MonoidAlgebra A (Equiv.Perm (s → Bool))

variable (s) in
/-- Construction for cube used in `Cube.Space.eventually_order`, `Cube.Space.Centre.smul_mem`. -/
def order (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) : Subring (RealShiftAlgebra (Op A s)) :=
  Subring.closure {x | ∃ a g e, Φ.Small v a e ∧ x = AddMonoidAlgebra.single e (MonoidAlgebra.single g a)}

variable (s) in
/-- Structure for cube with fields including `L`, `y`, `mean`, `opposite`. See `Cube.Fibre.q_add`. -/
structure Fibre (Φ : Coeffs K A) (v : P → AbsoluteValue K ℝ) (C D : ℝ) where
  /-- Field of `Fibre` used by `Cube.Fibre.q_add`, `Cube.Fibre.q_mem`. -/
  L : Lin
  [ranked : Ranked L]
  [complete : Complete L]
  [module : Module (Op A s) L.M]
  [acts : Acts (Op A s) L]
  /-- Field of `Fibre` used by `Cube.Fibre.euclid`, `Cube.Fibre.q_corner`. -/
  y : Finset s → Flag (L.Sub Unit)
  mean (Z) : (y Z).mean = 0
  opposite (Z) : ∀ᵐ p ∂(y Z).joint (y Zᶜ), p.1 + p.2 = 0
  norm (Z) : ‖y Z‖ ^ 2 = D * Fintype.card s
  pair (Z Z') : D * (Fintype.card s - 2 * (Z ∆ Z').card) ≤ (y Z).pair (y Z')
  tail (Z Z') (a : ℝ) : (Z ∆ Z').card = 1 → 0 ≤ a →
    ∫ p, max (p.1 - p.2 - a) 0 ∂(y Z).joint (y Z') ≤ C * Real.exp (-a)
  equivariant (a : A) (g : Equiv.Perm (s → Bool)) (Z Z') : loc g g * swap Z = swap Z' * loc g g →
    ∀ t, ∀ x ∈ y Z t, (MonoidAlgebra.single g a : Op A s) • x ∈ y Z' t
  /-- Field of `Fibre` used by `Cube.Fibre.q_mem`. -/
  J : Type
  /-- Field of `Fibre` used by `Cube.Fibre.q_mem`. -/
  c : J → L.Sub Unit
  top_mem : ⊤ ∈ Set.range c
  step_mem (Z t) : y Z t ∈ Set.range c
  /-- Field of `Fibre` with values in `Option P => order s Φ (p.elim (zero K) v))`. -/
  lengths : Lengths (fun p : Option P => order s Φ (p.elim (zero K) v))
    fun _ _ _ _ f C => rk (image f (const fun k => c (C k)))

attribute [instance] Fibre.ranked Fibre.complete Fibre.module Fibre.acts

end GaussianFoundations.Cube
