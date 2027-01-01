-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Box
public import OAI.Geometry.Langlands.EF.Shrink.Shape.Instance
public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Warm
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Interface of the estimate block

An optimization script is a fixed finite path of degree/checkpoint
changes ("stages") returning to base with an improved volume bound.
Each stage bundles local rules at every accuracy for a fixed shape;
the constants in the main estimates are uniform in accuracy, provided
the working scale is sufficiently large at the chosen accuracy.

No iteration counts or planning compilation here.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Estimate

variable {d k d' s : ℕ}

/-- Final estimate, required when the shear, budget, and placement
conditions hold. -/
def Improves (src tgt : Box) (S : Shape d k d' s) (θ : ℝ)
    (r : S.Rules) (cut : ℝ) (B : ℕ) : Prop :=
  ∀ (A U : ℝ), 0 < A → B ≤ U →
    ∀ (G : Base d k) (x : G.OldArc → ℕ), src.Good A U x →
      Warm (θ*U) G.mark (fun v i c => x ((v,c),i)) →
      ∀ (i : S.Recs r x), (S.p i : ℝ) + S.n i ≤ cut*A*U →
      ∀ (b : Bool), (∀ b', S.saved i b ≤ S.saved i b') →
        tgt.Good A U (S.outWidth i b)

/-- All required stage guarantees. -/
structure Guarantees (src tgt : Box) (S : Shape d k d' s) (θ : ℝ)
    (r : S.Rules) (C M B : ℕ) : Prop where
  ok : S.RulesOK r C B
  bounds (A U : ℝ) : 0 < A → B ≤ U →
    ∀ (G : Base d k) (x : G.OldArc → ℕ), src.Good A U x →
      Nat.card (S.Recs r x) ≤ 2 ^ ⌊(C:ℝ)*A*U⌋₊ ∧
      ∀ (i : S.Recs r x), (s+1)*(∑ a, x a) + S.width i ≤ ⌊(C:ℝ)*A*U⌋₊
  improves : Improves src tgt S θ r ((M:ℝ)/C) B

/-- Data for script with fields including `dpos`, `d'pos`. See `EF.Shrink.Motion.Claim`, `EF.Shrink.Motion.Realizes`. -/
structure Stage (d d' : ℕ) (src tgt : Box) where
  dpos : 0 < d
  d'pos : 0 < d'
  /-- Field of `Stage` with type `ℕ`. See `EF.Shrink.Motion.Realizes`. -/
  k : ℕ
  /-- Field of `Stage` with type `ℕ`. -/
  s : ℕ
  /-- Field of `Stage` with type `Shape d k d' s`. -/
  shape : Shape d k d' s
  /-- Field of `Stage` with type `ℝ`. -/
  θ : ℝ
  θpos : 0 < θ
  guarantees : ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, 0 < M →
    ∃ B : ℕ, 0 < B ∧ ∃ r : shape.Rules, Guarantees src tgt shape θ r C M B

/-- Nonempty path. -/
inductive Path : ℕ → ℕ → Box → Box → Prop
  | single {d d' src tgt} : Stage d d' src tgt → Path d d' src tgt
  | trans {d d' d'' src via tgt} :
      Path d d' src via → Path d' d'' via tgt → Path d d'' src tgt

/-- Script returning to base with contraction by `2^-21`. -/
structure Script where
  /-- Field of `Script` with type `ℕ`. -/
  D : ℕ
  degree : 16 ≤ D
  /-- Field of `Script` with type `ℝ`. -/
  r : ℝ
  /-- Field of `Script` with type `ℝ`. -/
  u : ℝ
  rpos : 0 < r
  unit : 1 ≤ u
  factor : r*u = 1/2^21
  /-- Field of `Script` with type `Box`. -/
  exit : Box
  path : Path D D Box.base exit
  returns {ι : Type} [Fintype ι] {A U : ℝ} (hA : 0 < A) (hU : 0 < U)
    {x : ι → ℕ} : exit.Good A U x → Box.base.Good (r*A) (u*U) x

end OAI.Geometry.Langlands.EF.Shrink.Estimate
