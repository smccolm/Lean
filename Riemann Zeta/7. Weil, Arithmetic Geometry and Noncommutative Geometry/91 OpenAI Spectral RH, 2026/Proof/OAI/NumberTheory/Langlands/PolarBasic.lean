-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.SeamVolume

/-!
# Projection-price combinatorics shared between recovery, cost, and flow
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands


variable {C : Ac} [Tensor C] [Rows C]
open scoped Ac
namespace Row

/-- Iterated tensor squaring. -/
def sq (A : Row C) : ℕ → Row C
  | 0 => A
  | n+1 => A.sq n * A.sq n

/-- A binary split with both outputs nonempty rows. -/
structure Fork (A : Row C) where
  /-- Field of `Fork` with type `Row C`. See `Row.Fork.prob`, `Row.Fork.proj`. -/
  L : Row C
  /-- Field of `Fork` with type `Row C`. See `Row.Fork.proj`. -/
  R : Row C
  same : L.Same R
  /-- Field of `Fork` with type `A.Iso same.sum`. See `Row.Fork.proj`. -/
  iso : A.Iso same.sum

namespace Fork
variable {A : Row C} (p : A.Fork)

/-- In polar basic, `proj` denotes `p.iso.proj.seq (.fst p.same)`. -/
def proj : A.Proj p.L := p.iso.proj.seq (.fst p.same)

/-- Left proportion. -/
def prob := p.L.dim / A.dim

end Fork

namespace Proj

variable {X A B D : Row C}

/-- In polar basic, `take₁₂` denotes `(refl A).sum (.fst k) ..`. -/
def take₁₂ (h : A.Same B) (k : B.Same D) :
    (h.sumRight k).sum.Proj h.sum :=
  (refl A).sum (.fst k) ..

/-- In polar basic, `take₁₃` denotes `(refl A).sum (.snd k) ..`. -/
def take₁₃ (h : A.Same B) (k : B.Same D) :
    (h.sumRight k).sum.Proj (h.trans k).sum :=
  (refl A).sum (.snd k) ..

/-- Elemental submodular inequality with a common output block,
for prices given in total units on projections from a fixed row. -/
structure Submodular (v : ∀ {B : Row C}, X.Proj B → ℝ) : Prop where
  post {A B : Row C} (p : X.Proj A) (e : A.Iso B) :
    v (p.seq e.proj) = v p
  three {A B D : Row C} (h : A.Same B) (k : B.Same D)
      (p : X.Proj (h.sumRight k).sum) :
    v p + v (p.seq (.fst _)) ≤ v (p.seq (.take₁₂ h k)) + v (p.seq (.take₁₃ h k))

/-- In polar basic, `Subadditive` denotes `∀ {A B : Row C} (h : A.Same B) (p : X.Proj h.sum), v p ≤ v (p.seq (.fst h)) + v (p.seq (.snd h))`. -/
def Subadditive (v : ∀ {B : Row C}, X.Proj B → ℝ) : Prop :=
  ∀ {A B : Row C} (h : A.Same B) (p : X.Proj h.sum),
    v p ≤ v (p.seq (.fst h)) + v (p.seq (.snd h))

end Proj
end Row

namespace Charts
variable (H : Charts C)

/-- Construction for polar basic used in `ArithmeticIntersections.Sep.Assay.Page.charts_sq`, `ArithmeticIntersections.Sep.HasBridge`. -/
def sq {A : Row C} (x : H A) : ∀ n : ℕ, H (A.sq n)
  | 0 => x
  | n+1 => H.mul (sq x n) (sq x n)

variable {H}
/-- Each chart bounded between shifts of the origin. -/
def Rel.Bounded (W : H.Rel) : Prop :=
  ∀ {A} (x : H A), ∃ c : ℝ,
    W x (aid _) (H.shift (H.origin A) c) ∧ W (H.shift (H.origin A) (-c)) (aid _) x

end Charts
end OAI.NumberTheory.Langlands
