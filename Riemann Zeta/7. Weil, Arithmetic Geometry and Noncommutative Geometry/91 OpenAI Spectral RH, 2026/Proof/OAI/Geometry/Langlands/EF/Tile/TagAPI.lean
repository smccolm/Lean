-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Word
public import OAI.Geometry.Langlands.EF.TagDefs
public import OAI.Geometry.Langlands.EF.Obar
public import OAI.Geometry.Langlands.EF.Post
public import OAI.Geometry.Langlands.EF.Cheap

/-!
# Tile expansion interface

For Tag in the auxiliary proof of Euclidean flats. Exact dyadic tensor expansion
of one small tagged block tensored with identity ("catalyst") wires.
Each leaf has an associated score (job count). We require a price bound
incorporating a penalty for high score; on the other hand we require a
trivalent realization with one sparse-matching Post plugged, load equal to score.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.Geometry.Langlands.EF.Tile

variable {k Z V : ℕ}

/-- Uniform in debt tolerance. -/
structure Param (k Z V : ℕ) where
  /-- Field of `Param` with type `ℕ`. See `EF.Tile.Param.cap`. -/
  A : ℕ
  /-- Field of `Param` with type `ℕ`. -/
  c : ℕ
  /-- Field of `Param` with type `ℕ`. -/
  M : ℕ
  /-- Field of `Param` with type `ℝ`. See `EF.Tile.Param.cost`. -/
  δ : ℝ
  A_pos : 0 < A
  δ_pos : 0 < δ

/-- In tag api, `Label` denotes `((BitVec l × BitVec l) × (BitVec l × BitVec l)) × BitVec l`. See `EF.Tile.Setup.Lbl`, `EF.Tile.Param.cost`. -/
abbrev Label (l : ℕ) :=
  ((BitVec l × BitVec l) × (BitVec l × BitVec l)) × BitVec l

/-- In tag api, `weight` denotes `((i.1.1.1.toNat, i.1.1.2.toNat), (i.1.2.1.toNat, i.1.2.2.toNat))`. See `EF.Tile.Setup.weight_label`, `EF.Tile.Param.cost`. -/
def Label.weight {l : ℕ} (i : Label l) : Obar.Weight :=
  ((i.1.1.1.toNat, i.1.1.2.toNat), (i.1.2.1.toNat, i.1.2.2.toNat))

/-- In tag api, `score` denotes `i.2.toNat`. See `EF.Tile.Setup.score_label`, `EF.Tile.Param.cost`. -/
def Label.score {l : ℕ} (i : Label l) : ℕ := i.2.toNat

namespace Param

variable (p : Param k Z V) (u : ℕ)

/-- In tag api, `cap` denotes `2 * p.A * (V * u) * 2 ^ u`. See `EF.Tile.Setup.slice_exists`, `EF.Tile.Setup.slice_rewire`. -/
def cap := 2 * p.A * (V * u) * 2 ^ u


/-- In tag api, `Pins` denotes `(Axis k → BitVec (p.cap u)) × TagPins u (Z * (V * u))`. See `EF.Tile.Param.demand`. -/
abbrev Pins := (Axis k → BitVec (p.cap u)) × TagPins u (Z * (V * u))

/-- In tag api, `demand` denotes `iv (∀ i, x.1 (i, false) = x.1 (i, true)) * tag x.2`. See `EF.Tile.Setup.demand_eq`. -/
def demand (x : p.Pins u) : ℤ :=
  iv (∀ i, x.1 (i, false) = x.1 (i, true)) * tag x.2

/-- In tag api, `cost` denotes `2 * (k : ℝ) * p.cap u + p.δ * (6 * 2 ^ u - (i.score : ℝ)) * V * u + (Obar.mass i.weight : ℝ) / P`. -/
def cost (P : ℕ) (i : Label (2 * u)) : ℝ :=
  2 * (k : ℝ) * p.cap u +
    p.δ * (6 * 2 ^ u - (i.score : ℝ)) * V * u + (Obar.mass i.weight : ℝ) / P

/-- Data for tag api with fields including `leaf`, `expand`. See `EF.Tile.Exists`. -/
structure Stage (p : Param k Z V) (P K u : ℕ) where
  /-- Field of `Stage` with type `Label (2 * u) → p.Pins u → ℤ`. -/
  leaf : Label (2 * u) → p.Pins u → ℤ
  expand (x) : Obar.Four (p.M * u * 2 ^ u) Label.weight (p.demand u x) (fun i => leaf i x)
  cheap (i) : CheapCtx (p.cost u P i) (fun a t => (leaf i (a, t) : ℚ))
  /-- Field of `Stage` with type `Label (2 * u) × p.Pins u × Post u p.c (V * u) → ℤ`. -/
  cut : Label (2 * u) × p.Pins u × Post u p.c (V * u) → ℤ
  plug (i x) : leaf i x = ∑ᶠ y, cut (i, x, y) * iv y.Matches
  tv : TV (K * u * 2 ^ u * (1 + u.log2)^K) cut
  height (x) : (cut x).natAbs ≤ 2 ^ (p.M * u * 2 ^ u)
  load (i x y) : cut (i, x, y) ≠ 0 → Post.load y = Label.score i

end Param

/-- Predicate for tag api in terms of `EF.Tile.Param`, `EF.Tile.Param.Stage`. -/
def Exists (k : ℕ) : Prop :=
  ∀ Z : ℕ, 0 < Z → ∀ᶠ V in atTop, ∃ p : Param k Z V,
    ∀ P : ℕ, 0 < P → ∃ K, ∀ᶠ u in atTop, Nonempty (p.Stage P K u)

end OAI.Geometry.Langlands.EF.Tile
