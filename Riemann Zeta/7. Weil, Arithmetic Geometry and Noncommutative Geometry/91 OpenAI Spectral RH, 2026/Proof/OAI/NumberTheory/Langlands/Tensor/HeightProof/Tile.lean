-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Defs

/-! A profitable tile with two-piece decompositions. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

variable {X K : Type} [Field K] [NumberField K]

/-- Data for tile with fields including `sites`, `inhabited`. -/
structure Tile (S : Stage K) (H : Price X K) where
  /-- Field of `Tile` with type `Finset X`. -/
  sites : Finset X
  inhabited : sites.Nonempty
  /-- Field of `Tile` with type `Type`. -/
  rows : Type
  [finite : Finite rows]
  /-- Field of `Tile` with type `Format X rows`. -/
  A : Format X rows
  supported : A.On sites
  /-- Field of `Tile` with type `rows → K`. -/
  t : rows → K
  ne : t ≠ 0
  /-- Field of `Tile` with type `ℝ`. -/
  h : ℝ
  price : H.eval A t = h
  /-- Field of `Tile` with type `ℝ`. -/
  l : ℝ
  pos : 0 < l
  small : l ≤ 1
  /-- Field of `Tile` with type `Side → Bool → rows → K`. -/
  u : Side → Bool → rows → K
  /-- Field of `Tile` with type `Side → Bool → ℝ`. -/
  a : Side → Bool → ℝ
  eqn : ∀ s, t = ∑ j, u s j
  cost : ∀ s j, Cost S s (u s j) (a s j)
  profit : ∀ s j, H.eval A (u s j) ≤
    ↑(h - 100 - H.width .trivial sites - l * a s j)

attribute [instance] Tile.finite

end OAI.NumberTheory.Langlands.Tensor.HeightProof
