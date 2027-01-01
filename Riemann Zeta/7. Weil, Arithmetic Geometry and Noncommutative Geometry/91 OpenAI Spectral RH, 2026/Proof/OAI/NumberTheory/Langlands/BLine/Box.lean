-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.BLine.Line

/-! # Boxes: strict closed disks minus finitely many strict open disks -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BLine

/-- Data specifying a strict disk. -/
structure Disk (K : Type*) [NontriviallyNormedField K] where
  /-- Field of `Disk` with type `K`. See `BLine.Disk.g_c`, `BLine.Disk.g_apply`. -/
  c : K
  /-- Field of `Disk` with type `ℝ`. See `BLine.Disk.g_c`, `BLine.Disk.rad_g`. -/
  r : ℝ
  pos : 0 < r
  strict : ∃ z : K, ‖z‖ = r

variable {K : Type*} [NontriviallyNormedField K]

/-- Vertex of the disk. -/
def Disk.g [IsUltrametricDist K] (d : Disk K) : BLine K :=
  gauss d.c d.r

/-- In box, `closed` denotes `{x | x d.c ≤ d.r}`. See `BLine.Disk.box_set`, `BLine.Disk.inside_iff`. -/
def Disk.closed (d : Disk K) : Set (BLine K) := {x | x d.c ≤ d.r}
/-- In box, `opened` denotes `{x | x d.c < d.r}`. See `BLine.Disk.isOpen_opened`, `BLine.Disk.opened_subset`. -/
def Disk.opened (d : Disk K) : Set (BLine K) := {x | x d.c < d.r}

/-- Data for box with fields `outer`, `holes`. See `BLine.Box.free`, `BLine.Box.mem_bd`. -/
structure Box (K : Type*) [NontriviallyNormedField K] where
  /-- Field of `Box` with type `Disk K`. See `BLine.Box.mem_bd`, `BLine.Box.set_eq`. -/
  outer : Disk K
  /-- Field of `Box` with type `Finset (Disk K)`. See `BLine.Box.mem_bd`, `BLine.Box.set_eq`. -/
  holes : Finset (Disk K)
  inside : ∀ d ∈ holes, dist d.c outer.c ≤ outer.r ∧ d.r ≤ outer.r
  sep : ∀ d ∈ holes, ∀ e ∈ holes, d ≠ e → d.r ≤ dist d.c e.c

/-- Construction for box used in `BLine.Disk.box_bd`, `BLine.Disk.box_set`. -/
def Disk.box (d : Disk K) : Box K :=
  ⟨d, ∅, by simp, by simp⟩

/-- In box, `set` denotes `{x | x b.outer.c ≤ b.outer.r ∧ ∀ d ∈ b.holes, d.r ≤ x d.c}`. See `BLine.Box.free`, `BLine.Box.set_eq`. -/
def Box.set (b : Box K) : Set (BLine K) :=
  {x | x b.outer.c ≤ b.outer.r ∧ ∀ d ∈ b.holes, d.r ≤ x d.c}

open Classical in
/-- In box, `bd` denotes `insert b.outer.g (b.holes.image Disk.g)`. See `BLine.Box.mem_bd`, `BLine.Box.bd_subset`. -/
def Box.bd [IsUltrametricDist K] (b : Box K) : Finset (BLine K) :=
  insert b.outer.g (b.holes.image Disk.g)

end OAI.NumberTheory.Langlands.BLine
