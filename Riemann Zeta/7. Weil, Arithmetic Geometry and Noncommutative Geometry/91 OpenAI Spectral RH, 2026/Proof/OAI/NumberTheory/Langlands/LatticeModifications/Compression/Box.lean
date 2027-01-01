-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Algebra.Group.Fin.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Data
public import OAI.NumberTheory.Langlands.FPi

/-!
# Cells and boxes for thermal noise

Paper 4 `heat:thermal`, `comp:row`. A cell gives number m of bins, each
of n points. A box is a product of cells. Coordinates use representatives
starting at zero. Physical distances use an external blur parameter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

/-- `bins` cells, `depth` points per bin. -/
@[ext]
structure Cell where
  /-- Field of `Cell` with type `ℕ+`. See `LatticeModifications.Compression.Cell.At.add`, `LatticeModifications.Compression.Cell.At.neg`. -/
  bins : ℕ+
  /-- Field of `Cell` with type `ℕ+`. See `LatticeModifications.Compression.Cell.At.add`, `LatticeModifications.Compression.Cell.At.neg`. -/
  depth : ℕ+

namespace Cell

variable (c : Cell)

/-- Cyclic label on points in all bins. -/
abbrev Noise := Fin (c.bins.val * c.depth.val)

/-- In box, `noise` denotes `ALab.ofFinite c.Noise`. See `LatticeModifications.Compression.Cell.thermal_eq`, `LatticeModifications.Compression.Cell.caps_thermal`. -/
abbrev noise : ALab finiteKit := ALab.ofFinite c.Noise

/-- Cell coordinates: bin and point within it. -/
def read : Lab.Gate c.noise.lab
    ((Lab.ofFinite (Fin c.bins.val)).prod (Lab.ofFinite (Fin c.depth.val))) :=
  ⟨finProdFinEquiv.symm, True.intro⟩

/-- In box, `side` denotes `c.bins.val * σ`. See `LatticeModifications.Compression.Cell.Cut.side`, `LatticeModifications.Compression.Cell.side_one`. -/
def side (σ : ℝ) : ℝ := c.bins.val * σ
/-- In box, `mesh` denotes `σ / c.depth.val`. See `LatticeModifications.Compression.Cell.Cut.mesh`, `LatticeModifications.Compression.Cell.mesh_pos`. -/
def mesh (σ : ℝ) : ℝ := σ / c.depth.val

/-- In box, `point` denotes `x.val * c.mesh σ`. See `LatticeModifications.Compression.Cell.at_scaled`, `LatticeModifications.Compression.Cell.point_Ico`. -/
def point (σ : ℝ) (x : c.Noise) : ℝ := x.val * c.mesh σ

end Cell

/-- In box, `Box` denotes `ι → Cell`. See `LatticeModifications.Compression.at_pace`, `LatticeModifications.Compression.ev_grain`. -/
abbrev Box (ι : Type) := ι → Cell

variable {ι B : Type}


/-- Rectangular grid with positive spacings g (all tags). -/
def grid (g : ι → ℝ) (B : Type) [AddCommGroup B] : ML ι B where
  carrier := {x | ∀ i, ∃ n : ℤ, x.1 i = n * g i}
  zero_mem' i := ⟨0, by simp⟩
  add_mem' {x y} hx hy i := by
    obtain ⟨n, hn⟩ := hx i
    obtain ⟨m, hm⟩ := hy i
    exact ⟨n+m, by simp [add_mul, hn, hm]⟩
  neg_mem' {x} hx i := by
    obtain ⟨n, hn⟩ := hx i
    exact ⟨-n, by simp [hn]⟩

lemma mem_grid {g : ι → ℝ} [AddCommGroup B] {x : G ι B} :
    x ∈ grid g B ↔ ∀ i, ∃ n : ℤ, x.1 i = n * g i := Iff.rfl

namespace Box

variable (b : Box ι)

/-- In box, `Noise` denotes `(i : ι) → (b i).Noise`. See `LatticeModifications.Compression.Box.bit_W`, `LatticeModifications.Compression.Box.tile_Z`. -/
abbrev Noise := (i : ι) → (b i).Noise

/-- In box, `noise` denotes `ALab.fpi fun i => (b i).noise`. See `LatticeModifications.Compression.Box.W_mul`, `LatticeModifications.Compression.Box.bit_W`. -/
abbrev noise [Finite ι] : ALab finiteKit := ALab.fpi fun i => (b i).noise

/-- In box, `side` denotes `(b i).side (σ i)`. See `LatticeModifications.Compression.Box.loc_spec`, `LatticeModifications.Compression.Box.side_mem`. -/
def side (σ : ι → ℝ) (i : ι) : ℝ := (b i).side (σ i)
/-- In box, `mesh` denotes `(b i).mesh (σ i)`. See `LatticeModifications.Compression.Box.at_loc`, `LatticeModifications.Compression.Box.loc_add`. -/
def mesh (σ : ι → ℝ) (i : ι) : ℝ := (b i).mesh (σ i)

/-- In box, `point` denotes `fun i => (b i).point (σ i) (x i)`. See `LatticeModifications.Compression.Box.loc_spec`, `LatticeModifications.Compression.Box.loc_point`. -/
def point (σ : ι → ℝ) (x : b.Noise) : V ι := fun i => (b i).point (σ i) (x i)


/-- Grid fine enough for the signed shifts, on the axis that has them. -/
def Supports {M : Lab finiteKit} (u : Option (Smooth ι M)) : Prop :=
  ∀ s, u = some s → s.scale.d.val * s.scale.q.val ∣ (b s.axis).depth.val

end Box
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
