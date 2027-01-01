-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Levels

/-!
# Rectangular layers

Simultaneous refinement: multiply widths and depths on each axis.
Coordinates coarse noise, tile, offset.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

namespace Cell

/-- Data for cut with fields `tiles`, `offsets`. See `LatticeModifications.Compression.Cell.Cut.mesh`, `LatticeModifications.Compression.Cell.Cut.side`. -/
structure Cut (c c' : Cell) where
  /-- Field of `Cut` with type `ℕ+`. See `LatticeModifications.Compression.Cell.Cut.side`, `LatticeModifications.Compression.Cell.Cut.pt_join`. -/
  tiles : ℕ+
  /-- Field of `Cut` with type `ℕ+`. See `LatticeModifications.Compression.Cell.Cut.mesh`, `LatticeModifications.Compression.Cell.Cut.bound`. -/
  offsets : ℕ+
  bins : c'.bins = c.bins * tiles
  depth : c'.depth = c.depth * offsets

namespace Cut

variable {c c' : Cell} (p : Cut c c')

/-- In cut, `Tile` denotes `Fin p.tiles.val`. See `LatticeModifications.Compression.Cell.Cut.pt_join`, `LatticeModifications.Compression.Cell.Cut.tile_add`. -/
abbrev Tile := Fin p.tiles.val
/-- In cut, `Offset` denotes `Fin p.offsets.val`. See `LatticeModifications.Compression.Cell.Cut.bound`, `LatticeModifications.Compression.Cell.Cut.pt_join`. -/
abbrev Offset := Fin p.offsets.val

/-- Construction for cut used in `LatticeModifications.Compression.Cell.Cut.pt_join`, `LatticeModifications.Compression.Cell.Cut.tile_add`. -/
def join : p.Tile × (c.Noise × p.Offset) ≃ c'.Noise :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by rw [p.bins, p.depth, PNat.mul_coe, PNat.mul_coe]; ring))


lemma side (σ : ℝ) : c'.side σ = p.tiles.val * c.side σ := by
  unfold Cell.side; rw [p.bins, PNat.mul_coe, Nat.cast_mul]; ring

lemma mesh (σ : ℝ) : p.offsets.val * c'.mesh σ = c.mesh σ := by
  unfold Cell.mesh; rw [p.depth, PNat.mul_coe, Nat.cast_mul]; field_simp

lemma point_join (σ : ℝ) (t k o) :
    c'.point σ (p.join (t, k, o)) =
      c.point σ k + t.val * c.side σ + o.val * c'.mesh σ := by
  unfold point join
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  rw [c.side_of_mesh, ← p.mesh]
  push_cast
  ring

lemma pt_join (t k o) :
    c'.pt (p.join (t, k, o)) =
      c.pt k + t.val * c.w + o.val * c'.pitch := by
  rw [← c.side_one]
  exact p.point_join ..

lemma bound (σ : ℝ) (hs : 0 < σ) (o : p.Offset) :
    o.val * c'.mesh σ ∈ Set.Ico (0:ℝ) (c.mesh σ) :=
  ⟨mul_nonneg (by positivity) (c'.mesh_pos hs).le, by
    rw [← p.mesh]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast o.isLt) (c'.mesh_pos hs)⟩

lemma offset_zero (same : c.depth = c'.depth) (o : p.Offset) : o = 0 := by
  have d := congrArg (fun x : ℕ+ => x.val) (same.trans p.depth)
  have h : p.offsets.val = 1 := Nat.eq_of_mul_eq_mul_left c.depth.pos
    (by rw [mul_one]; exact d.symm)
  ext
  rw [Fin.val_zero]
  have := o.isLt; omega

lemma tile_add (t u : p.Tile) (k o) {y} (h : c'.At y (u.val * c.w)) :
    p.join (t + u, k, o) = p.join (t, k, o) + y := by
  have h' := (c'.at_pt (p.join (t, k, o))).add h
  apply c'.point_unique zero_lt_one
  rw [side_one]
  rw [← Cong.iff]
  change Cong _ (c'.pt _) (c'.pt _)
  refine Cong.trans ?_ h'.cong.symm
  rw [pt_join, pt_join, Fin.val_add_eq_ite]
  rw [Cong.iff, mem_ticks]
  split_ifs with e
  · refine ⟨-1, ?_⟩
    rw [Nat.cast_sub e]
    have w : c'.w = p.tiles.val * c.w := by rw [← side_one, ← c.side_one, p.side]
    rw [w]; push_cast; ring
  · refine ⟨0, ?_⟩
    push_cast; ring

end Cut
end Cell

variable {ι : Type}

namespace Box

/-- In cut, `Cut` denotes `(i : ι) → (b i).Cut (b' i)`. See `LatticeModifications.Compression.Box.Cut.log`, `LatticeModifications.Compression.Box.Cut.card`. -/
abbrev Cut (b b' : Box ι) := (i : ι) → (b i).Cut (b' i)

namespace Cut

variable {b b' : Box ι} (p : b.Cut b')

/-- In cut, `Tile` denotes `(i : ι) → (p i).Tile`. See `LatticeModifications.Compression.Box.Cut.card`, `LatticeModifications.Compression.Box.Cut.join_apply`. -/
abbrev Tile := (i : ι) → (p i).Tile
/-- In cut, `Offset` denotes `(i : ι) → (p i).Offset`. See `LatticeModifications.Compression.Box.Cut.join_apply`, `LatticeModifications.Compression.Box.Cut.levels_apply`. -/
abbrev Offset := (i : ι) → (p i).Offset

/-- Construction for cut used in `LatticeModifications.Compression.Box.Cut.join_apply`, `LatticeModifications.Compression.Box.Cut.levels_apply`. -/
def join : b.Noise × (p.Tile × p.Offset) ≃ b'.Noise where
  toFun z i := (p i).join (z.2.1 i, z.1 i, z.2.2 i)
  invFun x :=
    let s i := (p i).join.symm (x i)
    (fun i => (s i).2.1, fun i => (s i).1, fun i => (s i).2.2)
  left_inv z := by simp
  right_inv x := by simp

lemma join_apply (k t o i) : p.join (k, t, o) i = (p i).join (t i, k i, o i) := rfl


variable [Fintype ι]

/-- Construction for cut used in `LatticeModifications.Compression.Box.Cut.log`, `LatticeModifications.Compression.Box.Cut.fine`. -/
def levels : Levels b b' where
  tile := Lab.ofFinite p.Tile
  offset := Lab.ofFinite p.Offset
  e := ⟨p.join.symm, trivial⟩

lemma levels_apply (z) : p.levels.e (p.join z) = z := p.join.symm_apply_apply z

lemma card : Nat.card b'.Bin = Nat.card b.Bin * Nat.card p.Tile := by
  classical
  rw [card_bin, card_bin]
  simp [Tile, Cell.Cut.Tile, Nat.card_eq_fintype_card, Fintype.card_pi,
    (p _).bins, Finset.prod_mul_distrib]

lemma log : Real.log (Nat.card b'.Bin) =
    Real.log (Nat.card b.Bin) + Real.log (Nat.card p.levels.tile) := by
  rw [p.card, Nat.cast_mul]
  exact Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')


lemma fine {ε : ℝ} (hp : 0 ≤ ε)
    (hw : ∀ i, (b i).bins = (b' i).bins ∨ 1 ≤ ε * (b i).w)
    (hd : ∀ i, (b i).depth = (b' i).depth ∨ 1 ≤ ε * (b i).depth.val) :
    p.levels.IsFine ε := by
  constructor
  · intro i
    rcases hw i with e|h
    · left; unfold Cell.w; rw [e]
    · right; linarith
  · rw [p.log]
    exact le_add_of_nonneg_right (by positivity)
  intro i
  use fun t : p.Tile => (t i).val * (b i).w
  rintro x
  obtain ⟨⟨k, t, o⟩, rfl⟩ := p.join.surjective x
  simp only [Levels.k, Levels.t, levels_apply, join_apply]
  use (o i).val * (b' i).pitch
  rw [← (p i).pt_join]
  have tick : (t i).val * (b i).w ∈ ticks 1 :=
    ticks_le (b i).w_tick (nat_mul_tick ..)
  rcases hd i with e|h
  · rw [(p i).offset_zero e (o i)]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, abs_zero]
    exact ⟨by positivity, fun _ => ⟨trivial, tick⟩, Cell.at_pt ..⟩
  · have hpitch : (b i).pitch ≤ 16 * ε :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have e := (p i).bound 1 one_pos (o i)
    exact ⟨(abs_of_nonneg e.1).trans_le (e.2.le.trans hpitch),
      fun g => (g.not_ge hpitch).elim, Cell.at_pt ..⟩

end Cut
end Box
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
