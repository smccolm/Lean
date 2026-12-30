-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.RankSpaces.DefinableLattices
import GaussianModel.Foundations.Cube.Volumes.Basic

noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Matrix GaussianFoundations.Cost CubeVolumes Space.Order
variable {K A s P : Type} [Field K] [Ring A] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ}
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Structure for local modules with fields including `w`, `ε`, `bounded`, `pos`. See `Cube.Space.Model.vol_shift`. -/
structure Model (G : Volumes s Φ v C D) where
  /-- Field of `Model` used by `Cube.Space.Model.vol_map_le`, `Cube.Space.Model.eventually_int`. -/
  w : AbsoluteValue K ℝ
  /-- Field of `Model` used by `Cube.Space.Model.vol_map_le`, `Cube.Space.Model.eventually_int`. -/
  ε : ℝ
  bounded : Φ.Bounded w
  pos : 0 < ε
  /-- Field of `Model` used by `Cube.Space.Model.exists_matrix`, `Cube.Space.Model.measure`. -/
  fn : MatFun (Lam A s)
  is : IsVolume (Φ.int s w ε) (Φ.intLoc s w ε) fn
  short {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) : Full m → (∀ i k, m i k ∈ shorts A s) → fn m = G.vol m

/-- Structure for local modules with fields `w`, `ε`, `bounded`, `pos`. See `Cube.Space.Spot.clear`. -/
structure Spot (Φ : Coeffs K A) where
  /-- Field of `Spot` used by `Cube.Space.Lat.Maps.smul_mem`, `Cube.Space.Spot.order`. -/
  w : AbsoluteValue K ℝ
  /-- Field of `Spot` used by `Cube.Space.Lat.Maps.smul_mem`, `Cube.Space.Spot.order`. -/
  ε : ℝ
  bounded : Φ.Bounded w
  pos : 0 < ε

variable (s) in
/-- Construction for local modules used in `Cube.Space.Spot.clear`, `Cube.Space.Spot.open_iff`. -/
def Spot.order (ω : Spot Φ) : Order (Lam A s) where
  O := Φ.intLoc s ω.w ω.ε
  Z :=
    { carrier := {z | ∃ e ≥ 0, shift A s e = z}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by rintro _ _ ⟨e, h, rfl⟩ ⟨e', h', rfl⟩; exact ⟨e + e', by positivity, shift_add ..⟩ }
  mem := by rintro _ ⟨e, h, rfl⟩; exact (orders ω.bounded ω.pos).shift h
  comm := by rintro _ ⟨e, h, rfl⟩ x; exact (shift_comm ..).symm

theorem shift_local (e : ℝ) : shift A s e ∈ locals A s := Subring.subset_closure ⟨1, 1, 1, e, by simp [shift]⟩
theorem term_short (γ : Gam s) (e : ℝ) : term 1 γ e ∈ shorts A s := Subring.subset_closure ⟨γ, e, rfl⟩

theorem Spot.clear (ω : Spot Φ) {a : Matrix ι κ (Lam A s)} (h : ∀ i j, a i j ∈ locals A s) :
    ∃ z ∈ (ω.order s).Z, ∀ i j, z * a i j ∈ (ω.order s).O := by
  obtain ⟨e, h0, h⟩ := ((eventually_ge_atTop 0).and
    (eventually_all.2 fun i => eventually_all.2 fun j => (orders ω.bounded ω.pos).bounded (h i j))).exists
  exact ⟨_, ⟨e, h0, rfl⟩, h⟩

theorem Spot.open_iff (ω : Spot Φ) {m : Matrix ι κ (Lam A s)} : (ω.order s).Open m ↔ Full m := by
  classical
  rw [Order.open_iff, full_iff]; constructor
  · rintro ⟨_, ⟨e, -, rfl⟩, a, ha, h⟩
    refine ⟨shift A s (-e) • a, fun k i => mul_mem (shift_local _) (Subring.closure_mono ?_ (ha k i)), ?_⟩
    · rintro _ ⟨a, g, h, e, -, rfl⟩; exact ⟨a, g, h, e, rfl⟩
    · rw [show m * shift A s (-e) • a = shift A s (-e) • (m * a) from Matrix.ext fun i j => by
        simp [mul_apply, Finset.mul_sum, ← mul_assoc, shift_comm (-e) (m i _)], h, smul_smul, ← shift_add]; simp
  · rintro ⟨a, ha, h⟩
    obtain ⟨z, hz, ha⟩ := ω.clear ha
    exact ⟨z, hz, z • a, ha, h ▸ Matrix.ext fun i j => by simp [mul_apply, Finset.mul_sum, ← mul_assoc, (ω.order s).comm z hz (m i _)]⟩

omit [Fintype ι] in
theorem full_rows {m : Matrix ι κ (Lam A s)} (h : Full m) (d : ι → ℝ) : Full (.of fun i k => shift A s (d i) * m i k) := by
  obtain ⟨a, ha, h1, h0⟩ := h
  have e i j : (of (fun i k => shift A s (d i) * m i k) * of fun k j => a k j * shift A s (-d j)) i j =
      shift A s (d i) * (m * a) i j * shift A s (-d j) := by simp [mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact ⟨.of fun k j => a k j * shift A s (-d j), fun k j => mul_mem (ha k j) (shift_local _),
    fun i => by rw [e, h1]; simp [← shift_add], fun i j h => by rw [e, h0 i j h]; simp⟩

namespace Model
variable {G : Volumes s Φ v C D} (ω : Model G)

/-- `⟨ω.w, ω.ε, ω.bounded, ω.pos⟩`, as used in `Cube.Space.Model.vol_shift`, `Cube.Space.Model.vol_short`. -/
abbrev spot : Spot Φ := ⟨ω.w, ω.ε, ω.bounded, ω.pos⟩

variable (G) in
/-- Construction for local modules used in `Cube.Space.Model.vol_short`, `Cube.Space.Model.len_defect`. -/
def base : Model G := ⟨zero K, 1, bounded_zero Φ, one_pos, G.vol, G.isVolume, fun _ _ _ => rfl⟩

theorem eventually_int (x : Lam A s) : ∀ᶠ e in atTop, shift A s e * x ∈ Φ.int s ω.w ω.ε := by
  induction x using CubeVolumes.induction with
  | zero => simp
  | add x y h h' => filter_upwards [h, h'] with e h h' using mul_add (shift A s e) x y ▸ add_mem h h'
  | term a γ e =>
    have o := orders (s := s) ω.bounded ω.pos
    filter_upwards [o.bounded (Subring.subset_closure ⟨a, 1, 1, e, rfl⟩)] with e h
    simpa using mul_mem (o.le h) (o.gate γ)

/-- Construction for local modules used in `Cube.Space.Model.vol_shift`, `Cube.Space.Model.vol_short`. -/
def measure : Measure (ω.spot.order s) where
  fn := ω.fn
  right m a h := by simpa only [Spot.open_iff] using ω.is.right m a h
  tri a x b := by simpa only [Spot.open_iff] using ω.is.tri a x b
  add a b := by simpa only [Spot.open_iff] using ω.is.add a b
  perm {ι _ _} _ _ _ m e := by
    classical
    have := ω.is.left ((1 : Matrix ι ι (Lam A s)).submatrix e id) m (Fintype.card_congr e) fun i j => Def.one_mem (e i) j
    rw [show (1 : Matrix ι ι (Lam A s)).submatrix e id * m = m.submatrix e id from Matrix.ext (by simp [mul_apply, one_apply])] at this
    simpa only [Spot.open_iff] using this
  shear {ι μ κ} _ _ _ m n b h h' := by
    classical
    rw [Spot.open_iff] at h h'
    obtain ⟨e, he⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => ω.eventually_int (b i j)).exists
    let d : ι ⊕ μ → ℝ := Sum.elim (fun _ => e) 0
    have k : fromBlocks (1 : Matrix ι ι (Lam A s)) (shift A s e • b) 0 (1 : Matrix μ μ (Lam A s)) * of (fun i k => shift A s (d i) * fromRows m n i k) =
        of fun i k => shift A s (d i) * fromRows (m + b * n) n i k :=
      Matrix.ext (by simp [d, mul_apply, one_apply, mul_add, Finset.mul_sum, mul_assoc])
    have := ω.is.left _ _ rfl (by simp [Def.one_mem, he]) (full_rows h d) (k ▸ full_rows h' d)
    rw [k, ω.is.rows d _ h, ω.is.rows d _ h'] at this; linarith

variable {X : AddSubgroup (ι → Univ (Lam A s))}

omit [Fintype μ] in
theorem open_mul {o : Order (Lam A s)} {p : Matrix ι κ (Lam A s)} {t : Matrix μ κ (Lam A s)} (h : o.Open (fromRows p t))
    {f : Matrix ι ι (Lam A s)} (h' : o.Thick (o.cut (f * p) t)) : o.Open (fromRows (f * p) t) :=
  open_rows.2 ⟨h', (open_rows.1 h).2.mono fun y hy => mem_cut.2 ((mem_cut.1 hy).imp fun x h => by simp [h])⟩

theorem vol_map_le (hX : (ω.spot.order s).IsLat X) {f : Matrix ι ι (Lam A s)} (hf : ∀ i j, f i j ∈ Φ.int s ω.w ω.ε)
    (h' : (ω.spot.order s).Thick (X.map (act f))) : ω.measure.vol (X.map (act f)) ≤ ω.measure.vol X := by
  classical
  obtain ⟨μ, κ, _, _, p, t, h, rfl⟩ := hX.form
  rw [cut_map] at h' ⊢; rw [Measure.vol_cut _ h, Measure.vol_cut _ (open_mul h h')]
  have := ω.is.left (fromBlocks f 0 0 (1 : Matrix μ μ (Lam A s))) (fromRows p t) rfl (by simp [hf, Def.one_mem]) (ω.spot.open_iff.1 h)
  simp [fromBlocks_mul_fromRows] at this
  exact sub_le_sub_right (this (ω.spot.open_iff.1 (open_mul h h'))) _

theorem vol_shift [DecidableEq ι] (hX : (ω.spot.order s).IsLat X) (e : ℝ)
    (h' : (ω.spot.order s).Thick (X.map (act (shift A s e • (1 : Matrix ι ι (Lam A s)))))) :
    ω.measure.vol (X.map (act (shift A s e • (1 : Matrix ι ι (Lam A s))))) = ω.measure.vol X - Fintype.card ι * e := by
  obtain ⟨μ, κ, _, _, p, t, h, rfl⟩ := hX.form
  rw [cut_map] at h' ⊢; rw [Measure.vol_cut _ h, Measure.vol_cut _ (open_mul h h')]
  have := ω.is.rows (Sum.elim (fun _ => e) 0) _ (ω.spot.open_iff.1 h)
  rw [show of _ = fromRows (shift A s e • (1 : Matrix ι ι (Lam A s)) * p) t from Matrix.ext (by simp)] at this
  simp only [measure]; rw [this]; simp; ring

theorem vol_short {X : Spot Φ → AddSubgroup (ι → Univ (Lam A s))} (h : Def (Spot.order s) (shorts A s) X)
    (th : ∀ ω : Spot Φ, (ω.order s).Thick (X ω)) : ω.measure.vol (X ω.spot) = (base G).measure.vol (X (base G).spot) := by
  obtain ⟨μ, κ, _, _, p, t, hp, ht, h⟩ := h
  have k (ω : Model G) : ω.measure.vol (X ω.spot) = G.vol (fromRows p t) - G.vol t := by
    have o := open_rows.2 ⟨(h ω.spot).2 ▸ th ω.spot, (h ω.spot).1⟩
    rw [(h _).2, Measure.vol_cut _ o, ← ω.short _ (ω.spot.open_iff.1 o) (by simp [hp, ht]),
      ← ω.short _ (ω.spot.open_iff.1 (h _).1.open) ht]; rfl
  rw [k, k]

end Model
end GaussianFoundations.Cube.Space
