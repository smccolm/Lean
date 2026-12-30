-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.Volume
import GaussianModel.Foundations.Flow.Constructions

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function mixedEmbedding Set Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {r s : ℝ} {x y : Idele K} {N : ℕ}

instance : T2Space (Class K) := by
  have : DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 K) K) := by
    refine discreteTopology_of_isOpen_singleton_one (isOpen_singleton_of_finite_mem_nhds _
      (((continuous_sub_right (1 : Adele K)).comp (Units.continuous_val.comp continuous_subtype_val)).tendsto' 1 0 (sub_self _)
        (cube_mem_nhds one_half_pos))
      ((finite_singleton 1).subset ?_))
    rintro ⟨_, a, rfl⟩ (m : algebraMap K (Adele K) a - 1 ∈ cube K (1 / 2))
    obtain rfl : a = 1 := Units.ext (sub_eq_zero.1 (eq_zero_of_mem_cube (r := 1 / 2) (by simpa using m) one_half_lt_one))
    exact Subtype.ext (map_one diag)
  have : IsClosed (IdeleGroup.principalSubgroup (𝓞 K) K : Set (Idele K)) := Subgroup.isClosed_of_discreteTopology
  infer_instance

/-- Predicate for metric used in `Ideles.Near.mul`, `Ideles.Near.mono`. -/
def Near (r : ℝ) (x : Idele K) : Prop :=
  ‖arch x.1 - 1‖ ≤ Real.exp r - 1 ∧ ∀ N : ℕ, N ≠ 0 → N * r ≤ 1 → x.1 - 1 ∈ multiples K N

theorem Near.nonneg (h : Near r x) : 0 ≤ r := by simpa using (norm_nonneg _).trans h.1

theorem Near.mono (h : Near r x) (l : r ≤ s) : Near s x := ⟨h.1.trans (by gcongr), fun N n k => h.2 N n (le_trans (by gcongr) k)⟩

theorem Near.mul (p : Near r x) (q : Near s y) : Near (r + s) (x * y) := by
  have e {R : Type} [CommRing R] (a b : R) : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  refine ⟨?_, fun N n l => ?_⟩
  · rw [Units.val_mul, map_mul, Real.exp_add, e, e]
    exact norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le p.1 q.1) p.1) q.1
  · have a := (p.mono (le_add_of_nonneg_right q.nonneg)).2 N n l
    have b := (q.mono (le_add_of_nonneg_left p.nonneg)).2 N n l
    rw [Units.val_mul, e]
    exact add_mem (add_mem (mul_mem_small ⟨le_rfl, a⟩ ⟨le_rfl, integral_of_multiple b⟩).2 a) b

theorem near_atTop (x : Idele K) : ∀ᶠ r in atTop, Near r x := by
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop ‖arch x.1 - 1‖] with r a b
  refine ⟨by linarith [Real.add_one_le_exp r], fun N n l => ?_⟩
  nlinarith [show (1 : ℝ) ≤ N from mod_cast n.bot_lt]

theorem near_nhds (h : 0 < r) : ∀ᶠ x : Idele K in 𝓝 1, Near r x := by
  filter_upwards [((Units.continuous_val (M := Adele K)).sub continuous_const).tendsto' 1 0 (sub_self _)
    (small_mem_nhds ⌊1 / r⌋₊.factorial_ne_zero (sub_pos.2 (Real.one_lt_exp_iff.2 h)))] with x m
  exact ⟨by simpa using m.1, fun N n l => multiples_le (Nat.dvd_factorial n.bot_lt (Nat.le_floor ((le_div_iff₀ h).2 l))) m.2⟩

theorem exists_near_subset {V : Set (Idele K)} (h : V ∈ 𝓝 1) : ∃ r > 0, ∀ x, Near r x → Near r x⁻¹ → x ∈ V := by
  have key {W : Set (Adele K)} (h : W ∈ 𝓝 1) : ∀ᶠ r in 𝓝 0, ∀ x : Idele K, Near r x → x.1 ∈ W := by
    obtain ⟨N, n, sub⟩ := exists_small_subset ((continuous_add_const (1 : Adele K)).tendsto' 0 1 (zero_add _) h)
    filter_upwards [(Continuous.tendsto' (f := fun r => Real.exp r - 1) (by fun_prop) 0 0 (by simp)).eventually_le_const
      (show 0 < (N : ℝ)⁻¹ by positivity), ((continuous_const_mul (N : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const one_pos] with r a b x k
    simpa using sub (a := x.1 - 1) ⟨by simpa using k.1.trans a, k.2 N n b⟩
  rw [Units.isInducing_embedProduct.nhds_eq_comap] at h
  obtain ⟨W, m, sub⟩ := h
  obtain ⟨A, a, B, b, k⟩ := mem_nhds_prod_iff.1 m
  obtain ⟨r, p, a, b⟩ := ((key a).and (key (MulOpposite.continuous_op.tendsto _ b))).exists_gt
  exact ⟨r, p, fun x p q => sub (k ⟨a _ p, b _ q⟩)⟩

theorem near_realIdele (t : ℝ) : Near |t| (realIdele K t) := by
  refine ⟨?_, by simp [mem_multiples]⟩
  have : |-t / finrank ℚ K| ≤ |t| := by
    rw [abs_div, abs_neg, Nat.abs_cast]; exact div_le_self (abs_nonneg _) (mod_cast finrank_pos)
  rw [arch_realIdele, ← map_one (algebraMap ℝ (mixedSpace K)), ← map_sub, norm_le_iff_normAtPlace]
  refine fun w => (normAtPlace_real w _).trans_le (abs_le.2 ⟨?_, ?_⟩)
  · change _ ≤ Real.exp _ - 1
    linarith [Real.add_one_le_exp |t|, Real.add_one_le_exp (-t / finrank ℚ K), (abs_le.1 this).1]
  · exact sub_le_sub_right (Real.exp_le_exp.2 (abs_le.1 this).2) 1

private def gauge (c : Class K) : ℝ := sInf {r | ∃ x : Idele K, ↑x = c ∧ Near r x ∧ Near r x⁻¹}

private theorem gauge_le (p : Near r x) (q : Near r x⁻¹) : gauge (x : Class K) ≤ r :=
  csInf_le ⟨0, fun _ ⟨_, _, h, _⟩ => h.nonneg⟩ ⟨x, rfl, p, q⟩

private theorem of_gauge_lt {c : Class K} (h : gauge c < r) : ∃ x : Idele K, ↑x = c ∧ Near r x ∧ Near r x⁻¹ := by
  obtain ⟨s, k⟩ := ((near_atTop c.out).and (near_atTop c.out⁻¹)).exists
  obtain ⟨s, ⟨x, e, p, q⟩, l⟩ := exists_lt_of_csInf_lt (by exact ⟨s, c.out, c.out_eq, k⟩) h
  exact ⟨x, e, p.mono l.le, q.mono l.le⟩

variable (K) in
/-- Construction for metric used in `Ideles.continuous_seminorm`, `Ideles.flow`. -/
def seminorm : GroupSeminorm (Class K) where
  toFun := gauge
  map_one' := le_antisymm (gauge_le (x := 1) (by simp [Near]) (by simp [Near])) (Real.sInf_nonneg fun _ ⟨_, _, h, _⟩ => h.nonneg)
  mul_le' a b := le_add_of_forall_lt fun r p s q => by
    obtain ⟨x, rfl, a, a'⟩ := of_gauge_lt p
    obtain ⟨y, rfl, b, b'⟩ := of_gauge_lt q
    exact gauge_le (a.mul b) (mul_inv x y ▸ a'.mul b')
  inv' c := by
    have (c : Class K) : gauge c⁻¹ ≤ gauge c := le_of_forall_gt_imp_ge_of_dense fun r p => by
      obtain ⟨x, rfl, a, a'⟩ := of_gauge_lt p
      exact gauge_le a' a
    exact (this c).antisymm (by simpa using this c⁻¹)

theorem continuous_seminorm : Continuous (seminorm K) := by
  have : Tendsto (seminorm K) (𝓝 1) (𝓝 0) := by
    rw [← QuotientGroup.mk_one, QuotientGroup.nhds_eq, tendsto_map'_iff, Metric.nhds_basis_closedBall.tendsto_right_iff]
    intro r p
    filter_upwards [near_nhds p, (continuous_inv.tendsto' 1 1 inv_one).eventually (near_nhds (K := K) p)] with x a b
    exact mem_closedBall_zero_iff.2 ((abs_of_nonneg (apply_nonneg (seminorm K) _)).trans_le (gauge_le a b))
  exact continuous_iff_continuousAt.2 fun c => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun a => abs_sub_map_le_div (seminorm K) a c) (this.comp ((continuous_div_right' c).tendsto' c 1 (div_self' c)))

theorem eq_one_of_seminorm {c : Class K} (h : seminorm K c = 0) : c = 1 := by
  by_contra n
  obtain ⟨r, p, k⟩ := exists_near_subset (QuotientGroup.continuous_mk.tendsto 1 (compl_singleton_mem_nhds (Ne.symm n)))
  obtain ⟨x, e, a, b⟩ := of_gauge_lt (h.trans_lt p)
  exact k x a b e

variable (K)

/-- Construction for metric used in `Ideles.flow`. -/
def pre : Flow.Pre (Class K) :=
  ⟨pos, pos_mul, continuous_pos, isCompact_ker, real K, real_add, pos_real, fun _ _ => mul_comm .., continuous_real⟩

/-- Construction for metric used in `Ideles.pos_toFlow`, `Ideles.toFlow_real`. -/
def flow : Flow :=
  ((pre K).isNorm_supNorm (seminorm K) (fun _ _ => eq_one_of_seminorm) (fun a b => by rw [mul_comm]) continuous_seminorm).flow

/-- `.refl _`, as used in `Ideles.pos_toFlow`, `Ideles.toFlow_real`. -/
def toFlow : Class K ≃ₜ* flow K := .refl _

instance : IsMulCommutative (flow K) := ⟨⟨mul_comm (G := Class K)⟩⟩

variable {K}

@[simp] theorem pos_toFlow (c : Class K) : (flow K).pos (toFlow K c) = pos c := rfl
@[simp] theorem pos_toFlow_symm (z : flow K) : pos ((toFlow K).symm z) = (flow K).pos z := rfl
@[simp] theorem toFlow_real (t : ℝ) : toFlow K (real K t) = (flow K).real t := rfl
@[simp] theorem toFlow_symm_real (t : ℝ) : (toFlow K).symm ((flow K).real t) = real K t := rfl

/-- `Units.map (arch (K := K)).toMonoidHom`, as used in `Ideles.archPart_val`, `Ideles.mem_level_of`. -/
def archPart : Idele K →* (mixedSpace K)ˣ := Units.map (arch (K := K)).toMonoidHom

@[simp] theorem archPart_val (x : Idele K) : (archPart x).1 = arch x.1 := rfl

theorem mem_level_of (p : x.1 - 1 ∈ multiples K N) (q : x⁻¹.1 - 1 ∈ multiples K N) : archIdele (archPart x⁻¹) * x ∈ level K N := by
  have a := add_mem (integral_of_multiple p) (one_mem _)
  have b := add_mem (integral_of_multiple q) (one_mem _)
  rw [sub_add_cancel] at a b
  simp only [mem_level, Units.val_mul, map_mul, arch_archIdele, archPart_val, ev_archIdele, one_mul]
  exact ⟨by rw [← map_mul, x.inv_mul, map_one], fun v => ⟨(a v).antisymm ((inv_le_one₀ (norm_ev_pos v x)).1 (by simpa using b v)), by simpa using p v⟩⟩

theorem exists_archIdele (n : N ≠ 0) {c c' : Class K} (h : N * (3 * dist (toFlow K c) (toFlow K c')) ≤ 1) :
    ∃ y : (mixedSpace K)ˣ, ∃ u ∈ level K N, c' = ↑(archIdele y * u) * c ∧
      ‖y.1 - 1‖ ≤ 6 * dist (toFlow K c) (toFlow K c') ∧ ‖y⁻¹.1 - 1‖ ≤ 6 * dist (toFlow K c) (toFlow K c') := by
  rcases eq_or_ne c c' with rfl | ne
  · exact ⟨1, 1, one_mem _, by simp⟩
  have p := dist_pos.2 ((toFlow K).injective.ne ne)
  have a : |pos (c⁻¹ * c')| ≤ dist (toFlow K c) (toFlow K c') := le_max_left ..
  have b : gauge (real K (-pos (c⁻¹ * c')) * (c⁻¹ * c')) ≤ dist (toFlow K c) (toFlow K c') := le_max_right |pos (c⁻¹ * c')| _
  generalize dist (toFlow K c) (toFlow K c') = d at *
  generalize pos (c⁻¹ * c') = t at *
  obtain ⟨x, e, p, q⟩ : ∃ x : Idele K, x * c = c' ∧ Near (3 * d) x ∧ Near (3 * d) x⁻¹ := by
    obtain ⟨x, e, p, q⟩ := of_gauge_lt (r := 2 * d) (b.trans_lt (by linarith))
    refine ⟨realIdele K t * x, by simp [e, real, realIdele_neg], ((near_realIdele t).mul p).mono (by linarith), ?_⟩
    rw [mul_inv, ← realIdele_neg]
    exact ((near_realIdele _).mul q).mono (by linarith [abs_neg t])
  have l : Real.exp (3 * d) - 1 ≤ 6 * d := by
    have := Real.abs_exp_sub_one_le (x := 3 * d)
    rw [abs_of_nonneg p.nonneg] at this
    linarith [(abs_le.1 (this ((le_mul_of_one_le_left p.nonneg (mod_cast n.bot_lt)).trans h))).2]
  exact ⟨archPart x, _, mem_level_of (p.2 N n h) (q.2 N n h), by simp [e], p.1.trans l, q.1.trans l⟩

theorem lipschitz_of_arch (n : N ≠ 0) {d : Class K → Class K → ℝ} {B C δ : ℝ} (pos : 0 < δ) (bound : ∀ c c', d c c' ≤ B)
    (h : ∀ (c) (y : (mixedSpace K)ˣ) (ε : ℝ), ε ≤ δ → ‖y.1 - 1‖ ≤ ε → ‖y⁻¹.1 - 1‖ ≤ ε →
      ∀ u ∈ level K N, d c (↑(archIdele y * u) * c) ≤ C * ε) :
    ∃ L > 0, ∀ c c', d c c' ≤ L * dist (toFlow K c) (toFlow K c') := by
  have p : 0 < min (1 / N / 3 : ℝ) (δ / 6) := by positivity
  refine ⟨max 1 (max (C * 6) (|B| / min (1 / N / 3 : ℝ) (δ / 6))), by positivity, fun c c' => ?_⟩
  grw [← le_max_right 1]
  rcases le_total (dist (toFlow K c) (toFlow K c')) (min (1 / N / 3) (δ / 6)) with l | l
  · rw [le_min_iff, le_div_iff₀' three_pos, le_div_iff₀' (by positivity)] at l
    obtain ⟨y, u, m, e, a, b⟩ := exists_archIdele n l.1
    grw [← le_max_left, mul_assoc, ← h c y _ (by linarith [l.2]) a b u m, ← e]
  · grw [← le_max_right, ← l, div_mul_cancel₀ _ p.ne', bound, ← le_abs_self]

end GaussianFoundations.Ideles
