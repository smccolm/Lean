-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Orders.Formula
import GaussianModel.Foundations.Places.Fibre.Main
import GaussianModel.Foundations.Places.Values

noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {V V' : L.Div}

theorem isLat_ideal (V : L.Div) : IsLat (ideal V) ⊤ := ⟨le_top, by simp, by simp⟩

/-- `.of (lat (ideal V) ⊤)`, as used in `Places.Proof.divisorIdeal`. -/
def divLat (V : L.Div) : Lim (Lat L) := .of (lat (ideal V) ⊤)

theorem below_div (h : V ≤ V') : Below (divLat V) (divLat V') := by
  simp [Below, divLat, ← Lim.of_sub, (isLat_ideal V).col_sub (isLat_ideal V') (by simp), len_of_le (ideal_anti h)]

/-- `.mk (below_div (le_refl V))`, as used in `Places.Proof.lenMod_div`, `Places.Proof.integral_div`. -/
def divisorIdeal (V : L.Div) : IdealMonoid₂ (Lim (Lat L)) := .mk (below_div (le_refl V))

theorem col_divLat (h : 0 ≤ V) : (lat (ideal V) ⊤).col = ddeg V := by simp [(isLat_ideal V).col, height_ideal h]
theorem integral_div (h : 0 ≤ V) : ∫ v, depth (divisorIdeal V) v = ddeg V := (integral_depth _).trans ((IdealMonoid₂.col_congr (IdealMonoid₂.rep_mk _)).trans (col_divLat h))

theorem depth_div_add (h : 0 ≤ V) (k : 0 ≤ V') : ∀ᵐ v, depth (divisorIdeal (V + V')) v = depth (divisorIdeal V) v + depth (divisorIdeal V') v := by
  convert ae_depth_add (divisorIdeal V) (divisorIdeal V')
  simp [divisorIdeal, ← IdealMonoid₂.mk_add, divLat, ← Lim.of_add, lat_add (isLat_ideal V) (isLat_ideal V') (by simp), ideal_add h k]

theorem depth_div_inf (h : 0 ≤ V) (k : 0 ≤ V') : ∀ᵐ v, depth (divisorIdeal (V ⊓ V')) v = min (depth (divisorIdeal V) v) (depth (divisorIdeal V') v) := by
  have : divisorIdeal (V ⊓ V') = divisorIdeal V ⊓ divisorIdeal V' := by
    simp [divisorIdeal, ← IdealMonoid₂.mk_inf, divLat, ← Lim.of_inf, lat_inf (isLat_ideal V) (isLat_ideal V') (by simp), ideal_inf h k]
  filter_upwards [ae_ord_ne_top (divisorIdeal V), ae_ord_ne_top (divisorIdeal V')] with v a b using by simp [this, depth, ENNReal.toReal_min a b]

theorem depth_div_smul {c : ℝ} (h : 0 ≤ V) (p : 0 ≤ c) : ∀ᵐ v, depth (divisorIdeal (c • V)) v = c * depth (divisorIdeal V) v := by
  have e {V : L.Div} (h : 0 ≤ V) (n : ℕ) : ∀ᵐ v, depth (divisorIdeal ((n : ℝ) • V)) v = n * depth (divisorIdeal V) v := by
    induction n with
    | zero => simpa using depth_div_add (le_refl (0 : L.Div)) le_rfl
    | succ n ih => filter_upwards [ih, depth_div_add (smul_div_nonneg n.cast_nonneg h) h] with v a b using by simp [add_smul, a, b, add_mul]
  have k := smul_div_nonneg p h
  have l (n : ℕ) : ∀ᵐ v, ⌊c * n⌋₊ * depth (divisorIdeal V) v ≤ n * depth (divisorIdeal (c • V)) v := by
    filter_upwards [e h ⌊c * n⌋₊, e k n, ae_ord_ne_top (divisorIdeal ((n : ℝ) • c • V))] with v a b f
    rw [← a, ← b]; refine ENNReal.toReal_mono f (ord_mono (((IdealMonoid₂.rep_mk _).1.trans (below_div ?_)).trans (IdealMonoid₂.rep_mk _).2) v)
    rw [smul_smul, mul_comm _ c]; exact fun i => mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (h i)
  refine EventuallyEq.symm ((integral_eq_iff_of_ae_le ((integrable_depth _).const_mul c) (integrable_depth _) ((ae_all_iff.2 l).mono fun v l => ?_)).1
    (by simp [integral_const_mul, integral_div, h, k]))
  refine le_of_tendsto' (((tendsto_nat_floor_mul_div_atTop p).comp tendsto_natCast_atTop_atTop).mul_const _) fun n => ?_
  exact (div_mul_eq_mul_div ..).trans_le (div_le_of_le_mul₀ n.cast_nonneg (by simp) ((l n).trans_eq (mul_comm ..)))

theorem ae_rand_ideal {Λ : Type} [Limits Λ] {z : Λ} (h : Below z z) : ∀ᵐ v, rand z v = .dirac (ord (.mk h) v) := by
  have e := ofReal_col_inf_ideal z h
  have l := lintegral_tails_le z
  simp only [tails, lintegral_real_Ioi] at l
  rw [h.col_inf] at e
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le (.of_forall fun v => lintegral_mono fun _ => min_le_left ..) (e.symm.trans_ne (by simp))
      ((random (p := True) z).lintegral measurable_id' measurable_snd).aemeasurable (l.trans_eq e),
    ae_eq_of_ae_le_of_lintegral_le (.of_forall fun v => (lintegral_mono fun _ => min_le_right ..).trans_eq (by simp)) (e.symm.trans_ne (by simp))
      (measurable_ord _).aemeasurable ((ofReal_col h).ge.trans_eq e), ae_ord_ne_top (.mk h)] with v a b f
  have x := ae_eq_of_ae_le_of_lintegral_le (.of_forall fun _ => min_le_left ..) (b.trans_ne f) aemeasurable_id a.ge
  have y := ae_eq_of_ae_le_of_lintegral_le (.of_forall fun _ => min_le_right ..) (b.trans_ne f) aemeasurable_const (by simp [b])
  simpa using Measure.map_congr (x.symm.trans y)

theorem lenMod_div (h : 0 ≤ V) (F : L.Sheaf ι) : lenMod (depth (divisorIdeal V)) F = len F ((ideal V).pow ι) := by
  obtain ⟨Ψ, d, t⟩ := dens_tail F
  have e := cut_top_eq (F := F) (isLat_ideal V) (by simp) (by simp)
  have k : cut F ⊤ (lat (ideal V) ⊤) = ∫ v, prim (tail F) v (depth (divisorIdeal V) v) :=
    (tendsto_const_nhds_iff.1 (t (divLat V))).trans (d.eq (below_div le_rfl))
  rw [k, col_divLat h, ← integral_div h, ← integral_const_mul,
    ← integral_sub ((integrable_depth _).const_mul _) (d.integrable (integrable_depth _))] at e
  simp at e
  exact (integral_congr_ae (.of_forall fun v => lenTo_eq F v (depth_nonneg ..))).trans e.symm

theorem exists_share (x : Lat L) : ∃ s, Continuous s ∧ ∀ᵐ v, tails (rand (Lim.of x)) v 0 = s v := by
  obtain ⟨g, c, e⟩ := (idealSpectrum _).exists_continuous (((random (p := True) (Lim.of x)).measurable_tails.comp (measurable_prodMk_right (y := 0))).ennreal_ofReal)
  exact ⟨_, (ENNReal.continuous_truncateToReal ENNReal.one_ne_top).comp c, e.mono fun v h => by
    simp [← h, ENNReal.truncateToReal, tails, prob_le_one]; rfl⟩

/-- `(exists_share x).choose`, as used in `Places.Proof.part_def`, `Places.Proof.part_spec`. -/
irreducible_def part (x : Lat L) : Spot (Lim (Lat L)) → ℝ := (exists_share x).choose

theorem part_spec (x : Lat L) : Continuous (part x) ∧ ∀ᵐ v, tails (rand (Lim.of x)) v 0 = part x v := part_def x ▸ Exists.choose_spec (exists_share x)

theorem eventually_thin {Λ : Type} [Lattices Λ] {N : Lim Λ} {x : Λ} {s ε : ℝ} (q : 0 < ε) (b : Below N N) (p : 0 < col N)
    (h : ∀ z, Below z N → |col (Lim.of x ⊓ z) - s * col z| ≤ ε * col z) :
    ∀ᶠ n in hyperfilter ℕ, ∀ y, (∀ w, col (y - w) ≤ col (N.seq n - w)) → |col (x ⊓ y) - s * col y| ≤ 2 * ε * col (N.seq n) := by
  by_contra k
  have i n : Nonempty {y // ∀ w, col (y - w) ≤ col (N.seq n - w)} := ⟨⟨_, fun _ => le_rfl⟩⟩
  obtain ⟨y, k⟩ := (skolem (α := fun n => {y // ∀ w, col (y - w) ≤ col (N.seq n - w)})
    (P := fun n y => 2 * ε * col (N.seq n) < |col (x ⊓ y.1) - s * col y.1|)).1 ((Ultrafilter.eventually_not.2 k).mono fun _ h => by simpa using h)
  let z := N.ofLe (fun n => (y n).1) fun n => by simpa [col_sub] using (y n).2 0
  have l : Below z N := le_trans (le_of_tendsto_of_tendsto' (z - N).tendsto (N - N).tendsto fun n => (y n).2 _) b
  have := le_of_tendsto_of_tendsto (N.tendsto.const_mul (2 * ε)) ((Lim.of x ⊓ z).tendsto.sub (z.tendsto.const_mul s)).abs (k.mono fun _ h => h.le)
  nlinarith [h z l, l.col_le]

theorem exists_fibre (v : Spot (Lim (Lat L))) : ∃ Φ : Fibre L, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι),
    letI := Φ.tensor; rk (Φ.image F) = rk (sat F) * (1 - part (tor F) v) := by
  have (T : Finset (Lat L × Ioi (0 : ℝ))) : ∃ N : Lat L, 0 < col N ∧ ∀ a ∈ T, ∀ y, (∀ w, col (y - w) ≤ col (N - w)) →
      |col (a.1 ⊓ y) - part a.1 v * col y| ≤ 2 * a.2.1 * col N := by
    obtain ⟨N, p, h⟩ := exists_thin v (fun a : Lat L × Ioi (0 : ℝ) => Lim.of a.1) (s := fun a => part a.1) (ε := (·.2.1))
      (fun a => (part_spec a.1).1) (fun a => (part_spec a.1).2)
      (fun a => a.2.2) T
    obtain ⟨n, k⟩ := ((N.rep.tendsto.eventually_const_lt p).and (T.eventually_all.2 fun a k => eventually_thin a.2.2 N.below p (h a k))).exists
    exact ⟨_, k⟩
  choose N p h using this
  choose Y X e l _ using fun T => (N T).exists_rep (⊤ : L.Sheaf Unit)
  simp only [← e] at p h
  refine Thin.exists_fibre ⟨fun F => rk (sat F) * (1 - part (tor F) v), _, atTop, inferInstance, Y, X,
    fun T => (l T).le.lt_of_ne fun e => (p T).ne' (by rw [col_eq, (l T).col, e]; simp), fun T => (l T).sat_eq.ge, fun F ε q => ?_⟩
  obtain ⟨δ, q, k⟩ := exists_pos_mul_lt q (2 * rk (sat F))
  filter_upwards [eventually_ge_atTop {(tor F, ⟨δ, q⟩)}] with T m g X' Y' a b c x y
  have u := (l T).upper (a.trans b) c
  have w := ((l T).upper a (b.trans c)).lower b c
  have r {Y X : L.Sheaf Unit} (h : IsLat Y X) : len X Y = rk (sat X) * (lat Y X).col := by rw [h.col, len_of_ge h.le, mul_div_cancel₀ _ h.pos.ne']
  have t : cut (move g F) ⊤ (lat Y' X') = cut F ⊤ (lat Y' X') := by simpa using cut_move (lat Y' X') g F ⊤
  rw [cut_top_eq w y x, t, cut_top, cut_tor, r w, r (l T), u.sat_eq, mul_left_comm, mul_left_comm ε, ← mul_sub, abs_mul, abs_of_pos u.pos]
  refine mul_le_mul_of_nonneg_left ?_ u.pos.le
  have h := abs_le.1 (h T _ (Finset.singleton_subset_iff.1 m) _ ((l T).col_sub_le w a c))
  have p := p T
  simp only [col_eq] at h p
  rw [sheafCorank, abs_le]; constructor <;> nlinarith [rk_nonneg (sat F), h.1, h.2]

instance (priority := 50) _root_.GaussianFoundations.Places.instPlaces : Places L where
  law_product h v := (product_laws h v).1
  tail_left_sup_right h v := (product_laws h v).2
  tail_sup_inf i a b l := (sup_inf_laws (Lies.apart_compl i a) (Lies.apart_compl i b) l).1
  tail_sorted h := tail_sorted h
  law_words := law_words
  hiddenLength_sup_pow h := (pow_laws h).2.2.2
  hiddenLength_sorted_le h _ _ a b k := (hiddenLength_sorted_le h a b k).2
  hiddenLength_words := hiddenLength_words
  order V := depth (divisorIdeal V)
  order_nonneg _ := depth_nonneg _
  measurable_order _ := measurable_depth _
  integrable_order _ := integrable_depth _
  integral_order := integral_div
  order_add := depth_div_add
  order_inf := depth_div_inf
  order_smul := depth_div_smul
  law_ideal {V} _ := by
    filter_upwards [ae_rand_ideal (below_div (le_refl V)), ae_ord_ne_top (divisorIdeal V)] with v h f
    rw [law_eq_smul_dirac_add_smul_rand, depth, ENNReal.ofReal_toReal f]; exact Eq.trans (by simp [sheafCorank, own, divLat]) h
  lenMod_order := lenMod_div
  fibre v := (exists_fibre v).choose
  continuous_rk_image F := (continuous_const.mul (continuous_const.sub (part_spec (tor F)).1)).congr
    fun v => ((exists_fibre v).choose_spec F).symm
  ae_rk_image F := (part_spec (tor F)).2.mono fun v h => ((exists_fibre v).choose_spec F).trans (by rw [tail_eq, h, sheafCorank]; ring)
  tail_inf_comap f _ _ b h := by simpa only [ENNReal.ofReal_zero, tsub_pos_iff_lt] using tail_inf_comap f b h le_rfl

end GaussianFoundations.Places.Proof
