-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.SubspaceDrift
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Filter Topology MeasureTheory ProbabilityTheory
variable {L : Lin} [World L] {Z : Flow} {ι α : Type} [Finite ι] [Finite α]

/-- Construction for translation degree used in `Graphs.tendsto_convPow`, `Graphs.exists_power`. -/
def convPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ
  | j + 1 => convPow μ j ∗ μ

theorem tendsto_convPow {μ : Measure ℝ} [IsFiniteMeasure μ] {r ε : ℝ} (m : μ.real .univ = r) (p : 0 < r) (i : Integrable (fun x => x) μ) (hε : 0 < ε) :
    Tendsto (fun j => (convPow μ j).real {x | ε ≤ |x / (j + 1) - (∫ x, x ∂μ) / r|} / r ^ (j + 1)) atTop (𝓝 0) := by
  obtain ⟨ν, _, rfl⟩ : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ μ = ENNReal.ofReal r • ν := by
    have : NeZero μ := ⟨by rintro rfl; simp [← m] at p⟩
    exact ⟨(μ .univ)⁻¹ • μ, inferInstance, by rw [← m, ofReal_measureReal, smul_smul, ENNReal.mul_inv_cancel (NeZero.ne _) (by simp), one_smul]⟩
  rw [integrable_smul_measure (by simpa) (by simp)] at i
  obtain ⟨Ω, _, P, X, mX, law, ind, _⟩ := exists_iid ℕ ν
  have e j : convPow (ENNReal.ofReal r • ν) j = ENNReal.ofReal r ^ (j + 1) • P.map (∑ k ∈ .range (j + 1), X k) := by
    induction j with
    | zero => simp [convPow, (law 0).map_eq]
    | succ j ih =>
      rw [convPow, ih, Finset.sum_range_succ _ (j + 1), (ind.indepFun_sum_range_succ mX _).map_add_eq_map_conv_map (by fun_prop) (mX _),
        (law _).map_eq, Measure.conv_smul_left, Measure.conv_smul_right, smul_smul, ← pow_succ]
  have s := strong_law_ae_real X (((law 0).map_eq ▸ i).comp_measurable (mX 0)) (fun _ _ h => ind.indepFun h) fun k => (law k).identDistrib (law 0)
  refine ((tendstoInMeasure_iff_measureReal_norm.1 (tendstoInMeasure_of_tendsto_ae (fun _ => Measurable.aestronglyMeasurable (by fun_prop)) s) ε hε).comp
    (tendsto_add_atTop_nat 1)).congr fun j => ?_
  rw [e, measureReal_ennreal_smul_apply, map_measureReal_apply (by fun_prop) (by measurability)]
  simp [(law 0).integral_eq, p.le, p.ne']

theorem excess_le_of_slopes₂ {S} {K : L.Sub α} {Y' Y : L.Sub ι} {N : L.Sub (α × ι)} (n : Neutral N) (k : Bdl K) (s : IsSubbundlePair Y' Y) (o : On S K)
    (o' : On Sᶜ Y') (oY : On Sᶜ Y) {a g : ℝ} (h : SlopesLe 0 K ⊤ a) (h' : SlopesLe 0 Y' Y (-a - g)) (b : ℝ) :
    g * exc N (K.left ι ⊔ Y'.right α) ≤ (g + a - b) * exc N (K.left ι ⊔ Y.right α) + (Nat.card α - rk K) * h0 Y ⊤ b := by
  have p := adds_tens_quot k s.2 ⟨S, o, oY⟩
  have q := adds_tens_quot k s.1 ⟨S, o, o'⟩
  have l : Y'.right α ≤ Y.right α := by gcongr; exact s.3
  have sub : IsSubbundlePair (K.left ι ⊔ Y'.right α) (K.left ι ⊔ Y.right α) := ⟨q.isSubbundlePair_tensor.1, p.isSubbundlePair_tensor.1, sup_le_sup_left l _⟩
  have r := adds_tens (X := ⊤) ⟨k, Bdl.top, le_top⟩ s ⟨S, by in_class, by in_class⟩
  have t (Y : L.Sub ι) : (⊤ : L.Sub α).tens Y = Y.right α := by ext; simp
  rw [t, t] at r
  have r := r.alike (alike_of_sup_inf r.isSubbundlePair_tensor sub (by order) (by rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ l, sup_comm, tens])
    (by linarith [p.ht_eq, q.ht_eq, r.ht_eq]))
  have key {U V : L.Sub (α × ι)} (s : IsSubbundlePair U V) w := (le_h0 ⟨Bdl.inf s.1 n.1, Bdl.inf s.2 n.1, inf_le_inf_right N s.3⟩ (Bdl.inf s.2 n.1)
    (inf_le_inf_right N s.3) le_rfl w).trans (h0_inf_le s n.1 w)
  have h1 := (key sub g).trans_eq ((r.le h h').h0_eq sub (by linarith))
  have h2 := (key p.isSubbundlePair_tensor (b - a)).trans (p.h0_le h _)
  rw [top_inf_eq, n.2, rk_top, add_sub_cancel] at h2
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm N, inf_comm N]; linarith [ht_nonneg (Bdl.inf sub.1 n.1)]

theorem excess_left_le {S} {K K' : L.Sub α} {Y' Y : L.Sub ι} (N : L.Sub (α × ι)) (l : K ≤ K') (l' : Y' ≤ Y) (o : On S K) (oK : On S K')
    (o' : On Sᶜ Y') (oY : On Sᶜ Y) : exc N (K.left ι) ≤
      exc N (K.left ι ⊔ Y.right α) + exc N (K'.left ι ⊔ Y'.right α) + (rk K' - rk K) * rk Y + (Nat.card α - rk K') * rk Y' := by
  have a : Y'.right α ≤ Y.right α := by gcongr
  have b : K.left ι ≤ K'.left ι := by gcongr
  have h := rk_sup_add_inf (K.left ι ⊔ Y.right α) (K'.left ι ⊔ Y'.right α)
  rw [sup_sup_sup_comm, sup_eq_right.2 b, sup_eq_left.2 a, rk_left_sup_right ⟨S, oK, oY⟩, rk_left_sup_right ⟨S, o, oY⟩, rk_left_sup_right ⟨S, oK, o'⟩] at h
  have t := excess_triangle₄ N ((K.left ι ⊔ Y.right α) ⊓ (K'.left ι ⊔ Y'.right α)) (K.left ι)
  rw [excess_of_ge₂ (le_inf le_sup_left (le_sup_of_le_left b)), rk_left] at t
  linarith [excess_inf_le₂ N (K.left ι ⊔ Y.right α) (K'.left ι ⊔ Y'.right α)]

variable [Sheaves L] [Places L] [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphHeights c] {Y : L.Sub ι}

theorem exists_thin (e : c.Expr Y) (o : On c.σ.sitesᶜ Y) (u : Z) (k : ℕ) {η : ℝ} (hη : 0 < η) : ∃ D : c.Div, 0 < D.mass ∧ D.mass ≤ 1 ∧ Bdl (D.K k) ∧
    ht (D.K k) ≤ (Z.exp u * k + η) * D.mass ∧ exc (c.σ.Γ k (sheaf Y)) ((D.K k).left ι ⊔ (c.tr u Y).right _) ≤ η * D.mass := by
  have a := c.alg_of_expr e
  obtain ⟨δ, hδ, small⟩ := c.exists_drift_le a hη
  obtain ⟨t, l, l', s⟩ := c.S.exists_bump (Metric.ball_mem_nhds 1 hδ)
  have p := c.S.isProfile_bump l
  have μ0 := c.S.integral_bump_pos l l'
  obtain ⟨M, hM⟩ := (c.S.continuous_bump l).bddAbove_range_of_hasCompactSupport p.compact
  have ev C {x : ℝ} (h : 0 < x) : ∀ᶠ h in 𝓝 0, h * C < x := ((continuous_mul_const C).tendsto' 0 0 (by simp)).eventually_lt_const h
  obtain ⟨h, h0, h1, h2, h3⟩ := ((ev M hδ).and ((ev (∫ σ, c.S.bump t σ) one_pos).and (ev (Z.exp u * 450 * c.S.C₀ ^ 2) (mul_pos hη μ0)))).exists_gt
  have p := (p.shift u).smul h0.le
  have m : (c.graph (h • Z.shift u (c.S.bump t))).mass = h * ∫ σ, c.S.bump t σ := by simp [c.mass_graph p, integral_const_mul]
  have H := GraphHeights.out (c := c) (k := k) u l l' h0 k.cast_nonneg le_rfl
  simp only [Sections.T_self, inf_top_eq] at H
  refine ⟨_, m ▸ mul_pos h0 μ0, m ▸ h2.le, H.1, H.2.trans (by rw [m]; nlinarith), ?_⟩
  rw [c.mass_graph p]
  refine c.exc_sections_le_of_drift_le a (c.alg_tr u a) (c.isBundle_of_expr e) o (c.on_tr u o) p (fun σ q => ?_) k
  rw [c.tr_tr]
  refine small _ ?_ _ ((mul_le_mul_of_nonneg_left (hM ⟨_, rfl⟩) h0.le).trans h1.le)
  rw [← dist_inv_inv]; simpa using s (subset_tsupport _ (pos_of_mul_pos_right q h0.le).ne')

theorem slopes_tr_le (e : c.Expr Y) (o : On c.σ.sitesᶜ Y) (u : Z) {k : ℕ} (k1 : (1 : ℝ) ≤ k) {a g ρ : ℝ} (ha : 0 < a) (hg : 0 < g)
    (l : Z.exp u * k ≤ (1 - ρ) * a) : ρ * (rk Y - (slopes ⊥ (c.tr u Y)).real (.Ici (-a - g))) ≤ (slopes ⊥ Y).real (.Iio (1 - k)) := by
  have s : IsSubbundlePair ⊥ Y := ⟨Bdl.bot, c.isBundle_of_expr e, bot_le⟩
  have s' : IsSubbundlePair ⊥ (c.tr u Y) := ⟨Bdl.bot, c.isBundle_of_expr (c.expr_tr u e), bot_le⟩
  have r := c.reg_of_alg (c.alg_of_expr e)
  have rP := Constants.regular_step s c.Reg.bot r (1 - k)
  have oP := on_step s (Class.bot _) o (1 - k)
  have ou := c.on_tr u o
  have o' := on_step s' (Class.bot _) ou (-a - g)
  rw [slopes_Ici s', slopes_Iio s, rk_bot, sub_zero]
  have d0 := rk_mono (step_le s' (-a - g))
  rw [c.rk_tr, ← sub_nonneg] at d0
  generalize hd : rk Y - rk (step ⊥ (c.tr u Y) (-a - g)) = d at d0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, hb, b0⟩ := (((tendsto_h0 ⟨s'.2, Bdl.top, le_top⟩).eventually_lt_const (mul_pos hg (half_pos hε))).and (eventually_le_atBot 0)).exists
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos hε) (d / a + 1 + (g + a - b) / g)
  obtain ⟨D, m0, m1, bK, hK, thin⟩ := exists_thin c e o u k hη
  have sK : IsSubbundlePair (D.K k) ⊤ := ⟨bK, Bdl.top, le_top⟩
  have oK := on_step sK (D.on_K k) (Class.top _) a
  have lK := le_step sK a
  have h1 := (D.exc_sections_mem_Icc₂ rP (bundle_step s _) oP k).1.trans (excess_mono₃ (c.σ.Γ_mono (c.σ.dom_sheaf rP oP) (c.σ.dom_sheaf r o) (sheaf_mono s.2 (step_le s _))) le_rfl)
  rw [← sheaf_bot, H1_sheaf (subquotient_left_step s _), (slopesGe_step s _).h1_eq (subquotient_left_step s _) (by linarith)] at h1
  have h2 := excess_left_le (c.σ.Γ k (sheaf Y)) lK (step_le s' (-a - g)) (D.on_K k) oK o' ou
  have h3 := excess_le_of_slopes₂ (c.C.neutral (c.σ.const_Γ k (sheaf Y))) (bundle_step sK a) (subquotient_step_right s' _) oK o' ou (slopesLe_step sK a) (slopesLe_step s' _) b
  have h4 := (excess_mono₃ le_rfl (sup_le_sup_right (left_mono (κ := ι) lK) _)).trans thin
  have h5 := (mul_step_le_ht sK a).trans hK
  have h6 := rk_mono lK
  rw [D.rk_K, max_eq_left (by linarith)] at h2 h5 h6
  rw [Nat.card_fin] at h2 h3; rw [c.rk_tr] at h2
  generalize step (D.K k) ⊤ a = K' at *
  have h7 : rk K' - (k - D.mass) ≤ (1 - ρ + η / a) * D.mass := le_of_mul_le_mul_left (h5.trans (by field_simp; linarith)) ha
  have h8 := le_of_mul_le_mul_left (c := ((g + a - b) / g * η + ε / 2) * D.mass) (h3.trans <|
    (add_le_add (mul_le_mul_of_nonneg_left h4 (by linarith)) (mul_le_mul (show k - rk K' ≤ D.mass by linarith) hb.le
      (h0_nonneg ⟨s'.2, Bdl.top, le_top⟩ _) m0.le)).trans_eq (by field_simp)) hg
  refine le_of_mul_le_mul_left ?_ m0
  have := mul_le_mul_of_nonneg_left h7 d0
  have := mul_le_mul_of_nonneg_left small.le m0.le
  subst hd; simp only [div_eq_mul_inv] at *; linarith

omit [RegularDivisors L] [MovingDivisors c] [Graphs c] [GraphHeights c] in
theorem exists_power (e : c.Expr Y) (j : ℕ) : ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ), c.Expr X ∧ On c.σ.sitesᶜ X ∧ rk X = rk Y ^ (j + 1) ∧
    ∀ u, slopes ⊥ (c.tr u X) = convPow (slopes ⊥ (c.tr u Y)) j := by
  have s {ι : Type} [Finite ι] {Y : L.Sub ι} (e : c.Expr Y) u : IsSubbundlePair ⊥ (c.tr u Y) := ⟨Bdl.bot, c.isBundle_of_expr (c.expr_tr u e), bot_le⟩
  have copy g u : slopes ⊥ (c.tr u (perm g Y)) = slopes ⊥ (c.tr u Y) := by simpa using slopes_perm g (s e u)
  induction j with
  | zero => obtain ⟨g, o⟩ := exists_on_compl c.σ.countable Y; exact ⟨_, ‹_›, _, Constants.expr_perm g e, o, by simp, copy g⟩
  | succ j ih =>
    obtain ⟨κ, _, X, x, o, r, h⟩ := ih
    obtain ⟨S, n, oS⟩ := exists_on X
    obtain ⟨g, o'⟩ := exists_on_compl (n.union c.σ.countable) Y
    have p : On Sᶜ (perm g Y) := On.mono o' (by simp)
    have e' := Constants.expr_perm g e
    refine ⟨_, inferInstance, X.tens (perm g Y), c.Expr.tens x e', (On _).tens o (On.mono o' (by simp)), by rw [rk_tens ⟨S, oS, p⟩, r, Emb.rk_eq, ← pow_succ], fun u => ?_⟩
    rw [PHom.map_tens _ (c.alg_of_expr x) (c.alg_of_expr e'), convPow, ← h, ← copy g,
      ← (adds_tens_sub (s x u) (s e' u).2 ⟨S, (On _).prod (Class.bot _) (c.on_tr u oS), c.on_tr u p⟩).slopes_eq]; simp

theorem ht_tr_le (e : c.Expr Y) (u : Z) : ht (c.tr u Y) ≤ Z.exp u * ht Y := by
  obtain z | r := (rk_nonneg Y).eq_or_lt'
  · simp [rk_eq_zero.1 z]
  by_contra! l
  have x := Z.exp_pos u
  have h0 := div_nonneg (ht_nonneg (c.isBundle_of_expr e)) r.le
  have lln u {d} (hd : 0 < d) := have s : IsSubbundlePair ⊥ (c.tr u Y) := ⟨Bdl.bot, c.isBundle_of_expr (c.expr_tr u e), bot_le⟩
    integral_slopes s ▸ tendsto_convPow (by simpa using slopes_univ s) r (integrable_slopes s) hd
  rw [← div_lt_div_iff_of_pos_right r, mul_div_assoc, ← sub_pos] at l
  obtain ⟨d, hd, small⟩ := exists_pos_mul_lt l (2 * Z.exp u + 2)
  have t := lln 1 hd
  have t' := lln u hd
  simp only [c.tr_one, ht_bot, zero_sub, neg_div, sub_neg_eq_add] at t t'
  generalize ht Y / rk Y = h at *
  generalize ht (c.tr u Y) / rk Y = h' at *
  obtain ⟨ρ, hρ, lt⟩ := exists_pos_mul_lt (show 0 < h' - 2 * d - Z.exp u * (h + 2 * d) by linarith) (h' - 2 * d)
  obtain ⟨j, bad, big⟩ := ((t.eventually_lt ((t'.const_sub 1).const_mul ρ) (by simpa)).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually_ge_atTop 2)).exists
  obtain ⟨κ, _, X, e, o, rX, s⟩ := exists_power c e j
  have n0 : (0 : ℝ) < j + 1 := by positivity
  have p : 0 ≤ (j + 1) * (h + d) := by positivity
  obtain ⟨k, k1, k2⟩ : ∃ k : ℕ, (j + 1) * (h + d) + 1 ≤ k ∧ k ≤ (j + 1) * (h + 2 * d) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩
  have key := slopes_tr_le c e o u (k := k) (by linarith) (a := (j + 1) * (h' - 2 * d)) (ρ := ρ)
    (mul_pos n0 (by linarith [mul_nonneg x.le h0, mul_pos x hd])) (mul_pos n0 hd)
    (by linarith [mul_le_mul_of_nonneg_left k2 x.le, mul_lt_mul_of_pos_left lt n0])
  have s1 := s 1
  simp only [c.tr_one] at s1
  have r0 : 0 < rk X := rX ▸ pow_pos r _
  rw [← s1, ← s u, ← rX, one_sub_div r0.ne', ← mul_div_assoc, div_lt_div_iff_of_pos_right r0] at bad
  refine bad.not_ge (le_trans ?_ (key.trans (measureReal_mono fun y (m : y < _) => (le_abs' (a := d) (b := y / (j + 1) + h)).2 (.inl ?_))))
  · refine mul_le_mul_of_nonneg_left (sub_le_sub_left (measureReal_mono fun y (m : _ ≤ y) =>
      (le_abs' (a := d) (b := y / (j + 1) + h')).2 (.inr ?_)) _) hρ.le
    rw [← sub_le_iff_le_add, le_div_iff₀ n0]; linarith
  · rw [← le_sub_iff_add_le, div_le_iff₀ n0]; linarith

theorem ht_tr (e : c.Expr Y) (u : Z) : ht (c.tr u Y) = Z.exp u * ht Y := (ht_tr_le c e u).antisymm <| by
  simpa [le_inv_mul_iff₀ (Z.exp_pos u)] using ht_tr_le c (c.expr_tr u e) u⁻¹

end GaussianFoundations.Graphs
