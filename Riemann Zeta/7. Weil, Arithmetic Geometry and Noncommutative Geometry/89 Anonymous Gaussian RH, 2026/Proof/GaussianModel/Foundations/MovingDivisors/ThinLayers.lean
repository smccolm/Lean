-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.MovingDivisors.Parts

noncomputable section
namespace GaussianFoundations.Curve.Div
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set TopologicalSpace
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] {S : Set Z}
  {ι : Type} [Finite ι] {B X Y : L.Sub ι} {D' D E : c.Div} {𝒟 : Set c.Div} {ε η : ℝ}

omit [RegularDivisors L] in
theorem layer_nonneg (k) : 0 ≤ D'.layer D B X k := exc_nonneg _ _

theorem layer_le_dist (k) : D'.layer D B X k ≤ Nat.card ι * dist D' D := by
  grw [layer, inf_le_right, ← le_sup_left, excess_left₂, excess_le_dist₂, dist_K_le]

theorem layer_le_add (l : D' ≤ D) (x : On c.σ.sitesᶜ X) (y : On c.σ.sitesᶜ Y) (k) :
    D'.layer D B Y k ≤ D'.layer D B X k + exc X Y * dist D' D := by
  have i (D : c.Div) {X : L.Sub ι} (x : On c.σ.sitesᶜ X) := On.indep_compl (D.on_K k) x
  have e := (isProduct_tens (L := L) (ι := Fin k) (κ := ι)).flip.excess_layer₂ (i D' x) (i D x) (i D' y) (i D y) (K_anti l k)
  have inside X : D'.layer D B X k = exc (c.σ.Γ k (sheaf B) ⊓ (D'.K k).left ι) ((D.K k).tens ⊤ ⊔ (D'.K k).tens X) := by
    rw [tens_top, tens, inf_comm _ (X.right _), ← sup_inf_assoc_of_le _ (left_mono (K_anti l k)), layer, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order
  rw [← GaussianFoundations.dist_of_le (K_anti l k), dist_comm] at e
  grw [inside, inside, ← dist_K_le D' D k, ← e]
  exacts [excess_triangle₄ _ _ _, exc_nonneg _ _]

theorem layer_le_integral (a : c.Alg B) (o : On c.σ.sitesᶜ B) (l : D' ≤ D) : ∀ᶠ y : c.Point in c.generic, ∀ s w, Integrable w →
    (∀ᵐ v, (D y v - D' y v) * (Nat.card ι - tail (sheaf B ⊔ sheaf (y (c.tr s B))) v (D y v - D' y v) - rk B) ≤ w v) →
      ∀ k, D'.layer D B (c.tr s B) k ≤ ∫ v, w v := by
  filter_upwards [D.good, D'.good, le_iff.1 l, c.eventually_dom a,
    eventually_countable_forall.2 fun k => c.eventually_dom (c.alg_of_const (c.σ.const_Γ k (sheaf B)))] with y g g' l d γ s w i h k
  have := g.dom k; have := g'.dom k; have t := y.dom_tr s d
  rw [layer, ← y.emb.exc_apply_apply (by in_class) (by in_class)]
  simp (disch := in_class) only [PHom.map_inf, PHom.map_sup, PHom.map_left, PHom.map_right, g.apply_K, g'.apply_K, y.map_const (c.σ.const_Γ _ _)]
  refine (c.σ.vanLaws.layer (c.σ.dom_sheaf (c.reg_of_alg a) o) (y.const _) (y.on (c.on_tr s o)) (D'.regular y) (D.regular y) l k).trans ?_
  have j := (D.integrable y).sub (D'.integrable y)
  rw [lenMod, ← integral_const_mul, ← integral_sub (integrable_lenTo _ j) (j.const_mul _), y.emb.rk_eq t, rk_tr]
  refine integral_mono_ae ((integrable_lenTo _ j).sub (j.const_mul _)) i ?_
  filter_upwards [h, l] with v h l
  simp only [Pi.sub_apply]; linarith [lenTo_le (sheaf B ⊔ sheaf (y (c.tr s B))) v (sub_nonneg.2 l)]

omit [RegularDivisors L] in
theorem tendsto_inf_add (off : D.EqOff D' S) (pos : ∀ᶠ y in c.generic, ∀ᵐ v, v ∈ y.Ω S → 0 < E y v) :
    Tendsto (fun n : ℕ => dist (D ⊓ (D' + n • E)) D) atTop (𝓝 0) := by
  have e (n : ℕ) : ∀ᶠ y in c.generic, ∀ᵐ v, (D ⊓ (D' + n • E)) y v = min (D y v) (D' y v + n * E y v) := by
    filter_upwards [D.coe_inf (D' + n • E), D'.coe_add (n • E), coe_nsmul n E] with y a b c
    filter_upwards [a, b, c] with v a b c; simp [a, b, c]
  obtain ⟨y, off, pos, e⟩ := (off.and (pos.and (eventually_countable_forall.2 fun n => (e n).and (dist_eq (D ⊓ (D' + n • E)) D)))).exists
  refine (tendsto_integral_abs_sub (fun _ => integrable _ y) (D.integrable y) (D.integrable y) (fun n => ?_) ?_).congr fun n => (e n).2.symm
  · filter_upwards [(e n).1] with v h; have := (D ⊓ (D' + n • E)).nonneg y v; grind
  filter_upwards [off, pos, ae_all_iff.2 fun n => (e n).1] with v off pos e
  simp only [e, min_eq_left_iff]
  by_cases h : v ∈ y.Ω S
  · exact (eventually_le_nat_mul (pos h) _).mono fun _ => le_add_of_nonneg_of_le (D'.nonneg y v)
  · simp [off h, mul_nonneg]

omit [RegularDivisors L] in
theorem ae_tendsto_zero {M : ℕ → c.Div} (h : Summable fun n => (M n).mass) : ∀ᶠ y in c.generic, ∀ᵐ v, Tendsto (M · y v) atTop (𝓝 0) := by
  filter_upwards [eventually_countable_forall.2 fun n => (M n).mass_eq] with y e
  have m n := ((M n).measurable y).ennreal_ofReal
  have : ∫⁻ v, ∑' n, .ofReal (M n y v) ≠ ⊤ := by
    simpa only [lintegral_tsum fun n => (m n).aemeasurable, ← e,
      ofReal_integral_eq_lintegral_ofReal (integrable _ y) (.of_forall (nonneg _ y))] using h.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (by fun_prop) this] with v l
  simpa using (ENNReal.summable_toReal l.ne).tendsto_atTop_zero

variable (𝒟 B S) in
/-- Predicate for thin layers used in `Curve.Div.Reach.refl`, `Curve.Div.Reach.step`. -/
def Reach (D' D : c.Div) (ε : ℝ) : Prop := ∃ (n : ℕ) (E : ℕ → c.Div) (s : ℕ → Z) (b : ℕ → ℝ), Monotone E ∧ E 0 = D' ∧ E n = D ∧ (∀ a, E a ∈ 𝒟) ∧
  (∀ a < n, s a ∈ S ∧ ∀ k, (E a).layer (E (a + 1)) B (c.tr (s a) B) k ≤ b a) ∧ ∑ a ∈ Finset.range n, b a ≤ ε

omit [RegularDivisors L] in
theorem Reach.refl (m : D ∈ 𝒟) (p : 0 ≤ ε) : Reach S B 𝒟 D D ε := ⟨0, fun _ => D, 1, 0, monotone_const, by simp [m, p]⟩

omit [RegularDivisors L] in
theorem Reach.step {u} (h : Reach S B 𝒟 D' D η) (l : D ≤ E) (m : E ∈ 𝒟) (s : u ∈ S) (b : ∀ k, D.layer E B (c.tr u B) k ≤ ε - η) :
    Reach S B 𝒟 D' E ε := by
  obtain ⟨n, F, t, e, mono, rfl, rfl, mem, h, sum⟩ := h
  refine ⟨n + 1, fun a => if a ≤ n then F a else E, fun a => if a < n then t a else u, fun a => if a < n then e a else ε - η,
    fun a b k => ?_, by simp, by simp, by grind, fun a k => ?_, ?_⟩
  · dsimp only; split_ifs with x; exacts [mono k, (mono x).trans l, by omega, le_rfl]
  · obtain k | rfl := Nat.lt_succ_iff_lt_or_eq.1 k
    · simpa [k, k.le] using h a k
    · simp [s, b]
  · rw [Finset.sum_range_succ, Finset.sum_ite_of_true (by simp), ite_eq_right n.lt_irrefl]; linarith

theorem reach_of_thin {α : Type} [Fintype α] [Nonempty α] {τ : α → Z} {M : ℕ → α → c.Div} (a : c.Alg B) (b : Bdl B) (o : On c.σ.sitesᶜ B)
    (le : D' ≤ D) (off : D.EqOff D' S) (mem : ∀ i, τ i ∈ S) (small : ∀ i, Summable fun n => (M n i).mass)
    (near : ∀ᶠ y : c.Point in c.generic, ∀ᵐ v, ∀ n i, 0 < M n i y v → dist (val v B) (val v (y (c.tr (τ i) B))) ≤ η)
    (cover : ∀ᶠ y in c.generic, ∀ᵐ v, ∀ n, v ∈ y.Ω S → ∃ i, 0 < M n i y v)
    (last : D ∈ 𝒟) (all : ∀ n (l : Multiset α), D ⊓ (D' + (l.map (M n)).sum) ∈ 𝒟) (p : 0 ≤ η) (lt : D.mass * η < ε) : Reach S B 𝒟 D' D ε := by
  let E n (l : Multiset α) := D ⊓ (D' + (l.map (M n)).sum)
  have next n i l : E n (i ::ₘ l) = D ⊓ (D' + (l.map (M n)).sum + M n i) := by simp [E, add_comm (M n i), add_assoc]
  have mono n i l : E n l ≤ E n (i ::ₘ l) := next n i l ▸ inf_le_inf_left D (by simp)
  have thin n i l : ∀ᶠ y in c.generic, ∀ᵐ v, E n (i ::ₘ l) y v - E n l y v ∈ Icc 0 (M n i y v) ∧ E n l y v ≤ D y v := by
    simp only [next]; dsimp only [E]; generalize D' + (l.map (M n)).sum = R
    filter_upwards [D.coe_inf R, D.coe_inf (R + M n i), R.coe_add (M n i)] with y a b c
    filter_upwards [a, b, c] with v a b c
    have := (M n i).nonneg y v; simp only [a, b, c, Pi.inf_apply, Pi.add_apply]; clear * - this; grind
  obtain ⟨y, ⟨mass, dom⟩, near, zero, h⟩ := ((D.mass_eq.and (c.eventually_dom a)).and (near.and ((eventually_all.2 fun i => ae_tendsto_zero (small i)).and
    (eventually_countable_forall.2 fun n => eventually_all.2 fun i => eventually_countable_forall.2 fun l =>
      (thin n i l).and (layer_le_integral a o (mono n i l)))))).exists
  let F i := sheaf B ⊔ sheaf (y (c.tr (τ i) B))
  let w n v := η + ∑ i, (tail (F i) v 0 - tail (F i) v (M n i y v))
  have drop n v i : 0 ≤ tail (F i) v 0 - tail (F i) v (M n i y v) := sub_nonneg.2 (antitone_tail _ _ (nonneg _ _ _))
  have w0 n v : 0 ≤ w n v := add_nonneg p (Finset.sum_nonneg fun i _ => drop n v i)
  have w1 n v : ‖w n v‖ ≤ η + ∑ _ : α, (Nat.card ι : ℝ) := (Real.norm_of_nonneg (w0 n v)).trans_le
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => (sub_le_self _ (tail_nonneg _ _ _)).trans (tail_le_card _ _ _)))
  have int n (E : c.Div) : Integrable fun v => E y v * w n v := (E.integrable y).mul_bdd
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall (w1 n))
  obtain ⟨n, lt⟩ : ∃ n, ∫ v, D y v * w n v < ε := by
    rw [← mass, ← integral_mul_const] at lt
    refine ((tendsto_integral_of_dominated_convergence _ (fun n => (int n D).1) ((D.integrable y).norm.mul_const _)
      (fun n => .of_forall fun v => norm_mul_le_of_le le_rfl (w1 n v)) ?_).eventually_lt_const lt).exists
    filter_upwards [ae_all_iff.2 zero] with v t
    simpa only [sub_self, Finset.sum_const_zero, add_zero] using! ((tendsto_finsetSum .univ fun i _ => ((continuousWithinAt_tail (F i) v 0).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨t i, by simp⟩)).const_sub (tail (F i) v 0)).const_add η).const_mul (D y v)
  have reach l : Reach S B 𝒟 D' (E n l) (∫ v, E n l y v * w n v) := by
    induction l using Multiset.induction with
    | empty =>
      have e : E n 0 = D' := by simpa [E]
      rw [e]; exact .refl (e ▸ all n 0) (integral_nonneg fun v => mul_nonneg (nonneg _ _ _) (w0 n v))
    | cons i l ih =>
      refine ih.step (mono n i l) (all n _) (mem i) ?_
      rw [← integral_sub (int n _) (int n _)]
      refine (h n i l).2 _ _ ((int n _).sub (int n _)) ?_
      filter_upwards [(h n i l).1, near, ae_tail_zero (F i)] with v ⟨d, _⟩ near t
      simp only [← sub_mul]
      obtain z | z := d.1.eq_or_lt
      · simp [← z]
      rw [share_sup v b (y.isBundle_point_apply _), show rk (y (c.tr (τ i) B)) = rk B by simp [dom]] at t
      refine mul_le_mul_of_nonneg_left ?_ d.1
      linarith [near n i (z.trans_le d.2), antitone_tail (F i) v d.2, Finset.single_le_sum (fun i _ => drop n v i) (Finset.mem_univ i)]
  have t := tendsto_inf_add (E := ∑ i, M n i) off <| by
    filter_upwards [cover, coe_sum .univ (M n)] with y a b
    filter_upwards [a, b] with v a b m using b ▸ Finset.sum_pos' (by simp) (by simpa using a n m)
  obtain ⟨j, close⟩ := ((t.const_mul (Nat.card ι : ℝ)).eventually_le_const ((mul_zero _).trans_lt (sub_pos.2 lt))).exists
  obtain ⟨i⟩ := ‹Nonempty α›
  refine (reach (j • Finset.univ.val)).step inf_le_left last (mem i) fun k => (layer_le_dist k).trans (le_trans ?_ (close.trans ?_))
  · simp [E, Multiset.map_nsmul, Multiset.sum_nsmul]
  · exact sub_le_sub_left (integral_mono_ae (int n _) (int n _) ((h n i _).1.mono fun v h => mul_le_mul_of_nonneg_right h.2 (w0 n v))) _

theorem exists_reach (le : D' ≤ D) (k : IsCompact S) (off : D.EqOff D' S) : ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧
    ∀ {ι : Type} [Finite ι] {B : L.Sub ι} {ε}, c.Alg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε → Reach S B 𝒟 D' D ε := by
  obtain rfl | n := S.eq_empty_or_nonempty
  · obtain rfl : D = D' := ext (Eventually.mono off fun _ h => h.mono (by simp))
    exact ⟨{D}, by simp, fun _ _ _ p => .refl rfl p.le⟩
  have := n.to_subtype
  obtain ⟨τ, dense⟩ := exists_dense_seq S
  have half := half_lt_self c.gap_pos
  let N (n i : ℕ) := c.N (c.gap / 2) (Z.real (-n)) (Z.real (-n) * τ i)
  let M (ρ : ℚ) n i := (N n i).part (Metric.ball (τ i) ρ)
  refine ⟨insert D (range fun p : ℚ × ℕ × Multiset ℕ => D ⊓ (D' + (p.2.2.map (M p.1 p.2.1)).sum)), (countable_range _).insert D, ?_⟩
  intro ι _ B ε a b o p
  obtain ⟨η, q, lt⟩ := exists_pos_mul_lt p D.mass
  obtain ⟨ρ₁, p₁, code⟩ := Metric.uniformContinuous_iff.1 c.uniformContinuous _ (half_pos c.gap_pos)
  obtain ⟨ρ₂, p₂, vary⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr B) η q
  obtain ⟨ρ, pos, l⟩ := exists_rat_btwn (lt_min p₁ p₂)
  rw [lt_min_iff] at l
  obtain ⟨t, cover⟩ := k.elim_finite_subcover (fun i => Metric.ball (τ i : Z) ρ) (fun _ => Metric.isOpen_ball)
    fun s m => mem_iUnion.2 (dense.exists_dist_lt ⟨s, m⟩ pos)
  replace cover s (m : s ∈ S) : ∃ i : t, dist s (τ i) < ρ := by simpa using cover m
  have := (cover _ n.some_mem).nonempty
  have support : ∀ᶠ y in c.generic, ∀ᵐ v, ∀ n i, 0 < M ρ n i y v ↔ v ∈ y.Ω (Metric.ball (τ i) ρ) := by
    simp only [eventually_countable_forall]; intro n i
    filter_upwards [(N n i).part_eq (measurableSet_ball (x := (τ i : Z)) (ε := ρ)), c.N_pos half (Z.real (-n)) (Z.real (-n) * τ i)] with y a b
    filter_upwards [a, b] with v a b
    refine ⟨fun p => mem_of_indicator_ne_zero (a ▸ p.ne'), fun m => ?_⟩
    rw [a, indicator_of_mem m, b]
    obtain ⟨s, m, pure⟩ := m
    rw [pure.dist_code]; exact code (by rw [dist_mul_left]; exact l.1.trans' m)
  refine reach_of_thin (τ := fun i : t => τ i) (M := fun n i => M ρ n i) a b o le off (fun i => (τ i).2) (fun i => ?_) ?_ ?_ (.inl rfl)
    (fun n l => .inr ⟨(ρ, n, l.map (↑)), by simp only [Multiset.map_map]; rfl⟩) q.le lt
  · obtain ⟨C, h⟩ := c.ht_le
    refine ((Real.summable_exp_neg_nat.mul_left C).div_const ((c.gap - c.gap / 2) / 2)).of_nonneg_of_le (by simp) fun n => ?_
    exact (mass_mono (part_le _ measurableSet_ball)).trans ((c.mass_N_le half _ _).trans
      (div_le_div_of_nonneg_right (by simpa using h (Z.real (-n))) (by linarith)))
  · filter_upwards [support, c.eventually_dom a] with y h d
    filter_upwards [h] with v h n i p
    obtain ⟨s, m, pure⟩ := (h n i).1 p
    rw [pure.dist_eq d (y.dom_tr _ d)]; exact (vary (l.2.trans' m)).le
  · exact support.mono fun y h => h.mono fun v h n ⟨s, m, pure⟩ => (cover s m).imp fun i l => (h n i).2 ⟨s, l, pure⟩

variable (c) in
theorem exists_thin_layer : ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧ ∀ {ι : Type} [Finite ι] {B : L.Sub ι} {ε}, c.Alg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε →
    ∃ D' ∈ 𝒟, ∃ D ∈ 𝒟, D' ≤ D ∧ D'.mass < D.mass ∧ ∀ k, D'.layer D B B k ≤ ε * (D.mass - D'.mass) := by
  obtain ⟨U, basis⟩ := (𝓝 (1 : Z)).exists_antitone_basis
  choose D S pos k sub pure using fun m => exists_pureOn (c := c) (basis.mem m)
  choose 𝒟 count reach using fun m => exists_reach (D m).zero_le (k m) (pure m)
  refine ⟨⋃ m, 𝒟 m, countable_iUnion count, fun {ι} _ B ε a b o p => ?_⟩
  obtain ⟨m, near⟩ := basis.mem_iff.1 ((c.continuous_tr B).tendsto' 1 B (by simp) (Metric.closedBall_mem_nhds _ (half_pos p)))
  have q := mul_pos (half_pos p) (pos m)
  obtain ⟨n, E, s, e, mono, first, last, mem, h, sum⟩ := reach m a b o (half_pos q)
  obtain ⟨i, l, best⟩ := Finset.exists_lt_of_sum_lt (g := fun i => ε / 2 * ((E (i + 1)).mass - (E i).mass)) <| sum.trans_lt <| by
    rw [← Finset.mul_sum, Finset.sum_range_sub fun i => (E i).mass]; simpa [first, last] using half_lt_self q
  replace h := h i (Finset.mem_range.1 l)
  refine ⟨E i, mem_iUnion.2 ⟨m, mem _⟩, E (i + 1), mem_iUnion.2 ⟨m, mem _⟩, mono i.le_succ, by nlinarith [(layer_nonneg 0).trans (h.2 0)], fun k => ?_⟩
  have := layer_le_add (B := B) (mono (i.le_add_right 1)) (c.on_tr (s i) o) o k
  grw [excess_le_dist₂, Metric.mem_closedBall.1 (near (sub m h.1)), h.2 k, dist_of_le (mono (i.le_add_right 1))] at this
  linarith

end GaussianFoundations.Curve.Div
