-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Heights.OrderStatistics
import GaussianModel.Foundations.Graphs.Heights.Words
import GaussianModel.Foundations.Places.Length

noncomputable section
namespace GaussianFoundations.Heights
open Set Filter Topology MeasureTheory Sheaf Places
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {I : L.Sheaf Unit} {t t₁ δ : ℝ}

/-- `∫ a in Ioi 0, max (tail I v a - t) 0`, as used in `Heights.ae_area`, `Heights.integrable_area`. -/
def area (I : L.Sheaf Unit) (t : ℝ) (v : L.Place) : ℝ := ∫ a in Ioi 0, max (tail I v a - t) 0

theorem ae_area (h : sheafCorank I ≤ t) : ∀ᵐ v : L.Place, IntegrableOn (fun a => max (tail I v a - t) 0) (Ioi 0) ∧ ‖area I t v‖ ≤ locLen I v := by
  filter_upwards [ae_integrableOn_tail I] with v i
  have b a : ‖max (tail I v a - t) 0‖ ≤ tail I v a - sheafCorank I := by
    rw [Real.norm_of_nonneg (le_max_right ..)]; exact max_le (by linarith) (sub_nonneg.2 (corank_le_tail ..))
  exact ⟨i.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall b), norm_integral_le_of_norm_le i (.of_forall b)⟩

theorem integrable_area (h : sheafCorank I ≤ t) : Integrable (area I t) :=
  (integrable_locLen I).mono' (((measurable_tail I).sub_const t).max measurable_const).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    ((ae_area h).mono fun _ h => h.2)

theorem real_upTo (I : L.Sheaf Unit) (v a) : (law I v).real (upTo a) = 1 - tail I v a := by
  rw [Places.tail, ← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]

theorem ae_real_Iio (I : L.Sheaf Unit) : ∀ᵐ v : L.Place, (law I v).real (Iio ∞) = 1 - sheafCorank I := by
  filter_upwards [ae_tendsto_tail I] with v h
  have e : ⋃ a, upTo a = Iio ∞ := ext fun x => mem_iUnion.trans
    ⟨fun ⟨a, h⟩ => lt_of_le_of_lt h ENNReal.ofReal_lt_top, fun h => ⟨x.toReal, (ENNReal.ofReal_toReal (ne_of_lt h)).ge⟩⟩
  refine tendsto_nhds_unique ?_ (h.const_sub 1)
  simp only [← real_upTo, ← e]
  exact (ENNReal.tendsto_toReal (by simp)).comp (tendsto_measure_iUnion_atTop fun a b l => Iic_subset_Iic.2 (ENNReal.ofReal_le_ofReal l))

theorem integral_le_of_lintegral {μ ν : Measure ℝ} {f g : ℝ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (i : Integrable g ν)
    (h : ∫⁻ a, .ofReal (f a) ∂μ ≤ ∫⁻ a, .ofReal (g a) ∂ν) : ∫ a, f a ∂μ ≤ ∫ a, g a ∂ν := by
  by_cases j : Integrable f μ
  · rwa [← ofReal_integral_eq_lintegral_ofReal i (.of_forall hg), ← ofReal_integral_eq_lintegral_ofReal j (.of_forall hf),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg)] at h
  · rw [integral_undef j]; exact integral_nonneg hg

theorem words_estimate {g : ℕ → Equiv.Perm Site} {m k : ℕ} (s : Separate (fun i => move (g i) I) m) (l : k ≤ m) (h : sheafCorank I ≤ t) (hδ : 0 ≤ δ)
    (H : ∀ p, 0 ≤ p → p ≤ 1 - sheafCorank I → deficit p m k - deficit (1 - sheafCorank I) m k ≤ m * max (1 - p - t) 0 + δ * (1 - sheafCorank I - p) ∧
      binMean p m (fun j => max (m * max (1 - p - t) 0 - (k - j : ℕ)) 0) ≤ δ * (1 - sheafCorank I - p)) :
    ∫ v, locLen (words (fun i => move (g i) I) m k) v ≤ (∫ v, m * area I t v) + δ * ∫ v, locLen I v ∧
      lenMod (fun v => m * area I t v) (words (fun i => move (g i) I) m k) ≤ δ * ∫ v, locLen I v := by
  have E v : law (words (fun i => move (g i) I) m k) v = wordLaw (law I v) m k := by simp only [law_words s, law_move, wordLaw]
  generalize words (fun i => move (g i) I) m k = W at E ⊢
  have H v a := H (1 - tail I v a) (by simp) (by linarith [corank_le_tail I v a])
  simp only [sub_sub_cancel, sub_sub_sub_cancel_left] at H
  have N v a : 0 ≤ δ * (tail I v a - sheafCorank I) := mul_nonneg hδ (sub_nonneg.2 (corank_le_tail ..))
  have i := (integrable_area h).const_mul m
  have j := (integrable_locLen I).const_mul δ
  rw [← integral_const_mul, ← integral_add i j]
  refine ⟨integral_mono_ae (integrable_locLen W) (i.add j) ?_, integral_mono_ae (integrable_lenTo W i) j ?_⟩ <;>
    filter_upwards [ae_area h, ae_integrableOn_tail I, ae_real_Iio I, ae_real_Iio W] with v ⟨i, _⟩ j e e' <;>
    simp only [locLen, lenTo, area, ← integral_const_mul]
  · rw [← integral_add (i.const_mul _) (j.const_mul _)]
    refine integral_le_of_lintegral (fun a => sub_nonneg.2 (corank_le_tail ..)) (fun a => add_nonneg (by positivity) (N v a))
      ((i.const_mul _).add (j.const_mul _)) ((lintegral_mono fun a => ?_).trans ((lintegral_wordLaw_Ioo (law I v) l).trans
        (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (by rw [real_upTo, e]; exact (H v a).1))))
    rw [← E, ← ofReal_measureReal, ← Iio_sdiff_Iic, measureReal_sdiff (Iic_subset_Iio.2 ENNReal.ofReal_lt_top) measurableSet_Iic, real_upTo, e',
      sub_sub_sub_cancel_left]
  · refine integral_le_of_lintegral (fun a => by simp) (N v) (j.const_mul _) ((lintegral_mono fun a => ?_).trans
      ((lintegral_wordLaw_upTo (law I v) l (g := fun a => m * max (tail I v a - t) 0) (by fun_prop)
        (ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (.of_forall fun a => by simp only [Pi.zero_apply]; positivity)).le).trans
          (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (by rw [real_upTo]; exact (H v a).2))))
    rw [← E, ← ofReal_measureReal, real_upTo]; simp

theorem words_tend {β : Type*} {l : Filter β} {m k : β → ℕ} (hm : Tendsto m l atTop) (hk : Tendsto (fun n => (k n : ℝ) / m n) l (𝓝 (1 - t)))
    {I : β → L.Sheaf Unit} {g : β → ℕ → Equiv.Perm Site} {J : L.Place → ℝ} {C : ℝ} (h0 : 0 ≤ t₁) (ht : t₁ < t)
    (H : ∀ᶠ n in l, Separate (fun i => move (g n i) (I n)) (m n) ∧ sheafCorank (I n) ≤ t₁ ∧ m n * height (I n) ≤ C ∧
      (fun v => m n * area (I n) t v) =ᵐ[volume] J) :
    let W n := words (fun i => move (g n i) (I n)) (m n) (k n)
    Tendsto (fun n => sheafCorank (W n)) l (𝓝 0) ∧ Tendsto (fun n => lenMod J (W n)) l (𝓝 0) ∧ Tendsto (fun n => height (W n)) l (𝓝 (∫ v, J v)) := by
  intro W
  have K δ (hδ : 0 < δ) : ∀ᶠ n in l, sheafCorank (W n) ≤ δ ∧ lenMod J (W n) ≤ δ * C ∧ |height (W n) - ∫ v, J v| ≤ δ * (C + |∫ v, J v|) := by
    filter_upwards [H, eventually_deficit hm hk ht hδ, eventually_binTail hm hk ht hδ, hm.eventually_gt_atTop 0,
      hk.eventually_le_const (show 1 - t < 1 by linarith)] with n ⟨s, c, hC, e⟩ D T p le
    have le : k n ≤ m n := by exact_mod_cast (div_le_one (by positivity)).1 le
    obtain ⟨a, b⟩ := words_estimate s le (c.trans ht.le) (by positivity) fun p h h' => D p _ h h' (by simp) (by linarith)
    rw [integral_congr_ae e, integral_locLen, integral_locLen] at a
    rw [lenMod_congr e, integral_locLen] at b
    have r0 := rk_nonneg (sat (I n))
    have r1 := rk_le_one (sat (I n))
    have T := T _ r0 r1 (by linarith [sheafCorank_unit (I n)])
    have z : 0 ≤ m n * δ * hid (I n) := mul_nonneg (by positivity) (hiddenDegree_nonneg _)
    have hC := mul_le_mul_of_nonneg_left hC hδ.le
    have c' : sheafCorank (W n) ≤ δ := by
      have A := separate_iff.1 s
      have P : Set.Pairwise (Finset.range (m n)) fun i j => Indep (sat (move (g n i) (I n))) (sat (move (g n j) (I n))) :=
        fun i hi j hj n => n.lt_or_gt.elim (fun l => (A j (by simpa using hj) i l).indep) fun l => (A i (by simpa using hi) j l).indep.symm
      rw [sheafCorank_unit, sat_words s, sat_sorted, sorted_eq_atLeast P, rk_atLeast P (p := rk (sat (I n))) (by simp), Finset.card_range]
      linarith [binTail_antitone r0 r1 (m n) (Nat.le_add_right (k n) 1)]
    have h : hid (W n) ≤ m n * δ * hid (I n) := by
      refine (hiddenLength_words s _).trans_le ((hiddenLength_sorted_le s (r := rk (sat (I n))) (d := hid (I n)) (by simp) (by simp [hid, locLen, sheafCorank]) _).trans ?_)
      have := binTail_succ_le r0 r1 (m n - 1) (k n)
      rw [Nat.sub_add_cancel p] at this
      gcongr; exacts [hiddenDegree_nonneg _, by linarith]
    have lo := add_le_height (((integrable_area (c.trans ht.le)).const_mul _).congr e) (W n)
    have := (mul_le_mul_of_nonneg_left (le_abs_self (∫ v, J v)) (sheafCorank_nonneg (W n))).trans (mul_le_mul_of_nonneg_right c' (abs_nonneg _))
    rw [sheafCorank_unit] at this
    exact ⟨c', by linarith, abs_le.2 ⟨by linarith [hiddenDegree_nonneg (W n)], by linarith [mul_nonneg hδ.le (abs_nonneg (∫ v, J v))]⟩⟩
  have T {f : β → ℝ} {a} (c) (h : ∀ δ > 0, ∀ᶠ n in l, |f n - a| ≤ δ * c) : Tendsto f l (𝓝 a) := Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨δ, p, e⟩ := exists_pos_mul_lt hε c
    exact (h δ p).mono fun n h => h.trans_lt (by linarith)
  exact ⟨T 1 fun δ p => (K δ p).mono fun n h => by simpa [abs_of_nonneg] using h.1,
    T C fun δ p => (K δ p).mono fun n h => by simpa [abs_of_nonneg] using h.2.1, T _ fun δ p => (K δ p).mono fun n h => h.2.2⟩

end GaussianFoundations.Heights
