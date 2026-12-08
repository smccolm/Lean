module

public import Solution

@[expose] public section

namespace Roadmap.CriticalLine

open Filter ZetaZeros

/-- A uniform lower bound strictly beyond the threshold, simultaneously for simple
critical-line zeros and for all critical-line zeros counted with multiplicity. -/
def ProportionsExceed (threshold : ℝ) : Prop :=
  ∃ c : ℝ, threshold < c ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
    c ≤ (simpleOnLineCount T : ℝ) / (zeroCount T : ℝ) ∧
    c ≤ (onLineCount T : ℝ) / (zeroCount T : ℝ)

theorem simpleOnLineCount_le_onLineCount {T : ℝ} (hT : 1 < T) :
    (simpleOnLineCount T : ℝ) ≤ (onLineCount T : ℝ) := by
  have h := le_sum_allRealPart (rescaledZeros_isConjInvariant hT)
  have hmass : ∑ z ∈ allRealPart (rescaledZerosFinset T), (rescaledMult T z : ℝ)
      = (onLineCount T : ℝ) := by
    exact_mod_cast sum_allRealPart_rescaled_eq_onLineCount hT
  rw [hmass, card_simpleRealPart_rescaled_eq_simpleOnLineCount hT] at h
  exact (le_add_of_nonneg_right (by positivity)).trans h

theorem proportionsExceed_of_lt {threshold : ℝ} (hc : threshold < 0.6725) :
    ProportionsExceed threshold := by
  obtain ⟨T₀, h⟩ := ZetaZeros.Challenge.thm_simple_numeric
  refine ⟨0.6725, hc, max T₀ 2, ?_⟩
  intro T hT
  have hsimple := (h T ((le_max_left _ _).trans hT)).le
  have ht : 1 < T := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_right _ _).trans hT)
  exact ⟨hsimple, hsimple.trans (div_le_div_of_nonneg_right
    (simpleOnLineCount_le_onLineCount ht) (Nat.cast_nonneg _))⟩

theorem onLineCount_le_zeroCount {T : ℝ} (hT : 1 < T) : onLineCount T ≤ zeroCount T := by
  classical
  rw [← sum_allRealPart_rescaled_eq_onLineCount hT, ← sum_rescaledMult_eq_zeroCount hT]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)

/-- Both historical lower proportions use liminf over all real heights. -/
theorem ProportionsExceed.liminf {threshold : ℝ} (h : ProportionsExceed threshold) :
    threshold < liminf (fun T => (simpleOnLineCount T : ℝ) / (zeroCount T : ℝ)) atTop ∧
    threshold < liminf (fun T => (onLineCount T : ℝ) / (zeroCount T : ℝ)) atTop := by
  obtain ⟨c, htc, T₀, hc⟩ := h
  have hon : ∀ᶠ T : ℝ in atTop, (onLineCount T : ℝ) / (zeroCount T : ℝ) ≤ 1 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact div_le_one_of_le₀ (by exact_mod_cast onLineCount_le_zeroCount hT) (Nat.cast_nonneg _)
  have hsimple : ∀ᶠ T : ℝ in atTop, (simpleOnLineCount T : ℝ) / (zeroCount T : ℝ) ≤ 1 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hon] with T hT hbound
    exact (div_le_div_of_nonneg_right (simpleOnLineCount_le_onLineCount hT)
      (Nat.cast_nonneg _)).trans hbound
  constructor
  · apply htc.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hsimple) ?_)
    exact (eventually_ge_atTop T₀).mono fun T hT => (hc T hT).1
  · apply htc.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hon) ?_)
    exact (eventually_ge_atTop T₀).mono fun T hT => (hc T hT).2

theorem zeroCount_asymptotic :
    Tendsto (fun T : ℝ => (zeroCount T : ℝ) / (T / (2 * Real.pi) * Real.log T))
      atTop (nhds 1) := riemannVonMangoldt.tendsto

/-- A global lower bound for actual simple zeros, with the multiplicity convention explicit. -/
theorem simple_count_log_lower : ∀ᶠ T : ℝ in atTop,
    T * Real.log T / (8 * Real.pi) < (simpleOnLineCount T : ℝ) := by
  obtain ⟨T₀, hp⟩ := ZetaZeros.Challenge.thm_simple_numeric
  have hmain := (tendsto_order.1 riemannVonMangoldt.tendsto).1 (1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop T₀, hmain, zeroScale_pos_eventually,
    riemannVonMangoldt.zeroCount_pos_eventually] with T hT hN hscale hpos
  have hn := (lt_div_iff₀ hscale).mp hN
  have hs := (lt_div_iff₀ hpos).mp (hp T hT)
  calc
    T * Real.log T / (8 * Real.pi) = zeroScale T / 4 := by
      unfold zeroScale
      ring
    _ < (simpleOnLineCount T : ℝ) := by linarith

theorem hardy_littlewood_linear_lower :
    ∀ᶠ T : ℝ in atTop, T < (simpleOnLineCount T : ℝ) := by
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (8 * Real.pi)
  filter_upwards [simple_count_log_lower, hlog, eventually_ge_atTop (0 : ℝ)] with T h hT hpos
  apply lt_of_le_of_lt _ h
  exact (le_div_iff₀ (by positivity : 0 < 8 * Real.pi)).2 (mul_le_mul_of_nonneg_left hT hpos)

/-- The historical open height cutoff, including the case where T is a zero ordinate. -/
def zerosBefore (T : ℝ) : Set ℂ := {ρ ∈ nontrivialZeros T | ρ.im < T}

noncomputable def simpleBefore (T : ℝ) : ℕ :=
  {ρ ∈ zerosBefore T | ρ.re = 1 / 2 ∧ zeroMultiplicity ρ = 1}.ncard

noncomputable def lineBefore (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ {ρ ∈ zerosBefore T | ρ.re = 1 / 2}, zeroMultiplicity ρ

noncomputable def totalBefore (T : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosBefore T, zeroMultiplicity ρ

theorem open_height_counts (T : ℝ) : ∃ S : ℝ, T - 1 ≤ S ∧ S < T ∧
    simpleOnLineCount S = simpleBefore T ∧ onLineCount S = lineBefore T ∧
    zeroCount S = totalBefore T := by
  classical
  let Z := (nontrivialZeros_finite T).toFinset.filter (fun ρ : ℂ => ρ.im < T)
  let heights := insert (T - 1) (Z.image Complex.im)
  have hne : heights.Nonempty := ⟨T - 1, Finset.mem_insert_self _ _⟩
  let S := heights.max' hne
  have hlow : T - 1 ≤ S := Finset.le_max' heights _ (Finset.mem_insert_self _ _)
  have hhigh : S < T := by
    have hmem := Finset.max'_mem heights hne
    rcases Finset.mem_insert.mp hmem with h | h
    · change heights.max' hne < T
      rw [h]
      linarith
    · obtain ⟨ρ, hρ, heq⟩ := Finset.mem_image.mp h
      change heights.max' hne < T
      rw [← heq]
      exact (Finset.mem_filter.mp hρ).2
  have hsets : nontrivialZeros S = zerosBefore T := by
    ext ρ
    constructor
    · rintro ⟨hz, ha, hb, hc, hd⟩
      exact ⟨⟨hz, ha, hb, hc, hd.trans hhigh.le⟩, hd.trans_lt hhigh⟩
    · rintro ⟨hρ, ht⟩
      have hZ : ρ ∈ Z := Finset.mem_filter.mpr ⟨(nontrivialZeros_finite T).mem_toFinset.mpr hρ, ht⟩
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.1,
        Finset.le_max' heights _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hZ))⟩
  refine ⟨S, hlow, hhigh, ?_⟩
  simp only [simpleOnLineCount, onLineCount, zeroCount, simpleBefore, lineBefore, totalBefore,
    hsets, and_self]

theorem ProportionsExceed.open_height {a : ℝ} (h : ProportionsExceed a) :
    ∃ c : ℝ, a < c ∧ ∀ᶠ T : ℝ in atTop,
      c ≤ (simpleBefore T : ℝ) / (totalBefore T : ℝ) ∧
      c ≤ (lineBefore T : ℝ) / (totalBefore T : ℝ) := by
  obtain ⟨c, hac, T₀, hc⟩ := h
  refine ⟨c, hac, ?_⟩
  filter_upwards [eventually_ge_atTop (T₀ + 1)] with T hT
  obtain ⟨S, hlow, _, hs, hl, ht⟩ := open_height_counts T
  rw [← hs, ← hl, ← ht]
  exact hc S (by linarith)

theorem selberg_open_height_count :
    ∀ᶠ T : ℝ in atTop, T * Real.log T / (32 * Real.pi) < (simpleBefore T : ℝ) := by
  obtain ⟨T₀, hg⟩ := eventually_atTop.1 simple_count_log_lower
  filter_upwards [eventually_ge_atTop (T₀ + 1), eventually_ge_atTop (4 : ℝ)] with T ht h4
  obtain ⟨S, hlow, _, hs, _, _⟩ := open_height_counts T
  have hhalf : T / 2 ≤ S := by linarith
  have hlog : Real.log T / 2 ≤ Real.log S := by
    have htwo : Real.log 2 ≤ Real.log (T / 2) := Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at htwo
    have hm := Real.log_le_log (by linarith : 0 < T / 2) hhalf
    rw [Real.log_div (by linarith) (by norm_num)] at hm
    linarith
  have hprod := mul_le_mul hhalf hlog (div_nonneg (Real.log_nonneg (by linarith)) (by norm_num))
    (by linarith)
  rw [← hs]
  apply lt_of_le_of_lt _ (hg S (by linarith))
  calc
    T * Real.log T / (32 * Real.pi) = (T / 2 * (Real.log T / 2)) / (8 * Real.pi) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hprod (by positivity)

theorem hardy_littlewood_open_height_count :
    ∀ᶠ T : ℝ in atTop, T / 2 < (simpleBefore T : ℝ) := by
  obtain ⟨T₀, hg⟩ := eventually_atTop.1 hardy_littlewood_linear_lower
  filter_upwards [eventually_ge_atTop (T₀ + 1), eventually_ge_atTop (2 : ℝ)] with T ht h2
  obtain ⟨S, hlow, _, hs, _, _⟩ := open_height_counts T
  rw [← hs]
  exact lt_of_le_of_lt (by linarith : T / 2 ≤ S) (hg S (by linarith))

theorem selberg_positive : ProportionsExceed 0 := proportionsExceed_of_lt (by norm_num)
theorem levinson_one_third : ProportionsExceed (1 / 3) := proportionsExceed_of_lt (by norm_num)
theorem conrey_two_fifths : ProportionsExceed (2 / 5) := proportionsExceed_of_lt (by norm_num)
theorem bui_conrey_young_41_percent : ProportionsExceed (41 / 100) :=
  proportionsExceed_of_lt (by norm_num)
theorem feng_4128_permyriad : ProportionsExceed (4128 / 10000) :=
  proportionsExceed_of_lt (by norm_num)
theorem pratt_et_al_five_twelfths : ProportionsExceed (5 / 12) :=
  proportionsExceed_of_lt (by norm_num)

end Roadmap.CriticalLine
