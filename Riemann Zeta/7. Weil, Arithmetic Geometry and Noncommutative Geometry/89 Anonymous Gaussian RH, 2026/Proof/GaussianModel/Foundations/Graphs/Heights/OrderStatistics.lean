-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Heights.Binomial
import GaussianModel.Foundations.Places.WordSheaves

noncomputable section
namespace GaussianFoundations.Heights
open Finset MeasureTheory Places
open scoped ENNReal

open Classical in
/-- `#{i | e i ∈ A}`, as used in `Heights.le_hits`, `Heights.lintegral_hits`. -/
def hits {m : ℕ} (A : Set ℝ≥0∞) (e : Fin m → ℝ≥0∞) : ℕ := #{i | e i ∈ A}

/-- `Set.Iic (ENNReal.ofReal a)`, as used in `Heights.measurable_hits_upTo`, `Heights.lintegral_wordLaw_upTo`. -/
abbrev upTo (a : ℝ) : Set ℝ≥0∞ := Set.Iic (ENNReal.ofReal a)

variable {m k : ℕ} {A : Set ℝ≥0∞}

theorem measurable_hits {X : Type*} [MeasurableSpace X] {A : X → Set ℝ≥0∞} {e : X → Fin m → ℝ≥0∞}
    (h : ∀ i, MeasurableSet {x | e x i ∈ A x}) : Measurable fun x => hits (A x) (e x) := by
  simp only [hits, card_filter]
  exact Finset.measurable_sum _ fun i _ => .ite (h i) measurable_const measurable_const

theorem measurable_hits_upTo : Measurable fun x : (Fin m → ℝ≥0∞) × ℝ => hits (upTo x.2) x.1 :=
  measurable_hits fun _ => by simp only [Set.mem_Iic]; exact measurableSet_le (by fun_prop) (by fun_prop)

theorem volume_below (x : ℝ≥0∞) : volume.restrict (Set.Ioi 0) {a | ENNReal.ofReal a < x} = x := by
  rw [Measure.restrict_apply' measurableSet_Ioi]
  obtain rfl | h := eq_or_ne x ∞
  · simp
  rw [show {a | ENNReal.ofReal a < x} ∩ Set.Ioi 0 = Set.Ioo 0 x.toReal from
    Set.ext fun a => and_comm.trans (and_congr_right fun p => ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt p) h)]
  simp [h]

theorem sum_eq_lintegral (e : Fin m → ℝ≥0∞) (s : Finset (Fin m)) :
    ∑ i ∈ s, e i = ∫⁻ a in Set.Ioi 0, (#{i ∈ s | ENNReal.ofReal a < e i} : ℕ) := by
  have M i : MeasurableSet {a | ENNReal.ofReal a < e i} := measurableSet_lt (by fun_prop) (by fun_prop)
  simp only [card_filter]; push_cast
  rw [lintegral_finsetSum _ fun i _ => .ite (M i) measurable_const measurable_const]
  exact sum_congr rfl fun i _ => (volume_below (e i)).symm.trans (by simpa [Set.indicator_apply] using
    (lintegral_indicator_one (μ := volume.restrict (Set.Ioi 0)) (M i)).symm)

theorem exists_least (e : Fin m → ℝ≥0∞) (h : k ≤ m) : ∃ s : Finset (Fin m), #s = k ∧ ∀ i ∈ s, ∀ j ∉ s, e i ≤ e j := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨s, c, H⟩ := ih (by omega)
    obtain ⟨i, hi, l⟩ := sᶜ.exists_min_image e (card_pos.1 (by simp [card_compl]; omega))
    simp only [mem_compl] at hi l
    exact ⟨insert i s, by simp [hi, c], by grind⟩

theorem wordOrder_eq (h : k ≤ m) (e : Fin m → ℝ≥0∞) : wordOrder k e = ∫⁻ a in Set.Ioi 0, (k - hits (upTo a) e : ℕ) := by
  refine le_antisymm ?_ (Finset.le_inf fun s hs => ?_)
  · obtain ⟨s, c, H⟩ := exists_least e h
    refine (inf_le (mem_powersetCard_univ.2 c)).trans ?_
    rw [sum_eq_lintegral]
    refine lintegral_mono fun a => Nat.cast_le.2 ?_
    obtain E | ⟨i, hi⟩ := ({i ∈ s | ENNReal.ofReal a < e i}).eq_empty_or_nonempty
    · simp [E]
    have := s.card_filter_add_card_filter_not fun i => ENNReal.ofReal a < e i
    have : hits (upTo a) e ≤ #{i ∈ s | ¬ENNReal.ofReal a < e i} := card_le_card fun j hj => by
      simp only [mem_filter, Set.mem_Iic, not_lt] at hi hj ⊢
      exact ⟨by_contra fun n => hi.2.not_ge ((H i hi.1 j n).trans hj.2), hj.2⟩
    omega
  · rw [sum_eq_lintegral]
    refine lintegral_mono fun a => Nat.cast_le.2 ?_
    have := s.card_filter_add_card_filter_not fun i => ENNReal.ofReal a < e i
    have := mem_powersetCard_univ.1 hs
    have : #{i ∈ s | ¬ENNReal.ofReal a < e i} ≤ hits (upTo a) e := card_le_card fun j => by simp
    omega

theorem le_hits {e : Fin m → ℝ≥0∞} (h : wordOrder k e < ∞) : k ≤ hits (Set.Iio ∞) e := by
  obtain ⟨s, hs, H⟩ := Finset.inf_lt_iff.1 h
  exact mem_powersetCard_univ.1 hs ▸ card_le_card fun i hi => by simpa using ENNReal.sum_lt_top.1 H i hi

variable (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ]

theorem lintegral_hits (hA : MeasurableSet A) {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∫⁻ e, ENNReal.ofReal (f (hits A e)) ∂Measure.pi (fun _ : Fin m => μ) = ENNReal.ofReal (binMean (μ.real A) m f) := by
  classical
  induction m generalizing f with
  | zero => simp [hits, binMean]
  | succ m ih =>
    have M {m} : Measurable fun e : Fin m → ℝ≥0∞ => ENNReal.ofReal (f (hits A e)) :=
      (measurable_of_countable fun j => ENNReal.ofReal (f j)).comp (measurable_hits fun i => measurable_pi_apply i hA)
    have P := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
    have E x (e : Fin m → ℝ≥0∞) : hits A ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ≥0∞) 0).symm (x, e)) =
        hits A e + if x ∈ A then 1 else 0 := by
      simp only [hits, card_filter, Fin.sum_univ_succ]; simp [add_comm, Fin.insertNthEquiv]
    have N {f} := binMean_nonneg (f := f) (measureReal_nonneg (μ := μ) (s := A)) measureReal_le_one m
    rw [← P.lintegral_comp M, lintegral_prod _ (by exact (M.comp P.measurable).aemeasurable), ← lintegral_add_compl _ hA,
      setLIntegral_congr_fun hA (g := fun _ => _) fun x h => by simpa only [E, h, ite_true] using ih (f := fun j => f (j + 1)) fun j => hf _,
      setLIntegral_congr_fun hA.compl (g := fun _ => _) fun x (h : x ∉ A) => by simpa only [E, h, ite_false, add_zero] using ih hf,
      binMean, ← probReal_compl_eq_one_sub hA, ENNReal.ofReal_add (mul_nonneg (by simp) (N hf)) (mul_nonneg (by simp) (N fun j => hf _))]
    simp only [ENNReal.ofReal_mul measureReal_nonneg]
    simp [mul_comm, add_comm]

theorem lintegral_deficit (hA : MeasurableSet A) :
    ∫⁻ e, (k - hits A e : ℕ) ∂Measure.pi (fun _ : Fin m => μ) = ENNReal.ofReal (deficit (μ.real A) m k) := by
  simpa only [ENNReal.ofReal_natCast] using! lintegral_hits μ hA (f := fun j => (k - j : ℕ)) fun _ => Nat.cast_nonneg _

/-- Construction for order statistics used in `Heights.lintegral_wordLaw_Ioo`, `Heights.lintegral_wordLaw_upTo`. -/
def wordLaw (m k : ℕ) : Measure ℝ≥0∞ := (Measure.pi fun _ : Fin m => μ).map (wordOrder k)

theorem lintegral_wordLaw_Ioo (h : k ≤ m) : ∫⁻ a in Set.Ioi 0, wordLaw μ m k (Set.Ioo (.ofReal a) ∞) ≤
    ∫⁻ a in Set.Ioi 0, .ofReal (deficit (μ.real (upTo a)) m k - deficit (μ.real (Set.Iio ∞)) m k) := by
  have W := measurable_wordOrder (m := m) k
  have S : MeasurableSet {x : (Fin m → ℝ≥0∞) × ℝ | wordOrder k x.1 ∈ Set.Ioo (.ofReal x.2) ∞} :=
    (measurableSet_lt measurable_snd.ennreal_ofReal (W.comp measurable_fst)).inter (W.comp measurable_fst measurableSet_Iio)
  have C := measurable_of_countable fun j : ℕ => ((k - j : ℕ) : ℝ≥0∞)
  have M := C.comp (measurable_hits (m := m) (A := fun _ => Set.Iio ∞) (e := id) fun i => measurable_pi_apply i measurableSet_Iio)
  simp only [wordLaw, Measure.map_apply W measurableSet_Ioo]
  refine ((Measure.prod_apply_symm S).symm.trans (Measure.prod_apply S)).trans_le ?_
  calc _ ≤ ∫⁻ e, (∫⁻ a in Set.Ioi 0, ((k - hits (upTo a) e : ℕ) - (k - hits (Set.Iio ∞) e : ℕ))) ∂Measure.pi fun _ : Fin m => μ :=
        lintegral_mono fun e => by
          by_cases l : wordOrder k e < ∞
          · simp only [Nat.sub_eq_zero_of_le (le_hits l), Nat.cast_zero, tsub_zero, ← wordOrder_eq h]
            exact (measure_mono fun a ha => ha.1).trans (volume_below _).le
          · simp [l]
    _ = _ := by
      rw [lintegral_lintegral_swap (by exact ((C.comp measurable_hits_upTo).sub (M.comp measurable_fst)).aemeasurable)]
      congr 1; ext a
      rw [lintegral_sub (by exact M), lintegral_deficit μ measurableSet_Iic, lintegral_deficit μ measurableSet_Iio, ENNReal.ofReal_sub]
      · exact binMean_nonneg (by simp) measureReal_le_one _ fun _ => Nat.cast_nonneg _
      · rw [lintegral_deficit μ measurableSet_Iio]; simp
      · refine .of_forall fun e => Nat.cast_le.2 (Nat.sub_le_sub_left (card_le_card fun i => ?_) _)
        simpa using fun h : e i ≤ .ofReal a => h.trans_lt ENNReal.ofReal_lt_top

theorem lintegral_wordLaw_upTo (h : k ≤ m) {g : ℝ → ℝ} (hg : Measurable g) {J : ℝ}
    (hJ : .ofReal J ≤ ∫⁻ a in Set.Ioi 0, .ofReal (g a)) : ∫⁻ b in Set.Ioc 0 J, wordLaw μ m k (upTo b) ≤
      ∫⁻ a in Set.Ioi 0, .ofReal (binMean (μ.real (upTo a)) m fun j => max (g a - (k - j : ℕ)) 0) := by
  have W := measurable_wordOrder (m := m) k
  have S : MeasurableSet {x : (Fin m → ℝ≥0∞) × ℝ | wordOrder k x.1 ≤ .ofReal x.2} := measurableSet_le (by fun_prop) (by fun_prop)
  simp only [wordLaw, Measure.map_apply W measurableSet_Iic, ← lintegral_hits μ measurableSet_Iic fun _ => le_max_right _ _]
  refine ((Measure.prod_apply_symm S).symm.trans (Measure.prod_apply S)).trans_le ?_
  rw [← lintegral_lintegral_swap (by exact (((hg.comp measurable_snd).sub
    ((measurable_of_countable fun j : ℕ => ((k - j : ℕ) : ℝ)).comp measurable_hits_upTo)).max measurable_const).ennreal_ofReal.aemeasurable)]
  refine lintegral_mono fun e => ?_
  calc _ ≤ .ofReal J - wordOrder k e := by
        obtain l | l := eq_or_ne (wordOrder k e) ∞
        · simp [l]
        rw [Measure.restrict_apply' measurableSet_Ioc]
        refine (measure_mono (t := Set.Icc (wordOrder k e).toReal J) fun b hb => ⟨ENNReal.toReal_le_of_le_ofReal hb.2.1.le hb.1, hb.2.2⟩).trans ?_
        simp [ENNReal.ofReal_sub, l]
    _ ≤ _ := by
      rw [wordOrder_eq h]
      refine (tsub_le_tsub_right hJ _).trans ((lintegral_sub_le _ _ ?_).trans (lintegral_mono fun a => ?_))
      · exact (measurable_of_countable fun j : ℕ => ((k - j : ℕ) : ℝ≥0∞)).comp (measurable_hits_upTo.comp measurable_prodMk_left)
      · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_sub _ (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (le_max_left ..)

end GaussianFoundations.Heights
