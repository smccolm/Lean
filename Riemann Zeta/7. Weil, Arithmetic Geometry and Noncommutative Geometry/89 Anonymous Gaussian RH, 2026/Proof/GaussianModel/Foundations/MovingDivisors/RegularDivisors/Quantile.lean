-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Operations
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.RankOneReduction
import GaussianModel.Foundations.RiemannRoch.Regular

noncomputable section
namespace GaussianFoundations.Vanishing
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
variable {p q t : ℝ}

theorem binTail_sub_le (h0 : 0 ≤ p) (l : p ≤ q) (h1 : q ≤ 1) (m j : ℕ) :
    binTail q m j - binTail p m j ≤ m * binTail q (m - 1) (j - 1) * (q - p) := by
  have q0 := h0.trans l
  have d := sub_nonneg.2 l
  induction m generalizing j with
  | zero => cases j <;> simp
  | succ m ih =>
    obtain _ | j := j
    · simp; positivity
    have e : m * binTail q m j = m * ((1 - q) * binTail q (m - 1) j + q * binTail q (m - 1) (j - 1)) := by
      cases m <;> cases j <;> simp [binTail_succ]
    have a := mul_le_mul_of_nonneg_left (ih (j + 1)) (sub_nonneg.2 h1)
    simp only [binTail_succ, Nat.add_sub_cancel, Nat.cast_succ] at a ⊢
    linarith [mul_le_mul_of_nonneg_left (ih j) q0, mul_le_mul_of_nonneg_left (binTail_mono h0 l h1 m j) d,
      mul_nonneg d (binTail_nonneg h0 (l.trans h1) m (j + 1)), congrArg (· * (q - p)) e]

/-- `(m : ℝ) ^ (-3⁻¹ : ℝ)`, as used in `Vanishing.margin_nonneg`, `Vanishing.tendsto_margin`. -/
def margin (m : ℕ) : ℝ := (m : ℝ) ^ (-3⁻¹ : ℝ)

theorem margin_nonneg (m) : 0 ≤ margin m := by unfold margin; positivity
theorem tendsto_margin : Tendsto margin atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by simp)).comp tendsto_natCast_atTop_atTop

theorem tendsto_mul_binTail (h0 : 0 ≤ t) (h1 : t ≤ 1) {u : ℕ → ℝ} (h : ∀ᶠ m in atTop, t + margin m ≤ u m) :
    Tendsto (fun m : ℕ => m * binTail t (m - 1) ⌊u m * m⌋₊) atTop (𝓝 0) := by
  have x := (tendsto_rpow_atTop (y := 3⁻¹) (by simp)).comp tendsto_natCast_atTop_atTop
  have e := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp (x.atTop_div_const four_pos)).const_mul 64
  rw [mul_zero] at e
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (by simp) (binTail_nonneg h0 h1 ..)) ?_ e
  filter_upwards [h, x.eventually_ge_atTop 2, eventually_gt_atTop 0] with m h l p
  have c : ((m : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = m := by simpa using Real.rpow_inv_natCast_pow (x := m) (n := 3) (by simp)
  have f := (mul_le_mul_of_nonneg_right h m.cast_nonneg).trans (Nat.lt_floor_add_one _).le
  generalize ⌊u m * m⌋₊ = j at f
  simp only [Function.comp, margin, Real.rpow_neg m.cast_nonneg] at l f ⊢
  generalize (m : ℝ) ^ (3⁻¹ : ℝ) = x at c l f
  have i : 0 < x⁻¹ := by positivity
  have i' : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have a : x⁻¹ * x ^ 3 = x ^ 2 := by field_simp
  have b : x⁻¹ ^ 2 * x ^ 3 = x := by field_simp
  have := binTail_hoeffding h0 h1 (ε := x⁻¹ / 2) (m := m - 1) (k := j) (by positivity)
  simp only [Nat.cast_pred p, ← c] at this f ⊢
  grw [this (by nlinarith), show -2 * (x⁻¹ / 2) ^ 2 * (x ^ 3 - 1) ≤ -(x / 4) by nlinarith]; linarith

private theorem ceil_eq (h : 0 ≤ t) (m : ℕ) : ⌈(1 - t) * m⌉₊ = m - ⌊t * m⌋₊ := eq_of_forall_ge_iff fun k => by
  rw [Nat.ceil_le, tsub_le_iff_tsub_le, Nat.le_floor_iff (by positivity)]
  obtain l | l := le_total k m
  · rw [Nat.cast_sub l]; constructor <;> intro <;> linarith
  · have : 0 ≤ t * m := by positivity
    exact iff_of_true (by linarith [(Nat.cast_le (α := ℝ)).2 l]) (by simpa [l])

variable {L : Lin} [World L] [Sheaves L] {I : L.Sheaf Unit} {g : ℕ → Equiv.Perm Site}

theorem exists_separate_all (I : L.Sheaf Unit) : ∃ g : ℕ → Equiv.Perm Site, ∀ m, Separate (fun i => move (g i) I) m := by
  obtain ⟨S, c, l⟩ := exists_lies I
  obtain ⟨g, h, -⟩ := exists_copies ℕ countable_empty c countable_empty (empty_disjoint S)
  exact ⟨g, fun m => ⟨_, fun i _ => Lies.image l (g i), fun _ _ _ l => h.pairwise l.ne⟩⟩

private theorem flip_binTail (s : ℝ) (m j : ℕ) : 1 - binTail (1 - s) m (m + 1 - j) = binTail s m j := by
  obtain l | l := le_total j (m + 1)
  · rw [one_sub_binTail, sub_sub_cancel, Nat.sub_sub_self l]
  · simp [l, binTail_eq_zero s l]

/-- Construction for quantile used in `Vanishing.tail_level`, `Vanishing.tendsTo_level`. -/
abbrev level (I : L.Sheaf Unit) (g : ℕ → Equiv.Perm Site) (m j : ℕ) := sorted (fun i => move (g i) I) m (m - j)

section
variable (h : ∀ m, Separate (fun i => move (g i) I) m) (m j : ℕ)
include h

theorem cork_level_eq_binTail : sheafCorank (level I g m j) = binTail (sheafCorank I) m (j + 1) := by
  have i {a b} (l : a < b) := (separate_iff.1 (h (b + 1)) b b.lt_succ_self a l).indep
  rw [← flip_binTail, sheafCorank_unit, sat_sorted, rk_sorted (p := 1 - sheafCorank I) (fun a b n => n.lt_or_gt.elim i fun l => (i l).symm)] <;> simp [sheafCorank_unit]

variable [Places L]

theorem tail_level (v a) : tail (level I g m j) v a = binTail (tail I v a) m (j + 1) := by
  rw [← flip_binTail, tail_sorted (s := tail I v a) (h m)] <;> simp

theorem hid_level_le_mul_binTail : hid (level I g m j) ≤ m * binTail (sheafCorank I) (m - 1) j * hid I := by
  refine (hiddenLength_sorted_le (h m) (r := 1 - sheafCorank I) (d := hid I) (by simp [sheafCorank_unit]) (by simp) _).trans_eq ?_
  cases m <;> simp [flip_binTail]

theorem height_level_le (l : sheafCorank I < t) (h1 : t ≤ 1) :
    height (level I g m j) ≤ (∫ v, quantile I t v) + m * binTail t (m - 1) j * height I := by
  have h0 := (sheafCorank_nonneg I).trans l.le
  have a : hid (level I g m j) ≤ m * binTail t (m - 1) j * hid I := by
    grw [hid_level_le_mul_binTail h, binTail_mono (sheafCorank_nonneg I) l.le h1]; simp
  have b : ∀ᵐ v, locLen (level I g m j) v ≤ quantile I t v + m * binTail t (m - 1) j * locLen I v := by
    filter_upwards [ae_lt_quantile_iff I, ae_integrableOn_tail I, ae_integrableOn_tail (level I g m j)] with v q i i'
    have k : IntegrableOn ((Ioo 0 (quantile I t v)).indicator fun _ => (1 : ℝ)) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).integrableOn
    refine (setIntegral_mono_on i' (k.add (i.const_mul (m * binTail t (m - 1) j))) measurableSet_Ioi fun a (p : 0 < a) => ?_).trans_eq ?_
    · have c := corank_le_tail I v a
      have d := sub_nonneg.2 c
      simp only [tail_level h, cork_level_eq_binTail h, Pi.add_apply, indicator_apply, mem_Ioo, p, true_and, q t l a p.le]
      split_ifs with x
      · have := binTail_nonneg h0 h1 (m - 1) j
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        linarith [binTail_le_one (tail_nonneg I v a) (by simp) m (j + 1), binTail_nonneg (sheafCorank_nonneg I) (by linarith) m (j + 1)]
      · grw [binTail_sub_le (by simp) c (by simp), binTail_mono (by simp) (not_lt.1 x) h1]; simp
    · rw [integral_add' k (i.const_mul _), integral_const_mul, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]
      simp [locLen]
  have c := integral_mono_ae (integrable_locLen _) ((integrable_quantile l).add ((integrable_locLen I).const_mul _)) b
  rw [integral_add' (integrable_quantile l) ((integrable_locLen I).const_mul _), integral_const_mul, integral_locLen, integral_locLen] at c
  linarith

omit [Places L] in
theorem cork_level_le_mul_binTail (l : sheafCorank I < t) (h1 : t ≤ 1) : sheafCorank (level I g m j) ≤ m * binTail t (m - 1) j := by
  have h0 := (sheafCorank_nonneg I).trans l.le
  have e m k : binTail 0 m (k + 1) = 0 := by induction m <;> simp [binTail_succ, *]
  have a := binTail_sub_le le_rfl h0 h1 m (j + 1)
  simp only [e, sub_zero, Nat.add_sub_cancel] at a
  grw [cork_level_eq_binTail h, binTail_mono (sheafCorank_nonneg I) l.le h1, a]
  exact mul_le_of_le_one_right (mul_nonneg (by simp) (binTail_nonneg h0 h1 ..)) h1

theorem tendsto_lenMod_level (l : sheafCorank I < t) {u : ℕ → ℝ} (z : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun m => lenMod (quantile I t) (level I g m ⌊u m * m⌋₊)) atTop (𝓝 0) := by
  rw [← integral_zero L.Place ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence _ (fun _ => (integrable_lenTo _ (integrable_quantile l)).1) (integrable_quantile l)
    (fun m => .of_forall fun v => ?_) (.of_forall fun v => ?_)
  · grw [Real.norm_of_nonneg (by simp), lenTo_le_rk _ _ (by simp), rk_le_one] <;> simp
  simp only [lenTo, integral_Ioc_eq_integral_Ioo, Nat.card_unique, Nat.cast_one]
  refine (tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) (fun _ => 1)
    (fun _ => Measurable.aestronglyMeasurable (by fun_prop)) (integrable_const 1) (fun m => .of_forall fun a => ?_)
    ((ae_restrict_mem measurableSet_Ioo).mono fun a m => ?_)).mono_right (by simp)
  · rw [Real.norm_of_nonneg] <;> simp
  obtain ⟨s, x, y⟩ := exists_between (lt_tail_of_lt_quantile m.1.le m.2)
  simpa [tail_level h] using Tendsto.const_sub 1 <| tendsto_binTail_one (by simp) (by simp) y (k := fun m => ⌊u m * m⌋₊ + 1) <| by
    filter_upwards [z.eventually (Icc_mem_nhds ((sheafCorank_nonneg I).trans_lt l) x)] with m ⟨p, q⟩
    grw [Nat.cast_succ, Nat.floor_le (by positivity), q]

end

variable [Places L]

theorem top_zero : TendsTo (fun _ => (⊤ : L.Sheaf Unit)) 0 := ⟨integrable_zero .., .rfl, by simp, by simp, by simp⟩

theorem tendsTo_sorted (h : ∀ m, Separate (fun i => move (g i) I) m) (l : sheafCorank I < t) :
    TendsTo (fun m => sorted (fun i => move (g i) I) m ⌈(1 - t - margin m) * m⌉₊) (quantile I t) := by
  obtain h1 | h1 := le_total 1 t
  · have e m : ⌈(1 - t - margin m) * m⌉₊ = 0 := Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith [margin_nonneg m]) (by simp))
    rw [show quantile I t = 0 from funext fun v => (quantile_le le_rfl ((tail_le_one ..).trans h1)).antisymm (by simp)]
    simpa only [e, sorted_zero] using top_zero
  have h0 := (sheafCorank_nonneg I).trans l.le
  have z := tendsto_mul_binTail h0 h1 (.of_forall fun _ => le_rfl)
  simp only [sub_sub, ceil_eq (add_nonneg h0 (margin_nonneg _))]
  exact tendsTo_of_height_le (integrable_quantile l) (.of_forall (by simp)) (squeeze_zero (by simp) (fun m => cork_level_le_mul_binTail h m _ l h1) z)
    (tendsto_lenMod_level h l (by simpa using tendsto_margin.const_add t))
    (by simpa using (z.mul_const (height I)).const_add (∫ v, quantile I t v)) fun m => height_level_le h m _ l h1

theorem tendsTo_level (h : ∀ m, Separate (fun i => move (g i) I) m) (l : sheafCorank I < t) (h1 : t ≤ 1) {u : ℕ → ℝ} (e : Tendsto u atTop (𝓝 t))
    (c : ContinuousWithinAt (fun s => ∫ v, quantile I s v) (Iio t) t) : TendsTo (fun m => level I g m ⌊u m * m⌋₊) (quantile I t) := by
  have z {s} (a : sheafCorank I < s) (b : s < t) := tendsto_mul_binTail ((sheafCorank_nonneg I).trans a.le) (b.le.trans h1)
    (((tendsto_margin.const_add s).eventually_lt e (by simpa)).mono fun _ => le_of_lt)
  obtain ⟨s, a, b⟩ := exists_between l
  have x := squeeze_zero (by simp) (fun m => cork_level_le_mul_binTail h m _ a (b.le.trans h1)) (z a b)
  have y := tendsto_lenMod_level h l e
  refine ⟨integrable_quantile l, .of_forall (by simp), x, y, tendsto_order.2 ⟨fun r p => ?_, fun r p => ?_⟩⟩
  · filter_upwards [(((x.const_sub 1).mul_const (∫ v, quantile I t v)).sub y).eventually_const_lt (u := r) (by simpa)] with m q
    rw [sheafCorank_unit] at q; linarith [add_le_height (integrable_quantile l) (level I g m ⌊u m * m⌋₊), hiddenDegree_nonneg (level I g m ⌊u m * m⌋₊)]
  obtain ⟨s, p, a, b⟩ := ((c.eventually_lt_const p).and (Ioo_mem_nhdsLT l)).exists
  exact ((((z a b).mul_const (height I)).const_add (∫ v, quantile I s v)).eventually_lt_const (by simpa)).mono
    fun m => (height_level_le h m _ a (b.le.trans h1)).trans_lt

theorem countable_not_tendsTo (h : ∀ m, Separate (fun i => move (g i) I) m) :
    {t ∈ Ioo (sheafCorank I) 1 | ¬TendsTo (fun m => sorted (fun i => move (g i) I) m ⌈(1 - t) * m⌉₊) (quantile I t)}.Countable := by
  have a : AntitoneOn (fun s => ∫ v, quantile I s v) (Ioi (sheafCorank I)) := fun s a t b l =>
    integral_mono_ae (integrable_quantile b) (integrable_quantile a) ((ae_antitoneOn_quantile I).mono fun v h => h a b l)
  apply a.countable_not_continuousWithinAt.mono
  refine fun t ⟨m, n⟩ => ⟨m.1, fun c => n ?_⟩
  simp only [ceil_eq ((sheafCorank_nonneg I).trans m.1.le)]
  exact tendsTo_level h m.1 m.2.le tendsto_const_nhds (c.continuousAt (Ioi_mem_nhds m.1)).continuousWithinAt

theorem regularLaws {α : Type} (C : Constants L) (A : α → L.Sub Unit) : C.RegularLaws A where
  zero := ⟨_, by simp, top_zero⟩
  add := fun ⟨I, r, h⟩ ⟨I', r', h'⟩ => by
    choose g s using fun n => exists_apart (I n) (I' n)
    exact ⟨_, fun n => C.sheaves_mul (r n) (C.sheaves_move _ (r' n)), mul h (h'.move g) s⟩
  sup := fun ⟨I, r, h⟩ ⟨I', r', h'⟩ => ⟨_, fun n => Class.inf _ (r n) (r' n), (sup_inf h h').2⟩
  inf := fun ⟨I, r, h⟩ ⟨I', r', h'⟩ => ⟨_, fun n => Class.sup _ (r n) (r' n), (sup_inf h h').1⟩
  congr := fun ⟨I, r, h⟩ e => ⟨I, r, h.congr e⟩
  closed {J} i h := by
    have p : ∫ v, max (-J v) 0 ≤ 0 := le_of_forall_gt fun ε p => by
      obtain ⟨J', ⟨_, _, t⟩, l⟩ := h ε p
      exact (integral_mono_ae i.neg_part (i.sub t.1).abs (t.2.mono fun v (p : 0 ≤ J' v) => by simp only [Pi.sub_apply]; grind)).trans_lt l
    have (n : ℕ) : ∃ I, C.sheaves A I ∧ err J I ≤ 3 * (1 / (n + 1)) := by
      obtain ⟨J', ⟨I, r, t⟩, l⟩ := h (1 / (n + 1)) (by positivity)
      obtain ⟨m, e⟩ := (t.err.eventually_lt_const (show (0 : ℝ) < 1 / (n + 1) by positivity)).exists
      exact ⟨_, r m, by linarith [err_le i t.1 (I m)]⟩
    choose I r e using this
    refine ⟨I, r, tendsTo_iff_err.2 ⟨i, ?_, squeeze_zero (by simp) e (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ))⟩⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => le_max_right ..) i.neg_part).1 (p.antisymm (by positivity))] with v e
    simpa using e
  quantile {ι _ F t} r l := by
    obtain _ | _ := isEmpty_or_nonempty ι
    · rw [show quantile F t = 0 from funext fun v =>
        (quantile_le le_rfl ((tail_le_card ..).trans (by simpa using (sheafCorank_nonneg F).trans l.le))).antisymm (by simp)]
      exact ⟨_, by simp, top_zero⟩
    obtain ⟨S, c, o⟩ := exists_lies F
    obtain ⟨Φ, h, k, o'⟩ := C.ample.exists_packing ι c
    have s := Lies.apart_compl o (lies_sheaf o')
    obtain ⟨g, e⟩ := exists_separate_all (pack (sheaf Φ) F)
    rw [← h.quantile_pack (C.neutral k) s]
    refine ⟨_, fun m => Class.sorted _ fun i _ => C.sheaves_move _ (Class.pack _ (C.sheaves_const k) r), tendsTo_sorted e ?_⟩
    rw [h.corank_pack_sheaf (C.neutral k) s]; exact div_lt_div_of_pos_right l (mod_cast Nat.card_pos)

end GaussianFoundations.Vanishing
