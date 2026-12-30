-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.Opposite
import GaussianModel.Foundations.Sites.Independence
import GaussianModel.Foundations.Slopes.Height

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open _root_.GaussianFoundations.Flag MeasureTheory Filter Topology Finsupp

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α} {C : ℝ}

theorem law_congr (h : ∀ t, rk (y t) = rk (z t)) : y.law = z.law := ext_tail _ _ (by simpa)
theorem norm_sq_eq (y : Flag α) : ‖y‖ ^ 2 = ∫ x, x ^ 2 ∂y.law := Real.sq_sqrt (by positivity)

/-- Predicate for charge used in `TestsBoundedBy.HasKurtosisBound.map`, `TestsBoundedBy.HasKurtosisBound.add`. -/
def HasKurtosisBound (C : ℝ) (y : Flag α) : Prop := Integrable (fun x => x ^ 4) y.law ∧ ∫ x, x ^ 4 ∂y.law ≤ C * (‖y‖ ^ 2) ^ 2

theorem HasKurtosisBound.map (h : HasKurtosisBound C y) (c : ℝ) (e : z.law = y.law.map (c * ·)) : HasKurtosisBound C z := by
  rw [HasKurtosisBound, norm_sq_eq] at *
  rw [e, integrable_map_measure, integral_map, integral_map]; any_goals fun_prop
  simp only [Function.comp_def, mul_pow, integral_const_mul]
  exact ⟨h.1.const_mul _, by linear_combination (c ^ 2) ^ 2 * h.2⟩

theorem HasKurtosisBound.smul (h : HasKurtosisBound C y) (c : ℝ) : HasKurtosisBound C (c • y) := h.map _ (y.law_comp _)

theorem HasKurtosisBound.add [CompleteSpace α] (h : HasKurtosisBound C y) (h' : HasKurtosisBound C z) (l : 3 ≤ C) (one : rk (⊤ : α) = 1) (m : y.mean = 0) (m' : z.mean = 0)
    (i : ∀ s t, rk (y s ⊓ z t) = rk (y s) * rk (z t)) : HasKurtosisBound C (y + z) := by
  have p {y : Flag α} (h : HasKurtosisBound C y) {k} (l : k ≤ 4) : Integrable (fun x => x ^ k) y.law := (integrable_norm_iff (by fun_prop)).1 <| by
    simpa using integrable_norm_pow_of_le (f := fun x : ℝ => x) (by fun_prop) l (by simpa using h.1.norm)
  have t k (m : k ∈ Finset.range (4 + 1)) := ((p h (Finset.mem_range_succ_iff.1 m)).mul_prod (p h' (Nat.sub_le 4 k))).mul_const (Nat.choose 4 k : ℝ)
  rw [HasKurtosisBound, integral_law_add y z _, law_add, integrable_map_measure (by fun_prop) (by fun_prop), joint_eq_prod i, Flag.norm_add_sq, pair_eq_mul i, m]
  simp only [Function.comp_def, add_pow _ _ 4]
  refine ⟨integrable_finsetSum _ t, ?_⟩
  rw [integral_finsetSum _ t]
  simp only [integral_mul_const, fun k => integral_prod_mul (μ := y.law) (ν := z.law) (fun x => x ^ k) fun x => x ^ (4 - k)]
  rw [mean] at m m'
  simp [Finset.sum_range_succ, one, m, m', ← norm_sq_eq, Nat.choose]
  linear_combination h.2 + h'.2 + 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 * l

theorem integrable_iff [CompleteSpace α] (h : y + z = 0) :
    Integrable (fun x => x ^ 4) y.law ↔ Summable fun k : ℕ => rk (⊤ : α) - rk (y (-√√k) ⊓ z (-√√k)) := by
  have ms (k : ℕ) : MeasurableSet {x : ℝ | k < x ^ 4} := by measurability
  have e (k : ℕ) : rk (⊤ : α) - rk (y (-√√k) ⊓ z (-√√k)) = y.law.real {x | k < x ^ 4} := by
    rw [sub_eq_iff_comm, ← y.law_univ, ← measureReal_compl (ms k), ← (isJoint y z).quadrant, ← (isJoint y z).fst,
      map_measureReal_apply measurable_fst (ms k).compl]
    refine measureReal_congr (eventuallyEqSet_iff.2 ((add_eq_zero_iff_ae.1 h).mono fun p e => ?_))
    have : |p.1| ≤ √√k ↔ p.1 ^ 4 ≤ k := by rw [Real.le_sqrt, Real.le_sqrt, sq_abs, ← pow_mul] <;> positivity
    simp [← this, abs_le, eq_neg_of_add_eq_zero_right e, Prod.le_def]
  have s : ∑' k : ℕ, y.law {x | k < x ^ 4} = ∫⁻ x, ‖(⌈x ^ 4⌉₊ : ℝ)‖ₑ ∂y.law := by
    simp only [← lintegral_indicator_one (ms _)]
    rw [← lintegral_tsum fun k => (measurable_one.indicator (ms k)).aemeasurable]; congr 1; ext x
    rw [tsum_eq_sum (s := .range ⌈x ^ 4⌉₊) (by simp [Nat.lt_ceil]), Finset.sum_congr rfl (g := fun _ => 1) (by simp +contextual [Nat.lt_ceil])]; simp
  have c : Measurable fun x : ℝ => (⌈x ^ 4⌉₊ : ℝ) := measurable_from_nat.comp (Measurable.nat_ceil (by fun_prop))
  trans Integrable (fun x : ℝ => (⌈x ^ 4⌉₊ : ℝ)) y.law
  · exact ⟨fun i => (i.add (integrable_const 1)).mono' c.aestronglyMeasurable (.of_forall fun x => by simpa using (Nat.ceil_lt_add_one (by positivity)).le),
      fun i => i.mono' (by fun_prop) (.of_forall fun x => (Real.norm_of_nonneg (by positivity)).trans_le (Nat.le_ceil _))⟩
  simp only [e, Integrable, c.aestronglyMeasurable, true_and, HasFiniteIntegral, ← s]
  exact ⟨fun h => ENNReal.summable_toReal h.ne, fun h => by simpa using h.tsum_ofReal_lt_top⟩

end

/-- Structure for charge with fields including `Y`, `neutral`, `on`, `anti`. See `TestsBoundedBy.Steps.tame`. -/
structure Steps (L : Lin) [World L] where
  /-- Field of `Steps` used by `TestsBoundedBy.Steps.tame`, `TestsBoundedBy.Steps.near`. -/
  Y : (Site →₀ ℝ) → ℝ → L.Sub Unit
  neutral (ξ t) : Neutral (Y ξ t)
  on (ξ t) : On ξ.support (Y ξ t)
  anti (ξ) : Antitone (Y ξ)
  inf (ξ η s t) : Y ξ s ⊓ Y η t ≤ Y (ξ + η) (s + t)
  zero {t} : 0 < t → Y 0 t = ⊥
  sup (ξ t) : Y ξ t ⊔ Y (-ξ) (-t) = ⊤
  smul (ξ t) {c : ℝ} : 0 < c → Y (c • ξ) t = Y ξ (t / c)
  same (a b c t) : rk (Y (single a c) t) = rk (Y (single b c) t)
  fourth : ∃ a, Summable fun k : ℕ => 1 - rk (Y (single a 1) (-√√k) ⊓ Y (-single a 1) (-√√k))
  ne : ∃ a b, ∃ t > 0, Y (single a 1 + -single b 1) t ≠ ⊥

namespace Steps
variable {L : Lin} [World L] (S : Steps L) (ξ η : Site →₀ ℝ)

theorem inf_eq {s t} (h : 0 < s + t) : S.Y ξ s ⊓ S.Y (-ξ) t = ⊥ := by simpa [S.zero h] using S.inf ξ (-ξ) s t
theorem zero_top {t} (h : t ≤ 0) : S.Y 0 t = ⊤ := top_le_iff.1 (le_trans (by simpa using S.sup 0 0) (S.anti 0 h))

theorem decay : ∃ C, ∀ t > 0, (1 - rk (S.Y ξ (-t))) * t ^ 4 ≤ C := by
  have zero : ∃ C, ∀ t > 0, (1 - rk (S.Y 0 (-t))) * t ^ 4 ≤ C := ⟨0, fun t p => by simp [S.zero_top, p.le]⟩
  induction ξ using Finsupp.induction_linear with
  | zero => exact zero
  | add ξ η a b =>
    obtain ⟨⟨C, a⟩, D, b⟩ := And.intro a b
    refine ⟨16 * (C + D), fun t p => ?_⟩
    have i := rk_mono (S.inf ξ η (-(t / 2)) (-(t / 2))); rw [← neg_add, add_halves] at i
    linear_combination 16 * (a _ (half_pos p) + b _ (half_pos p)) +
      t ^ 4 * (i - rk_sup_add_inf (S.Y ξ (-(t / 2))) (S.Y η (-(t / 2))) + rk_le_one (S.Y ξ (-(t / 2)) ⊔ S.Y η (-(t / 2))))
  | single b c =>
    obtain rfl | ne := eq_or_ne c 0; simpa using zero
    obtain ⟨a, C, h⟩ := S.fourth
    have q := abs_pos.2 ne
    refine ⟨C * |c| ^ 4, fun t p => ?_⟩
    have := sub_nonneg.2 (rk_le_one (S.Y (single b c) (-t)))
    grw [← div_le_iff₀ (by positivity), mul_div_assoc, ← div_pow, Nat.le_ceil ((t / |c|) ^ 4), ← nsmul_eq_mul', ← Finset.card_range ⌈_⌉₊]
    refine (Finset.card_nsmul_le_sum _ _ _ fun k m => ?_).trans (sum_le_hasSum _ (fun _ _ => sub_nonneg.2 (rk_le_one _)) h)
    have l : √√k ≤ t / |c| := by
      rw [Real.sqrt_le_left (by positivity), Real.sqrt_le_left (by positivity), ← pow_mul]; exact (Nat.lt_ceil.1 (Finset.mem_range.1 m)).le
    rw [S.same b a]; gcongr
    obtain e | e := abs_choice c
    · rw [show single a c = |c| • single a 1 by simp [e], S.smul _ _ q, neg_div]; exact inf_le_of_left_le (S.anti _ (neg_le_neg l))
    · rw [show single a c = |c| • -single a 1 by simp [e], S.smul _ _ q, neg_div]; exact inf_le_of_right_le (S.anti _ (neg_le_neg l))

theorem tame : Flag.Tame (S.Y ξ) := by
  obtain ⟨⟨C, a⟩, D, b⟩ := And.intro (S.decay ξ) (S.decay (-ξ))
  refine .of_le (S.anti ξ) (g := fun k => (C + 16 * D) / k ^ 4) (((Real.summable_nat_pow_inv (p := 3)).2 (by simp) |>.mul_left (C + 16 * D)).congr
    fun k => by obtain _ | k := k; simp; field_simp) ((eventually_gt_atTop 0).mono fun k p => ?_)
  replace p : (0 : ℝ) < k := by simpa
  have r := rk_sup_add_inf (S.Y ξ k) (S.Y (-ξ) (-(k / 2)))
  rw [S.inf_eq ξ (by linarith), rk_bot] at r
  rw [le_div_iff₀ (by positivity), tails, show rk (⊤ : L.Sub Unit) = 1 by simp]
  linear_combination a k p + 16 * b _ (half_pos p) + (k : ℝ) ^ 4 * (rk_le_one (S.Y ξ k ⊔ S.Y (-ξ) (-(k / 2))) - r)

/-- `reg _ (S.tame ξ)`, as used in `TestsBoundedBy.Steps.rk_raw_single_eq`, `TestsBoundedBy.Steps.flag_additive_raw`. -/
def raw : Flag (L.Sub Unit) := reg _ (S.tame ξ)

theorem le_unadjusted (t) : S.Y ξ t ≤ S.raw ξ t := le_reg _ t
theorem tendsto (t) : Tendsto (S.Y ξ) (𝓝[<] t) (𝓝 (S.raw ξ t)) := tendsto_reg _ t
theorem near : Near (S.raw ξ) (S.Y ξ) := near_reg _

theorem auxiliaryMap_zero : S.raw 0 = 0 := (S.near 0).eq fun s t l => by
  have e t : S.Y 0 t = (0 : Flag _) t := by rw [Flag.zero_apply]; split_ifs with h; exacts [S.zero_top h, S.zero (not_le.1 h)]
  simpa only [e, and_self] using Flag.antitone _ l.le

theorem flag_additive_raw : Flag.Additive S.raw := by
  have le ξ η a b : S.raw ξ a ⊓ S.raw η b ≤ S.raw (ξ + η) (a + b) := ge_of_tendsto (S.tendsto ..) <| eventually_mem_nhdsWithin.mono fun t (l : t < _) =>
    (inf_le_inf (S.near ξ (s := (t + a - b) / 2) (by linarith)).1 (S.near η (s := (t + b - a) / 2) (by linarith)).1).trans
      ((S.inf ..).trans (S.anti _ (by linarith)))
  have m ξ η : (S.raw ξ).mean + (S.raw η).mean ≤ (S.raw (ξ + η)).mean := by simpa using mean_mono (add_le_iff.2 (le ξ η))
  have o ξ : (S.raw (-ξ)).mean = -(S.raw ξ).mean := mean_opposite <| le_antisymm (by simpa [S.auxiliaryMap_zero] using add_le_iff.2 (le ξ (-ξ)))
    (Flag.add_nonneg_iff.2 fun a b l => top_le_iff.1 ((S.sup ξ a).ge.trans (sup_le_sup (S.le_unadjusted ..) ((S.anti _ (by linarith)).trans (S.le_unadjusted ..)))))
  exact fun ξ η => (add_eq (le ξ η) (by have := m (ξ + η) (-η); rw [o, add_neg_cancel_right] at this; linarith)).symm

theorem unadjusted_smul {c : ℝ} (p : 0 ≤ c) : S.raw (c • ξ) = c • S.raw ξ := by
  obtain rfl | p := p.eq_or_lt; simp [S.auxiliaryMap_zero]
  exact (S.near _).eq fun s t l => by simpa only [Flag.smul_apply _ p, S.smul _ _ p] using S.near ξ (div_lt_div_of_pos_right l p)

theorem rk_raw_single_eq (a b c t) : rk (S.raw (single a c) t) = rk (S.raw (single b c) t) :=
  tendsto_nhds_unique (((continuous_rk.tendsto _).comp (S.tendsto ..)).congr (S.same a b c)) ((continuous_rk.tendsto _).comp (S.tendsto ..))

/-- `(S.raw ξ).shift (-(S.raw ξ).mean)`, as used in `TestsBoundedBy.Steps.on_flag`, `TestsBoundedBy.Steps.emb_flag`. -/
def flag : Flag (L.Sub Unit) := (S.raw ξ).shift (-(S.raw ξ).mean)

@[simp] theorem mean_flag : (S.flag ξ).mean = 0 := by simp [flag]
theorem on_flag (t) : On ξ.support (S.flag ξ t) := ((S.near ξ).isIn (On.closed _ _) (S.on ξ)).shift _ t
theorem neutral_flag (t) : Neutral (S.flag ξ t) := ((S.near ξ).isIn (closed_neutral _) (S.neutral ξ)).shift _ t

theorem additive : Flag.Additive S.flag := fun ξ η => by
  simp only [flag, S.flag_additive_raw ξ η, shift_add, add_shift, shift_shift, mean_add]; congr 1; ring
theorem flag_smul {c : ℝ} (p : 0 ≤ c) : S.flag (c • ξ) = c • S.flag ξ := by simp [flag, S.unadjusted_smul _ p, smul_shift _ p, mean_smul _ p]

variable {ξ η} in
theorem emb_flag (π : Emb L L) (h : ∀ t, π (S.Y ξ t) = S.Y η t) (t) : π (S.flag ξ t) = S.flag η t := by
  have e t : π (S.raw ξ t) = S.raw η t := tendsto_nhds_unique (((π.continuous.tendsto _).comp (S.tendsto ..)).congr h) (S.tendsto ..)
  simp [flag, e, mean, law_congr (y := S.raw ξ) (z := S.raw η) (by simp [← e])]

theorem law_single (a b) (c : ℝ) : (S.flag (single b c)).law = (S.flag (single a 1)).law.map (c * ·) := by
  rw [law_congr (z := S.flag (single a c)) (by simp [flag, S.rk_raw_single_eq b a, mean, law_congr (S.rk_raw_single_eq b a c)])]
  have k {c : ℝ} (p : 0 ≤ c) : (S.flag (single a c)).law = (S.flag (single a 1)).law.map (c * ·) := by
    rw [← smul_single_one, S.flag_smul _ p, Flag.smul_eq _ p, law_comp]
  obtain p | p := le_total 0 c; exact k p
  rw [law_opposite (y := S.flag (single a (-c))) (by simpa using S.additive.add_neg (single a (-c))), k (neg_nonneg.2 p),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

variable {ξ η} in
theorem indep (d : Disjoint ξ.support η.support) (s t) : rk (S.flag ξ s ⊓ S.flag η t) = rk (S.flag ξ s) * rk (S.flag η t) := by
  rw [← Tensor.rk_tens (S.on_flag ξ s) (On.compl (S.on_flag η t) (Finset.disjoint_coe.2 d)), ← rk_reindex (.prodPUnit Unit), Lin.Sub.tens_unit,
    Lin.Sub.pow_unit]

theorem exists_pair : ∃ v > 0, ∀ ξ η, pair (S.flag ξ) (S.flag η) = v * ξ.sum fun s x => x * η s := by
  obtain ⟨a, b, t, p, ne⟩ := S.ne
  have smul ξ s (c : ℝ) : pair (S.flag ξ) (S.flag (single s c)) = c * pair (S.flag (single s 1)) (S.flag ξ) := by
    wlog p : 0 ≤ c generalizing c
    · simpa [S.additive.pair_neg] using this (-c) (by linarith)
    rw [← smul_single_one, S.flag_smul _ p, pair_smul_right _ _ p, Flag.pair_comm]
  have key ξ η : pair (S.flag ξ) (S.flag η) = ‖S.flag (single a 1)‖ ^ 2 * ξ.sum fun s x => x * η s := by
    induction ξ using Finsupp.induction_linear with
    | zero => simp [S.additive.zero]
    | add ξ ζ x y => rw [Flag.pair_comm] at x y ⊢; rw [S.additive.pair_add, x, y, sum_add_index' (by simp) (by simp [add_mul]), mul_add]
    | single s c =>
      rw [sum_single_index (zero_mul _)]
      induction η using Finsupp.induction_linear with
      | zero => simp [S.additive.zero]
      | add _ _ x y => simp [S.additive.pair_add, x, y, mul_add]
      | single u d =>
        rw [smul, smul]
        obtain rfl | e := eq_or_ne s u
        · simp [Flag.pair_self, norm_sq_eq, S.law_single a s]; ring
        · simp [pair_eq_mul (S.indep (ξ := single s 1) (η := single u 1) (by simp [support_single, e])), e]
  refine ⟨_, (sq_nonneg _).lt_of_ne' fun z => ne (le_bot_iff.1 ((S.le_unadjusted ..).trans_eq ?_)), key⟩
  have e : S.flag (single a 1 + -single b 1) = 0 := by
    rw [← Flag.norm_eq_zero, ← sq_eq_zero_iff, ← Flag.pair_self, key, z, zero_mul]
  have m : (S.raw (single a 1 + -single b 1)).mean = 0 := by
    rw [S.flag_additive_raw, mean_add, mean_opposite (S.flag_additive_raw.add_neg _), mean, mean, law_congr (S.rk_raw_single_eq a b 1), add_neg_cancel]
  simpa [flag, m, Flag.zero_apply, p.not_ge] using congr($e t)

theorem exists_hasKurtosisBound : ∃ C, ∀ ξ, HasKurtosisBound C (S.flag ξ) := by
  obtain ⟨a, h⟩ := S.fourth
  obtain ⟨v, p, e⟩ := S.exists_pair
  have i := (integrable_iff (S.flag_additive_raw.add_neg (single a 1))).2 <| h.of_nonneg_of_le (fun _ => sub_nonneg.2 (rk_mono le_top))
    fun k => sub_le_sub (by simp) (rk_mono (inf_le_inf (S.le_unadjusted ..) (S.le_unadjusted ..)))
  have n : ‖S.flag (single a 1)‖ ^ 2 = v := by simpa [Flag.pair_self] using e (single a 1) (single a 1)
  obtain ⟨C, l, l'⟩ := exists_ge_ge 3 ((∫ x, x ^ 4 ∂(S.flag (single a 1)).law) / v ^ 2)
  have k : HasKurtosisBound C (S.flag (single a 1)) := by
    refine ⟨?_, n ▸ (div_le_iff₀ (by positivity)).1 l'⟩
    rw [flag, shift, law_comp, integrable_map_measure (by fun_prop) (by fun_prop)]; generalize -(S.raw _).mean = m
    refine ((i.add (integrable_const (m ^ 4))).const_mul (2 ^ 3)).mono' (by fun_prop) (.of_forall fun x => ?_)
    exact (Real.norm_of_nonneg (Even.pow_nonneg (by decide) _)).trans_le (Even.add_pow_le (by decide))
  refine ⟨C, fun ξ => ?_⟩
  induction ξ using Finsupp.induction with
  | zero => simpa using k.map 0 (S.law_single a a 0)
  | single_add b c ξ m z h =>
    rw [S.additive]; exact (k.map c (S.law_single ..)).add h l (by simp) (by simp) (by simp) (S.indep (by simpa [support_single _ z] using m))

end Steps
end GaussianFoundations.TestsBoundedBy
