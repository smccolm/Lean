-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.ApproximateSpans

noncomputable section
namespace GaussianFoundations.Cost.Dual
open Finset Seed Real

variable {ι α R K : Type*} [Fintype ι] [CommRing R] [Field K] {F : Finset (ι → ℤ)} {H H' m ε : ℝ}

/-- Predicate for bohr transference used in `Cost.Dual.Hull.mono`, `Cost.Dual.Hull.comp`. -/
def Hull (H : ℝ) (F : Finset (ι → ℤ)) (T : ι → R) : Prop :=
  ∀ ℓ : ι → ℤ, (∀ i, |(ℓ i : ℝ)| ≤ H) → (∀ f ∈ F, ∑ i, ℓ i * f i = 0) → ∑ i, (ℓ i : R) * T i = 0

lemma Hull.mono {T : ι → R} (h : Hull H F T) (hH : H' ≤ H) : Hull H' F T :=
  fun ℓ hℓ => h ℓ fun i => (hℓ i).trans hH

lemma Hull.comp {S : Type*} [CommRing S] {T : ι → R} (h : Hull H F T) (φ : R →+ S) :
    Hull H F fun i => φ (T i) := fun ℓ hℓ hF => by
  simpa only [← zsmul_eq_mul, map_sum, map_zsmul, map_zero] using congrArg φ (h ℓ hℓ hF)

/-- `Complex.exp ((2 * π * x : ℝ) * Complex.I)`, as used in `Cost.Dual.integral_expTwoPiI₂`, `Cost.Dual.norm_mean_le`. -/
def expTwoPiI₂ (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

lemma expTwoPiI_add₁₁ (x y : ℝ) : expTwoPiI₂ (x + y) = expTwoPiI₂ x * expTwoPiI₂ y := by
  simp only [expTwoPiI₂, ← Complex.exp_add]; congr 1; push_cast; ring

@[simp] lemma expTwoPiI_zero₅ : expTwoPiI₂ 0 = 1 := by simp [expTwoPiI₂]

@[simp] lemma norm_expTwoPiI₉ (x : ℝ) : ‖expTwoPiI₂ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma expTwoPiI_sum₄ (s : Finset α) (x : α → ℝ) : expTwoPiI₂ (∑ i ∈ s, x i) = ∏ i ∈ s, expTwoPiI₂ (x i) := by
  induction s using Finset.cons_induction <;> simp [expTwoPiI_add₁₁, *]

lemma expTwoPiI_pow₂ (x : ℝ) (n : ℕ) : expTwoPiI₂ x ^ n = expTwoPiI₂ (n * x) := by
  simpa using (expTwoPiI_sum₄ (range n) fun _ => x).symm

lemma exponential_int (n : ℤ) : expTwoPiI₂ n = 1 := by
  rw [← Complex.exp_int_mul_two_pi_mul_I n, expTwoPiI₂]; congr 1; push_cast; ring

lemma integral_expTwoPiI₂ (n : ℤ) : ∫ t in (0 : ℝ)..1, expTwoPiI₂ (n * t) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  have e (t : ℝ) : expTwoPiI₂ (n * t) = Complex.exp (n * (2 * π * Complex.I) * t) := by
    rw [expTwoPiI₂]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_exp_mul_complex (by simp [h])]
  simp [Complex.exp_int_mul_two_pi_mul_I]

lemma norm_constant_le (s : Finset α) (c : α → ℂ) (n : α → ℤ) {B : ℝ}
    (h : ∀ t : ℝ, ‖∑ a ∈ s, c a * expTwoPiI₂ (n a * t)‖ ≤ B) : ‖∑ a ∈ s with n a = 0, c a‖ ≤ B := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) fun t _ => h t
  rw [intervalIntegral.integral_finsetSum fun a _ =>
    Continuous.intervalIntegrable (by unfold expTwoPiI₂; fun_prop) _ _] at this
  simpa [intervalIntegral.integral_const_mul, integral_expTwoPiI₂, sum_filter] using this

lemma norm_mean_le (s : Finset α) (c : α → ℂ) (ℓ : α → ι → ℤ) {B : ℝ}
    (h : ∀ u ∈ Submodule.span ℝ (ofInt ℝ '' (F : Set (ι → ℤ))),
      ‖∑ a ∈ s, c a * expTwoPiI₂ (∑ i, ℓ a i * u i)‖ ≤ B) :
    ‖∑ a ∈ s with ∀ f ∈ F, ∑ i, ℓ a i * f i = 0, c a‖ ≤ B := by
  induction F using Finset.cons_induction generalizing s with
  | empty => simpa using h
  | cons f F hf ih =>
    convert ih {a ∈ s | ∑ i, ℓ a i * f i = 0} (fun u hu => norm_constant_le _ _ _ fun t => ?_)
      using 3
    · ext; simp [and_assoc]
    convert h (u + t • ofInt ℝ f) (add_mem (Submodule.span_mono (Set.image_mono (by simp)) hu)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, by simp, rfl⟩))) using 3 with a
    rw [mul_assoc, ← expTwoPiI_add₁₁]; congr 2
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp; ring

lemma norm_wave_add_one_sq_le (x : ℝ) : ‖expTwoPiI₂ x + 1‖ ^ 2 ≤ 4 * exp (-(4 * (x - round x) ^ 2)) := by
  have e : expTwoPiI₂ x = expTwoPiI₂ (x - round x) := by
    conv_lhs => rw [← sub_add_cancel x (round x), expTwoPiI_add₁₁, exponential_int, mul_one]
  have h := abs_sub_round x
  rw [e]; generalize x - round x = y at h
  have h1 := cos_le_one_sub_mul_cos_sq (x := 2 * π * y) (by
    rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [pi_pos])
  have h2 : 2 / π ^ 2 * (2 * π * y) ^ 2 = 8 * y ^ 2 := by field_simp; ring
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [expTwoPiI₂, Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  nlinarith [sin_sq_add_cos_sq (2 * π * y), add_one_le_exp (-(4 * y ^ 2))]

lemma Hull.near {x : ι → ℝ} {n : ℕ} (h : Hull n F x) (hε : 0 ≤ ε)
    (hn : (2 * n + 1 : ℝ) ^ Fintype.card ι < exp (4 * ε ^ 2) ^ n) :
    ∃ Z : ι → ℤ, Seed.Near ε F (x - ofInt ℝ Z) := by
  classical
  by_contra! hZ
  let s := Fintype.piFinset fun _ : ι => range (2 * n + 1)
  let w (a : ι → ℕ) : ℕ := ∏ i, (2 * n).choose (a i)
  let ℓ (a : ι → ℕ) (i : ι) : ℤ := n - a i
  have key := norm_mean_le (F := F) s (fun a => w a * expTwoPiI₂ (-∑ i, ℓ a i * x i)) ℓ
    (B := (4 ^ Fintype.card ι * exp (-(4 * ε ^ 2))) ^ n) fun u hu => by
      obtain ⟨i, hi⟩ : ∃ i, ε < |x i - u i - round (x i - u i)| := by
        by_contra! h
        exact hZ (fun i => round (x i - u i)) ⟨u, hu, fun i => by simpa [sub_right_comm] using h i⟩
      have e : ∑ a ∈ s, w a * expTwoPiI₂ (-∑ i, ℓ a i * x i) * expTwoPiI₂ (∑ i, ℓ a i * u i) =
          ∏ i, (expTwoPiI₂ (x i - u i) + 1) ^ (2 * n) * expTwoPiI₂ (-(n * (x i - u i))) := by
        simp only [add_pow, sum_mul, prod_univ_sum]
        refine sum_congr rfl fun a _ => ?_
        simp only [w, Nat.cast_prod, ← sum_neg_distrib, expTwoPiI_sum₄, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [one_pow, mul_one, mul_comm (_ ^ _), expTwoPiI_pow₂, mul_assoc, mul_assoc, ← expTwoPiI_add₁₁,
          ← expTwoPiI_add₁₁]
        congr 2; simp [ℓ]; ring
      simp only [e, norm_prod, norm_mul, norm_expTwoPiI₉, mul_one, norm_pow, pow_mul]
      rw [prod_pow]
      gcongr
      refine le_trans (b := ∏ i, 4 * exp (-(4 * (x i - u i - round (x i - u i)) ^ 2)))
        (by gcongr; exact norm_wave_add_one_sq_le _) ?_
      rw [prod_mul_distrib, prod_const, card_univ, ← exp_sum, sum_neg_distrib, ← mul_sum]
      gcongr
      refine le_trans ?_ (single_le_sum (fun i _ => sq_nonneg _) (mem_univ i))
      rw [← sq_abs (_ - _)]; gcongr
  rw [sum_congr rfl (g := fun a => (w a : ℂ)) fun a ha => by
    simp only [mem_filter, s, Fintype.mem_piFinset, mem_range] at ha
    rw [h (ℓ a) (fun i => ?_) ha.2]; simp
    have : |ℓ a i| ≤ n := by have := ha.1 i; simp only [ℓ, abs_le]; omega
    exact_mod_cast this, ← Nat.cast_sum, Complex.norm_natCast] at key
  have h1 : ((2 * n).choose n : ℝ) ^ Fintype.card ι ≤
      (4 ^ Fintype.card ι * exp (-(4 * ε ^ 2))) ^ n := by
    refine le_trans ?_ key
    rw [← Nat.cast_pow, Nat.cast_le]
    refine le_trans (by simp [w]) (single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (a := fun _ => n) ?_)
    simp [s, ℓ]; omega
  have h2 : (4 : ℝ) ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  refine lt_irrefl (((4 : ℝ) ^ n) ^ Fintype.card ι) ?_
  calc _ ≤ (2 * n + 1 : ℝ) ^ Fintype.card ι * ((2 * n).choose n : ℝ) ^ Fintype.card ι := by
        rw [← mul_pow]; gcongr
    _ ≤ (2 * n + 1 : ℝ) ^ Fintype.card ι * (4 ^ Fintype.card ι * exp (-(4 * ε ^ 2))) ^ n := by gcongr
    _ < exp (4 * ε ^ 2) ^ n * (4 ^ Fintype.card ι * exp (-(4 * ε ^ 2))) ^ n := by gcongr
    _ = _ := by rw [← mul_pow, mul_left_comm, ← exp_add]; simp [← pow_mul, mul_comm]

theorem Hull.rounds {x : ι → ℝ} (h : Hull (m ^ 7) F x) (hm : 2 ≤ m) (hι : Fintype.card ι ≤ m) :
    Rounds m⁻¹ F x := fun μ => by
  have h6 : 1 ≤ m ^ 6 := one_le_pow₀ (by linarith)
  have h3 : 0 < m ^ 3 := by positivity
  have hn := Nat.ceil_lt_add_one (a := m ^ 6) (by positivity)
  refine Hull.near (n := ⌈m ^ 6⌉₊) ((h.comp (.mulLeft μ)).mono (by nlinarith)) (by positivity) ?_
  calc _ ≤ (exp (3 / 2 * m ^ 3) ^ 2) ^ Fintype.card ι := by
        gcongr
        have : 1 ≤ m ^ 3 := one_le_pow₀ (by linarith)
        nlinarith [add_one_le_exp (3 / 2 * m ^ 3)]
    _ < _ := by
        simp only [← exp_nat_mul, exp_lt_exp]
        calc _ < m * (4 * m ^ 3) := by push_cast; nlinarith
          _ = m ^ 6 * (4 * m⁻¹ ^ 2) := by field_simp
          _ ≤ _ := by gcongr; exact Nat.le_ceil _

theorem Hull.mem_nearSpan [CharZero K] {T : ι → K} (h : Hull ((3 * m) ^ 7) F T) (hm : 1 ≤ m)
    (hι : Fintype.card ι ≤ m) : T ∈ nearSpan K m⁻¹ F := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have key (j) : (fun i => b.repr (T i) j) ∈ nearSpan ℚ m⁻¹ F := by
    have := mem_of_rounds (by positivity) (((h.comp (b.coord j).toAddMonoidHom).comp
      (Rat.castHom ℝ).toAddMonoidHom).rounds (by linarith) (by linarith))
    rwa [show 3 * (3 * m)⁻¹ = m⁻¹ by field_simp] at this
  convert sum_mem (t := univ.biUnion fun i => (b.repr (T i)).support) fun j _ =>
    nearSpan_comp (LinearMap.toSpanSingleton ℚ K (b j)).toAddMonoidHom (key j)
  ext i
  conv_lhs => rw [← b.linearCombination_repr (T i), Finsupp.linearCombination_apply]
  rw [Finset.sum_apply]
  exact Finsupp.sum_of_support_subset _
    (subset_biUnion_of_mem (fun i => (b.repr (T i)).support) (mem_univ i)) _ (by simp)

theorem hull_of_mem_nearSpan {T : ι → K} (h : T ∈ nearSpan K ε F)
    (hε : Fintype.card ι * (H * ε) < 1) : Hull H F T := fun ℓ hℓ hF => by
  induction h using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [mul_add, sum_add_distrib, hx, hy]
  | smul a x _ hx => simp [mul_left_comm _ a, ← mul_sum, hx]
  | mem _ h =>
    obtain ⟨Z, hZ, rfl⟩ := h
    obtain ⟨c, hc⟩ := near_iff.1 hZ
    have e : ∑ i, ℓ i * ∑ f ∈ F, c f * f i = 0 := by
      simp only [mul_sum]; rw [sum_comm]
      refine sum_eq_zero fun f hf => ?_
      have : ∑ i, (ℓ i * f i : ℝ) = 0 := by exact_mod_cast hF f hf
      simp [mul_left_comm _ (c f), ← mul_sum, this]
    have : |∑ i, ℓ i * (Z i - ∑ f ∈ F, c f * f i)| < 1 := by
      refine ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (H * ε) fun i _ => ?_)).trans_lt
        (by simpa using hε)
      rw [abs_mul]
      exact mul_le_mul (hℓ i) (hc i) (abs_nonneg _) ((abs_nonneg _).trans (hℓ i))
    simp only [mul_sub, sum_sub_distrib, e, sub_zero] at this
    have : ∑ i, ℓ i * Z i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simpa using congrArg (Int.cast (R := K)) this

end GaussianFoundations.Cost.Dual
