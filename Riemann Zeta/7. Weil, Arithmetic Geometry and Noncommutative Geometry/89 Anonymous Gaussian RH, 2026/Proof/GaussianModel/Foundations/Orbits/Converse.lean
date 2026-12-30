-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Orbits.WeilInequality

noncomputable section
namespace GaussianFoundations
open Filter Topology Finset MeasureTheory
variable {Z : Flow} {Γ Γ' : Type*} {τ : Γ → Z} {f : Z → ℝ} {m : ℝ} {π : Primes Z}

/-- Construction for converse used in `Orbits.exists_finset_primes`, `Primes.Riemann`. -/
def Primes.error (π : Primes Z) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' p, Z.pos (π.cls p) * g (Z.pos (π.cls p) - t) - Real.exp t * ∫ u, Real.exp u * g u

/-- Predicate for converse used in `Orbits.Crossings.good`, `Orbits.Crossings.sparse_rest`. -/
def Primes.Riemann (π : Primes Z) : Prop := ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → 0 ≤ g →
  (∃ C, ∀ᶠ t in atTop, π.error g t ≤ C * Real.exp (t / 2)) → ∃ C, ∀ᶠ T in atTop, -(C * Real.exp (T / 2)) ≤ ∫ t in T..T + 1, π.error g t

namespace Orbits

theorem Sparse.of_rel {ℓ : Γ → ℝ} {ℓ' : Γ' → ℝ} {T : Set Γ'} (h : Sparse ℓ' T) (R : Γ → Γ' → Prop) (le : ∀ {a b}, R a b → ℓ' b ≤ ℓ a)
    (inj : ∀ {a a' b}, R a b → R a' b → a = a') : Sparse ℓ {a | ∃ b ∈ T, R a b} := h.imp fun C h L L₀ s hs l => by
  choose b m r using fun a : s => hs a.2
  have i : b.Injective := fun a a' e => Subtype.ext (inj (r a) (e ▸ r a'))
  simpa using h L L₀ (univ.map ⟨b, i⟩) (forall_mem_map.2 fun a _ => m a) (forall_mem_map.2 fun a _ => (le (r a)).trans (l a a.2))

/-- `max (2 - |t|) 0`, as used in `Orbits.integral_eq_smooth`, `Orbits.tentFunction_nonneg₂`. -/
def tentFunction₄ (t : ℝ) : ℝ := max (2 - |t|) 0

@[fun_prop] theorem continuous_tentFunction₂ : Continuous tentFunction₄ := by unfold tentFunction₄; fun_prop
theorem tentFunction_nonneg₂ (t) : 0 ≤ tentFunction₄ t := le_max_right ..
theorem tent_ne_zero_iff_abs_lt_two {t} : tentFunction₄ t ≠ 0 ↔ |t| < 2 := by simp [tentFunction₄]
theorem hasCompactSupport_tentFunction : HasCompactSupport tentFunction₄ := .of_support_subset_isCompact isCompact_Icc fun _ h => abs_le.1 (tent_ne_zero_iff_abs_lt_two.1 h).le

theorem integrable_mul_tentFunction {F : Z → ℝ} (c : Continuous F) (t) : Integrable fun z => F z * tentFunction₄ (Z.pos z - t) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) <| .of_support_subset_isCompact (Z.isCompact_preimage_pos (isCompact_closedBall t 2))
    fun _ h => (tent_ne_zero_iff_abs_lt_two.1 (right_ne_zero_of_mul h)).le

theorem integral_exp_mul_tent_sub (a t : ℝ) : ∫ s, Real.exp (s / a) * tentFunction₄ (s - t) = Real.exp (t / a) * ∫ s, Real.exp (s / a) * tentFunction₄ s := by
  rw [← integral_add_left_eq_self _ t, ← integral_const_mul]; simp [add_div, Real.exp_add, mul_assoc]

theorem integral_exp_pos_mul_tent_sub (a t : ℝ) : ∫ z, Real.exp (Z.pos z / a) * tentFunction₄ (Z.pos z - t) = Real.exp (t / a) * ∫ s, Real.exp (s / a) * tentFunction₄ s := by
  rw [← integral_exp_mul_tent_sub, ← Z.measurePreserving_pos.map_eq, integral_map (by fun_prop) (by fun_prop)]

/-- `∫ u, f u * tentFunction₄ (t - Z.pos u)`, as used in `Orbits.integral_eq_smooth`, `Orbits.Crossings.compact_smooth`. -/
def smooth (f : Z → ℝ) (t : ℝ) : ℝ := ∫ u, f u * tentFunction₄ (t - Z.pos u)

theorem integral_eq_smooth (a : Z) (t) : ∫ z, f (a * z⁻¹) * tentFunction₄ (Z.pos z - t) = smooth f (Z.pos a - t) := by
  rw [smooth, ← integral_div_left_eq_self (fun u => f u * tentFunction₄ (Z.pos a - t - Z.pos u)) volume a]; simp [← div_eq_mul_inv]

theorem exists_finset_primes {g : ℝ → ℝ} (k : HasCompactSupport g) (T : ℝ) : ∃ s : Finset π.P, ∀ t ≤ T,
    π.error g t = ∑ p ∈ s, Z.pos (π.cls p) * g (Z.pos (π.cls p) - t) - Real.exp t * ∫ u, Real.exp u * g u := by
  obtain ⟨b, h⟩ := IsCompact.bddAbove k
  refine ⟨(eventually_cofinite.1 (π.tendsto_pos.eventually_gt_atTop (T + b))).toFinset, fun t l => ?_⟩
  rw [Primes.error, tsum_eq_sum fun p n => ?_]
  rw [image_eq_zero_of_notMem_tsupport (f := g) fun m => n (by simp; linarith [h m]), mul_zero]

namespace Crossings
variable (h : Crossings τ f m)
include h

theorem compact_pair : HasCompactSupport fun p : ℝ × Z => f p.2 * tentFunction₄ (p.1 - Z.pos p.2) :=
  .of_support_subset_isCompact ((IsCompact.prod hasCompactSupport_tentFunction h.compact).image (f := fun p => (p.1 + Z.pos p.2, p.2)) (by fun_prop)) fun p n =>
    ⟨(_, _), ⟨subset_tsupport tentFunction₄ (right_ne_zero_of_mul n), subset_tsupport f (left_ne_zero_of_mul n)⟩, by simp⟩

theorem compact_smooth : HasCompactSupport (smooth f) := .intro (IsCompact.image h.compact_pair continuous_fst) fun t k =>
  integral_eq_zero_of_ae <| .of_forall fun u => by_contra fun n => k ⟨(t, u), subset_tsupport _ n, rfl⟩

theorem continuous_smooth : Continuous (smooth f) := continuousOn_univ.1 <| continuousOn_integral_of_compact_support h.compact
  (Continuous.continuousOn (by have := h.continuous; fun_prop)) fun _ _ _ h => by simp [image_eq_zero_of_notMem_tsupport h]

theorem integral_smooth : ∫ t, Real.exp t * smooth f t = (∫ u, Z.exp u * f u) * ∫ t, Real.exp t * tentFunction₄ t := by
  have := h.continuous
  simp only [smooth, ← integral_const_mul (Real.exp _)]
  rw [integral_integral_swap (f := fun t u => Real.exp t * (f u * tentFunction₄ (t - Z.pos u)))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (h.compact_pair.mono fun _ => right_ne_zero_of_mul)), ← integral_mul_const]
  congr 1; ext u
  have := integral_exp_mul_tent_sub 1 (Z.pos u)
  simp only [div_one] at this
  simp only [mul_left_comm _ (f u), integral_const_mul, this, Flow.exp, mul_assoc]

theorem sparse_rest (e : ∫ u, Z.exp u * f u = m) (rh : π.Riemann) {U : Set Γ} (one : ∀ γ ∈ U, 1 ≤ Z.pos (τ γ))
    (le : ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ (s : Finset Γ) (r : Finset π.P), ↑s ⊆ U →
      ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ * z⁻¹) + ∑ p ∈ r, Z.pos (π.cls p) * f (π.cls p * z⁻¹) ≤ m * Z.exp z + C * √(Z.exp z)) :
    Sparse (Z.pos <| τ ·) U := by
  have c := h.continuous
  have cg := h.continuous_smooth
  obtain ⟨C, upper⟩ : ∃ C, ∀ᶠ t in atTop, ∀ s : Finset Γ, ↑s ⊆ U →
      ∑ γ ∈ s, Z.pos (τ γ) * smooth f (Z.pos (τ γ) - t) + π.error (smooth f) t ≤ C * Real.exp (t / 2) := by
    obtain ⟨C, le⟩ := le
    obtain ⟨a, le⟩ := eventually_atTop.1 (eventually_comap.1 le)
    refine ⟨C * ∫ s, Real.exp (s / 2) * tentFunction₄ s, (eventually_ge_atTop (a + 2)).mono fun t l s hs => ?_⟩
    obtain ⟨r, k⟩ := exists_finset_primes (π := π) h.compact_smooth t
    have := integral_mono (integrable_mul_tentFunction (F := fun z => ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ * z⁻¹) + ∑ p ∈ r, Z.pos (π.cls p) * f (π.cls p * z⁻¹))
      (by fun_prop) t) (integrable_mul_tentFunction (F := fun z => m * Real.exp (Z.pos z / 1) + C * Real.exp (Z.pos z / 2)) (by fun_prop) t) fun z => by
        obtain o | n := eq_or_ne (tentFunction₄ (Z.pos z - t)) 0
        · simp [o]
        refine mul_le_mul_of_nonneg_right ?_ (tentFunction_nonneg₂ _)
        rw [div_one, Real.exp_half]; exact le _ (by linarith [(abs_lt.1 (tent_ne_zero_iff_abs_lt_two.1 n)).1]) z rfl s r hs
    simp only [add_mul] at this
    rw [integral_add (integrable_mul_tentFunction (by fun_prop) t) (integrable_mul_tentFunction (by fun_prop) t),
      integral_add (integrable_mul_tentFunction (by fun_prop) t) (integrable_mul_tentFunction (by fun_prop) t)] at this
    simp only [sum_mul] at this
    rw [integral_finsetSum _ fun _ _ => integrable_mul_tentFunction (by fun_prop) t, integral_finsetSum _ fun _ _ => integrable_mul_tentFunction (by fun_prop) t] at this
    simp only [mul_assoc, integral_const_mul, integral_eq_smooth, integral_exp_pos_mul_tent_sub] at this
    simp only [div_one] at this
    rw [k t le_rfl, h.integral_smooth, e]; linarith
  obtain ⟨D, lower⟩ := rh _ cg h.compact_smooth (fun t => integral_nonneg fun u => mul_nonneg (h.nonneg u) (tentFunction_nonneg₂ _))
    ⟨C, upper.mono fun t k => by simpa using k ∅⟩
  obtain ⟨b, b₀, low⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_forall_le' (a := 0) cg.continuousOn fun t m =>
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) h.compact.mul_right
      (fun u => mul_nonneg (h.nonneg u) (tentFunction_nonneg₂ _)) (mul_ne_zero h.one.ne' (tent_ne_zero_iff_abs_lt_two.2 (by simpa using (abs_le.2 m).trans_lt one_lt_two)))
  have half : (0 : ℝ) < 2⁻¹ := by simp
  refine (card_of_sum (S := U) half <| sum_windows half h.sum_short ⟨(|C| * Real.exp (1 / 2) + D) / b, ?_⟩).imp fun C k L L₀ s hs l => by
    simpa only [inv_mul_eq_div] using k L L₀ s hs fun γ m => ⟨one γ (hs m), l γ m⟩
  filter_upwards [eventually_forall_ge_atTop.2 upper, lower] with T upper lower s hs l
  obtain ⟨r, k⟩ := exists_finset_primes (π := π) h.compact_smooth (T + 1)
  have := lower.trans <| intervalIntegral.integral_mono_on (g := fun _ => |C| * Real.exp ((T + 1) / 2) - ∑ γ ∈ s, Z.pos (τ γ) * b) (by simp)
    (ContinuousOn.intervalIntegrable_of_Icc (by simp) (.congr (by fun_prop) fun t m => k t m.2)) intervalIntegrable_const fun t m => by
      refine (le_sub_iff_add_le'.2 (upper t m.1 s hs)).trans ?_
      gcongr with γ n
      exacts [le_abs_self C, m.2, (h.pos γ).le, low _ ⟨by linarith [(l γ n).1, m.2], by linarith [(l γ n).2, m.1]⟩]
  rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul, ← sum_mul, add_div, Real.exp_add] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ b₀, inv_mul_eq_div]; linarith

end Crossings

variable (τ) in
/-- Predicate for converse used in `Orbits.Crossings.good`, `Curve.good_primes`. -/
def Good (p : π.P) (γ : Γ) : Prop := 1 < Z.pos (τ γ) ∧ τ γ = π.cls p ∧ ∀ γ', 1 < Z.pos (τ γ') → π.cls p ∈ Subgroup.zpowers (τ γ') → γ' = γ

theorem exists_pow {a b : Z} (p : 0 < Z.pos a) (q : 0 < Z.pos b) (m : a ∈ Subgroup.zpowers b) : ∃ k : ℕ, a = b ^ k := by
  obtain ⟨k, rfl⟩ := m
  lift k to ℕ using le_of_lt (by simpa [q] using p)
  exact ⟨k, by simp⟩

theorem Crossings.good (h : Crossings τ f m) (e : ∫ u, Z.exp u * f u = m) (rh : π.Riemann) (i : π.Independent)
    (on : ∀ᶠ p in cofinite, ∃ γ, 1 < Z.pos (τ γ) ∧ ∃ k : ℕ, π.cls p = τ γ ^ k) :
    Sparse (Z.pos <| π.cls ·) {p | ¬∃ γ, Good τ p γ} ∧ Sparse (Z.pos <| τ ·) {γ | 1 < Z.pos (τ γ) ∧ ¬∃ p : π.P, Good τ p γ} := by
  classical
  have exc := h.sparse i on
  let N p := ∃ γ, 1 < Z.pos (τ γ) ∧ τ γ = π.cls p
  choose γ one eq using fun p : Subtype N => p.2
  have inj : γ.Injective := fun p q a => Subtype.ext (i p q 1 1 one_pos (by rw [← eq, a, eq]))
  have rest : Sparse (Z.pos <| τ ·) {x | 1 < Z.pos (τ x) ∧ x ∉ Set.range γ} := h.sparse_rest e rh (fun _ m => m.1.le) <| by
    obtain ⟨C, a⟩ := h.sum_le
    obtain ⟨D, b⟩ := exc.sum_le h.continuous h.compact h.nonneg
    refine ⟨C + D, ?_⟩
    filter_upwards [a, b] with z a b s r hs
    specialize a (s ∪ (r.subtype N).map ⟨γ, inj⟩)
    rw [sum_union (disjoint_right.2 <| forall_mem_map.2 fun p _ m => (hs m).2 ⟨p, rfl⟩), sum_map] at a
    simp only [Function.Embedding.coeFn_mk, eq] at a
    rw [sum_subtype_eq_sum_filter fun p => Z.pos (π.cls p) * f (π.cls p * z⁻¹)] at a
    rw [← sum_filter_add_sum_filter_not r N]
    linarith [b (r.filter (¬N ·)) fun _ m => (mem_filter.1 m).2]
  have bad : Sparse (Z.pos <| π.cls ·) {p | ¬∃ γ, Good τ p γ} := by
    refine (exc.union (rest.of_rel (fun p x => ∃ k : ℕ, π.cls p = τ x ^ k) ?_ fun ⟨_, a⟩ ⟨_, b⟩ => eq_of_powers i a b)).mono fun p n => ?_
    · rintro p x ⟨_ | k, e⟩
      · simpa [e] using π.pos_pos p
      · simp [e, h.pos x]
    refine imp_iff_not_or.1 fun m => by_contra fun no => n ⟨γ ⟨p, m⟩, one _, eq _, fun x l z => ?_⟩
    obtain ⟨k, z⟩ := exists_pow (π.pos_pos p) (h.pos x) z
    obtain ⟨q, rfl⟩ : x ∈ Set.range γ := by_contra fun r => no ⟨x, ⟨l, r⟩, k, z⟩
    exact congrArg γ (Subtype.ext (eq_of_powers i (k := 1) (by simp [eq]) z))
  refine ⟨bad, (rest.union (bad.of_rel (fun x p => ∃ m, x = γ ⟨p, m⟩) (fun ⟨_, e⟩ => by simp [e, eq]) fun ⟨_, a⟩ ⟨_, b⟩ => a.trans b.symm)).mono ?_⟩
  intro x ⟨l, n⟩
  obtain ⟨p, rfl⟩ | r := em (x ∈ Set.range γ)
  · exact .inr ⟨p, fun ⟨y, g⟩ => n ⟨p, g.2.2 _ l (by simp [eq]) ▸ g⟩, p.2, rfl⟩
  · exact .inl ⟨l, r⟩

end GaussianFoundations.Orbits
