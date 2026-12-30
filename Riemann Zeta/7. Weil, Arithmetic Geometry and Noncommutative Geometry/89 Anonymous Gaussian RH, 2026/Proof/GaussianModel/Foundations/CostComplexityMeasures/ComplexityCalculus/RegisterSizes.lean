-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.ThreeShears

noncomputable section
namespace GaussianFoundations.Cost
open Filter Topology
open Fintype (card)
open Real (log exp)

lemma IsBuiltFromBoundedLadders.mono {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    {Z : Arr A B A' B' ℤ} {ρ ρ' x y : ℝ} (h : IsBuiltFromBoundedLadders ρ ρ' x Z) (hx : x ≤ y) : IsBuiltFromBoundedLadders ρ ρ' y Z :=
  let ⟨C', h⟩ := h
  ⟨C', fun C δ hδ => (h C δ hδ).mono fun _ ⟨n, a, b, F, c, d, e⟩ =>
    ⟨n, a, b, F, c, d, fun f hf => (e f hf).mono le_rfl (by gcongr)⟩⟩

/-- Predicate for register sizes used in `Cost.SwapLe.le`, `Cost.swapLe_talk`. -/
def SwapLe (ρ x : ℝ) : Prop := IsBuiltFromBoundedLadders ρ ρ (2 * log 2 + x) (swapArray Bool)

lemma swapLe_talk {ρ : ℝ} (hρ : 0 < ρ) : SwapLe ρ (3 * ρ) :=
  (le_swap ℚ .plain _ 1 ρ Bool hρ).isBuiltFromBoundedLadders_of_hasComplexityLe.mono (by simp; nlinarith [log_two_le])

lemma SwapLe.le {K : Type} [Field K] (Q : Base) (v : AbsoluteValue K ℝ) {τ ρ x : ℝ}
    (h : SwapLe (ρ / τ) x) (hτ : τ ∈ Set.Ioc 0 1) (m : ℕ) :
    OLe Q v τ ρ ρ (τ * m * x) fun _ => intCastMatrix₃ K (swapArray (Fin m → Bool)) :=
  ((IsBuiltFromBoundedLadders.le h hτ).power m).le (fun _ => by simp; linarith) fun _ => power_swap _ _

lemma exists_talk (h : SwapArrayLowerBound) : ∃ C ≥ (1 : ℝ), ∀ ρ₀ > (0 : ℝ), ∃ ρ ∈ Set.Ioo 0 ρ₀, ∃ e > 0,
    (∀ x, SwapLe ρ x → e ≤ x) ∧ ∀ t ≥ 1, SwapLe (t * ρ) (C * t ^ 2 * e) := by
  let L (ρ c : ℝ) := ∀ x, SwapLe ρ x → c * ρ ^ 2 ≤ x
  have up {ρ c} (h : ¬L ρ c) : SwapLe ρ (c * ρ ^ 2) := by
    simp only [L] at h; push Not at h
    obtain ⟨x, a, b⟩ := h
    exact IsBuiltFromBoundedLadders.mono a (by linarith)
  have bd {ρ c} (hρ : 0 < ρ) (h : L ρ c) : c * ρ ≤ 3 := by nlinarith [h _ (swapLe_talk hρ)]
  by_cases hM : ∃ M, ∀ ρ > 0, ¬L ρ M
  · obtain ⟨M, hM⟩ := hM
    obtain ⟨c, hc, h⟩ := h
    refine ⟨max 1 (M / c), by simp, fun ρ₀ h0 => ?_⟩
    obtain ⟨ρ, ⟨hρ, h1⟩, h⟩ := h ρ₀ h0
    refine ⟨ρ, ⟨hρ, h1⟩, _, by positivity, h, fun t ht => IsBuiltFromBoundedLadders.mono (up (hM _ (by positivity))) ?_⟩
    calc _ = 2 * log 2 + M / c * t ^ 2 * (c * ρ ^ 2) := by field_simp
      _ ≤ _ := by gcongr; simp
  push Not at hM
  refine ⟨2, by simp, fun ρ₀ h0 => ?_⟩
  obtain ⟨ρ₁, h1, l1⟩ := hM (8 / ρ₀)
  let s := {c | 0 < c ∧ ∃ ρ ≥ ρ₁, L ρ c}
  have m1 : 8 / ρ₀ ∈ s := ⟨by positivity, ρ₁, le_rfl, l1⟩
  have b : BddAbove s := ⟨3 / ρ₁, fun c ⟨hc, ρ, a, b⟩ =>
    (le_div_iff₀ h1).2 (by nlinarith [bd (h1.trans_le a) b])⟩
  have s1 := le_csSup b m1
  obtain ⟨c, ⟨hc, ρ, a, l⟩, s2⟩ := exists_lt_of_lt_csSup ⟨_, m1⟩ (half_lt_self (m1.1.trans_le s1))
  have hρ := h1.trans_le a
  refine ⟨ρ, ⟨hρ, ?_⟩, _, by positivity, l, fun t ht => IsBuiltFromBoundedLadders.mono (up (c := 2 * c) fun h => ?_)
    (by linarith)⟩
  · rw [div_le_iff₀ h0] at s1; nlinarith [bd hρ l]
  · linarith [le_csSup b (show 2 * c ∈ s from ⟨by positivity, _, by nlinarith, h⟩)]

/-- Structure for register sizes with fields including `ρ`, `q`, `ρ_pos`, `tendsto`. See `Cost.exists_sizes`. -/
structure Sizes where
  /-- Field of `Sizes` used by `Cost.Sizes.talk`, `Cost.Sizes.Within`. -/
  ρ : ℕ → ℝ
  /-- Field of `Sizes` used by `Cost.Sizes.bits`. -/
  q : ℕ → ℕ
  ρ_pos (i) : 0 < ρ i
  tendsto : Tendsto ρ atTop (𝓝 0)
  q_pos (i) : 0 < q i
  upper (i) : ∀ t ≥ 1, SwapLe (t * ρ i) (t ^ 2 / (4 ^ i * q i))
  lower : ∃ n : ℕ, ∃ δ > 0, ∀ᶠ i in atTop, ¬Rough (ρ i) 0 (2 * n * (4 ^ i * q i * log 2) + δ)
    (mergeArray (Fin (4 ^ i * q i) → Bool) n)

theorem exists_sizes (h1 : SwapArrayLowerBound) (h2 : FreeMerging) (h3 : Batches) : Nonempty Sizes := by
  obtain ⟨C, hC, h⟩ := exists_talk h1
  obtain ⟨u, hu, eu⟩ : ∃ u > (0 : ℝ), 20000 * C ^ 2 * u = 1 := ⟨(20000 * C ^ 2)⁻¹, by positivity, by field_simp⟩
  choose ρ hρ e he lo up using fun i : ℕ => h (u / 3 / 4 ^ i) (by positivity)
  have ρ0 i := (hρ i).1
  have t0 : Tendsto ρ atTop (𝓝 0) := squeeze_zero (fun i => (ρ0 i).le) (fun i => (hρ i).2.le)
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by simp)))
  have (i : ℕ) : ∃ q : ℕ, 0 < q ∧ u ≤ 4 ^ i * q * e i ∧ 4 ^ i * q * e i ≤ 2 * u := by
    have := he i
    have p : 0 < u / (4 ^ i * e i) := by positivity
    have a := (div_le_iff₀ (by positivity)).1 (Nat.le_ceil (u / (4 ^ i * e i)))
    have b := (lt_div_iff₀ (by positivity)).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one p.le))
    have c := (lt_div_iff₀ (by positivity)).1 (hρ i).2
    have d := mul_le_mul_of_nonneg_left (lo i _ (swapLe_talk (ρ0 i))) (show (0 : ℝ) ≤ 4 ^ i by positivity)
    exact ⟨_, Nat.ceil_pos.2 p, by linarith, by linarith⟩
  choose q q0 q1 q2 using this
  refine ⟨fun i => 2 * (4 * (9 * ρ i)), q, fun i => by linarith [ρ0 i],
    by simpa using ((t0.const_mul 9).const_mul 4).const_mul 2, q0, fun i t ht => ?_, ?_⟩
  · have := q0 i
    rw [show t * (2 * (4 * (9 * ρ i))) = 72 * t * ρ i by ring]
    refine IsBuiltFromBoundedLadders.mono (up i _ (by linarith)) (add_le_add le_rfl ((le_div_iff₀ (by positivity)).2 ?_))
    have : 72 ^ 2 * C * (4 ^ i * q i * e i) ≤ 1 := by
      nlinarith [q2 i, mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) hu.le]
    nlinarith [sq_nonneg t]
  obtain ⟨n, n0, hn⟩ : ∃ n : ℕ, 0 < n ∧ (1 + log (n + 1)) / n ≤ u / 12 := by
    have a := ((tendsto_inv_atTop_zero.add (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
      |>.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))).comp tendsto_natCast_atTop_atTop)
    obtain ⟨n, b, c⟩ := ((eventually_gt_atTop 0).and
      (a.eventually_le_const (u := u / 12) (by simpa))).exists
    exact ⟨n, b, by simpa [add_div] using c⟩
  obtain ⟨δ, hδ, h2⟩ := h2 n 1 one_pos
  refine ⟨n, δ / 2, by positivity, ?_⟩
  filter_upwards [t0.eventually_lt_const (u := δ / 9) (by positivity),
    t0.eventually_lt_const (u := u / 100) (by positivity)] with i r1 r2 h
  have r0 := ρ0 i
  have q0 := q0 i
  have h := h3 _ _ _ _ _ _ _ (2 * n * log (card (Fin (4 ^ i * q i) → Bool)) + δ) (by positivity)
    (by simp; linarith) (by simpa) h
  have s := SwapLe.le .plain (zero ℚ) (τ := 1) (by rw [div_one]; exact up i 9 (by simp)) (by simp)
    (4 ^ i * q i)
  have h := le_row (Q := .plain) (v := zero ℚ) (μ := 18 * C * u) n0 r0.le fun r hr =>
    h2 (9 * ρ i) ⟨by positivity, by linarith⟩ _ r _ hr h
      ((HasComplexityLe.isBuiltFromBoundedLadders_of_hasComplexityLe s).mono (by push_cast; nlinarith [q2 i]))
  have l0 := Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by simp)
  have h := three_shears (Matrix.ext fun _ _ => by simp [Matrix.mul_apply, swapArray, Matrix.one_apply])
    r0.le (by positivity) h
  have h : SwapLe (ρ i) (3 / 4 * e i) := HasComplexityLe.isBuiltFromBoundedLadders_of_hasComplexityLe <| HasComplexityLe.le_of_le_power (m := 4 ^ i * q i)
    (HasComplexityLe.le h (fun _ => by simp; nlinarith [q1 i]) fun _ => (power_swap _ _).symm) (by positivity)
    (le_swap ℚ .plain _ 1 _ Bool one_pos)
  linarith [lo i _ h, he i]

end GaussianFoundations.Cost
