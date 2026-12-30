-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.LimitFormula

noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {ℓ : ℝ → ℝ → ℝ → ℝ} {ψ : Z → ℝ} {ω : ℝ → ℝ} {a b c c' C : ℝ}

/-- Structure for thin box bounds with fields `smul`, `symm`. See `Boxes.IsEven.thin`. -/
structure IsEven (ℓ : ℝ → ℝ → ℝ → ℝ) : Prop extends IsForm ℓ where
  smul {h c a b : ℝ} : 0 < h → 0 ≤ c → 0 ≤ a → 0 ≤ b → ℓ (h * c) (h * a) (h * b) = h ^ 2 * ℓ c a b
  symm (c a b : ℝ) : ℓ c a b = ℓ c b a

namespace IsEven
variable (F : IsEven ℓ)
include F

theorem thin (T : ∀ b > 0, ℓ 1 1 b ≤ C * b * ω (C * b)) (ha : 0 < a) (l : a ≤ c) (hb : 0 ≤ b) : ℓ c a b ≤ C * a * b * ω (C * b / a) := by
  obtain rfl | p := hb.eq_or_lt
  · simpa using F.le (ha.le.trans l) ha.le hb
  have := F.smul ha zero_le_one zero_le_one (div_pos p ha).le
  rw [mul_one, mul_div_cancel₀ _ ha.ne'] at this
  grw [F.anti ha.le ha.le hb l, this, T _ (div_pos p ha), mul_div_assoc]
  apply le_of_eq; field_simp

theorem thin_lipschitz (hC : 0 < C) (T : ∀ b > 0, ℓ 1 1 b ≤ C * b * ω (C * b)) (L : ∃ C, ∀ h > 0, ω h ≤ C * h) :
    ∃ C, ∀ c a b, 0 ≤ c → 0 ≤ a → 0 ≤ b → ℓ c a b ≤ b * max (a - c) 0 + C * b ^ 2 := by
  obtain ⟨D, L⟩ := L
  refine ⟨C ^ 2 * |D|, fun c a b hc ha hb => ?_⟩
  have : ℓ c c b ≤ C ^ 2 * |D| * b ^ 2 := by
    obtain rfl | p := hc.eq_or_lt
    · exact (F.le hc hc hb).trans (by rw [zero_mul]; positivity)
    obtain rfl | q := hb.eq_or_lt
    · simpa using F.le hc hc hb
    grw [F.thin T p le_rfl hb, L _ (by positivity), ← le_abs_self D]
    apply le_of_eq; field_simp
  obtain l | l := le_total a c
  · simpa [l] using (F.mono hc ha hb l le_rfl).trans this
  · rw [max_eq_left (sub_nonneg.2 l)]; linarith [F.sub_mono hc hc hb l le_rfl]

theorem injective (hC : 0 < C) (T : ∀ b > 0, ℓ 1 1 b ≤ C * b * ω (C * b)) (t : Tendsto ω (𝓝[>] 0) (𝓝 0)) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (e : ∀ a b, 0 ≤ a → 0 ≤ b → ℓ c a b = ℓ c' a b) : c = c' := by
  by_contra n
  wlog l : c < c' generalizing c c'
  · exact this hc' hc (fun a b ha hb => (e a b ha hb).symm) (Ne.symm n) (lt_of_le_of_ne (not_lt.1 l) (Ne.symm n))
  have p := hc.trans_lt l
  obtain ⟨h, small, hh : 0 < h⟩ := ((t.eventually_lt_const (inv_pos.2 hC)).and eventually_mem_nhdsWithin).exists
  have hb := div_pos hh hC
  have step x (hx : 0 ≤ x) : ℓ (x * (c / c')) 1 (h / C) = ℓ x 1 (h / C) := by
    obtain rfl | q := hx.eq_or_lt
    · simp
    refine mul_left_cancel₀ (pow_pos (div_pos p q) 2).ne' ?_
    rw [← F.smul (div_pos p q) (by positivity) zero_le_one hb.le, ← F.smul (div_pos p q) hx zero_le_one hb.le,
      div_mul_cancel₀ _ q.ne', show c' / x * (x * (c / c')) = c by field_simp]
    apply e <;> positivity
  have all (n : ℕ) : ℓ ((c / c') ^ n) 1 (h / C) = ℓ 1 1 (h / C) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, step _ (by positivity), ih]
  have := tendsto_nhds_unique ((((F.comp continuous_id continuous_const continuous_const).tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one p).2 l))).congr all) tendsto_const_nhds
  have T := T _ hb
  rw [← this, id, F.zero zero_le_one hb.le, mul_div_cancel₀ _ hC.ne', one_mul] at T
  exact T.not_gt (mul_lt_mul_of_pos_left small hh)

end IsEven

/-- Conditions for thin box bounds with fields `profile`, `symm`. See `Boxes.Rules.isEven`. -/
structure Symmetric (Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ) (q : Z → ℝ) : Prop where
  profile : IsProfile q
  symm (z : Z) {φ' φ : Z → ℝ} : IsProfile φ' → IsProfile φ → Λ (Z.shift z q) φ' φ = Λ (Z.pullback z q) φ φ'

namespace Rules
variable (R : Rules Λ) (s : Symmetric Λ ψ)
include R s

theorem exchange {σ : Z} (c : ContinuousAt ψ σ) (c' : ContinuousAt ψ σ⁻¹) {h : ℝ} (p : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ell Λ (h * Z.adj ψ σ) (h * b) (h * a) = h ^ 2 * ell Λ (ψ σ) a b := by
  obtain ⟨z, rfl⟩ : ∃ z, Z.exp (σ * z) = h := ⟨σ⁻¹ * Z.real (Real.log h), by simp [Real.exp_log p]⟩
  have ha' := mul_nonneg p.le ha
  have := tendsto_nhds_unique (R.tendsto_small (σ := σ * z) (s.1.shift z) (c.comp_of_eq (f := (· * z⁻¹)) (by fun_prop) (by simp)) 1 ha' hb)
    ((R.tendsto_small (σ := (σ * z)⁻¹) (s.1.pullback z) (continuousAt_const.mul (c'.comp_of_eq (f := (z * ·)) (by fun_prop) (by simp))) (σ * z) hb ha').congr
      fun r => by rw [s.2 z ((Piece.ball ..).ind ha') ((Piece.ball ..).ind hb), mul_comm (volume.real _), inv_mul_cancel, mul_one])
  rw [show Z.pullback z ψ (σ * z)⁻¹ = Z.exp (σ * z) * Z.adj ψ σ by have := Z.exp_pos σ; simp [Flow.pullback, Flow.adj, field]] at this
  simp only [Z.exp_inv, inv_inv, inv_mul_cancel_left₀ p.ne', Flow.shift, mul_inv_cancel_right] at this
  rw [sq, mul_assoc, this, mul_inv_cancel_left₀ p.ne']

theorem isEven (k : ContinuousAt ψ 1) (p : 0 < ψ 1) : IsEven (ell Λ) := by
  have F := R.isForm
  have E {c a b} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) : ell Λ c a b = (c / ψ 1) ^ 2 * ell Λ (ψ 1) (b / c * ψ 1) (a / c * ψ 1) := by
    rw [← R.exchange s k (by simpa) (by positivity) (by positivity) (by positivity)]; congr 1 <;> simp [Flow.adj, field]
  refine ⟨F, fun {h c a b} q hc ha hb => ?_, ?_⟩
  · obtain rfl | hc := hc.eq_or_lt
    · rw [mul_zero, F.zero (by positivity) (by positivity), F.zero ha hb]; ring
    rw [E (by positivity) (by positivity) (by positivity), E hc ha hb]; simp only [mul_div_mul_left _ _ q.ne']; ring
  suffices ∀ c a b, 0 ≤ c → 0 ≤ a → 0 ≤ b → ell Λ c a b = ell Λ c b a from fun c a b => by rw [F.clamp, F.clamp c b]; apply this <;> simp
  intro c a b hc ha hb
  obtain rfl | q := hc.eq_or_lt
  · rw [F.zero ha hb, F.zero hb ha, mul_comm]
  rw [E q ha hb, E p (by positivity) (by positivity), E q hb ha]; simp [p.ne']

theorem adj_eq (F : IsEven (ell Λ)) (hC : 0 < C) (T : ∀ b > 0, ell Λ 1 1 b ≤ C * b * ω (C * b)) (t : Tendsto ω (𝓝[>] 0) (𝓝 0))
    {σ : Z} (c : ContinuousAt ψ σ) (c' : ContinuousAt ψ σ⁻¹) : Z.adj ψ σ = ψ σ :=
  F.injective hC T t (s.1.adj.1 σ) (s.1.1 σ) fun a b ha hb => by simpa [F.symm _ b a] using R.exchange s c c' one_pos hb ha

end Rules

theorem integral_exp_mul (e : Z.adj ψ = ψ) : ∫ σ, Z.exp σ * ψ σ = ∫ σ, ψ σ := by
  conv_rhs => rw [← e, ← integral_inv_eq_self]
  simp [Flow.adj]

end GaussianFoundations.Boxes
