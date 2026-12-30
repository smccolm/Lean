import GaussianModel.Foundations.Hecke.LFunctions.Growth
import GaussianModel.Foundations.Hecke.LFunctions.Perron

noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Complex Filter HeckeCharacters₂ Finset
open scoped Classical

theorem norm_sum_primes_le_of_riemannHypothesis (ε : ℝ) (pos : 0 < ε) : ∃ C : ℝ, ∀ {K : Type} [Field K] [NumberField K] {ψ : Hecke K}, ψ.RiemannHypothesisForCharacter →
    (∀ s, ψ.IsPower s → s = 0) → ∀ x : ℕ, ‖∑ p ∈ Nat.primesLE x, Real.log p * ψ.coeff p - if ψ.IsPower 0 then (x : ℂ) else 0‖ ≤
      C * ψ.logCond 0 * (x : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨δ, p, l, u⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 3 * δ ≤ ε :=
    ⟨min (1 / 2) (ε / 3), by positivity, min_le_left .., by linarith [min_le_right (1 / 2) (ε / 3)]⟩
  obtain ⟨A, A₀, P⟩ := perron p l
  obtain ⟨B, B₀, D⟩ := logDeriv_le p l
  refine ⟨A * B * 2 ^ (1 / 2 + ε) + 1 + 4 / ε, fun {K _ _ ψ} rh pw x => ?_⟩
  have o := ψ.half_le_logCond 0
  have : 0 < ψ.logCond 0 := by linarith
  obtain rfl | hx := x.eq_zero_or_pos
  · exact le_trans (b := 0) (by simp) (by positivity)
  have x1 : (1 : ℝ) ≤ x := mod_cast hx
  obtain ⟨m, τ, E, h, D⟩ := D rh
  have z : m = 0 ∨ m = 1 ∧ τ = 0 :=
    (Nat.le_one_iff_eq_zero_or_eq_one.1 h.le).imp_right fun e => ⟨e, by simpa using pw _ (h.power (by omega))⟩
  have a : _ ≤ A * (B * ψ.logCond 0 * (2 * x : ℝ) ^ (1 / 2 + ε)) := (P (c := ψ.mangoldt) (m := m) (by simp [mangoldt])
    (ψ.summable_mangoldt (by simp)) ⟨by linarith, by linarith⟩
    ((h.mild.deriv.1.differentiableOn.div h.mild.1.differentiableOn fun s k => h.riemannHypothesis_iff_ne_zero.1 rh s (by linarith [k.1])).neg.sub_const _) D
    (fun s e => by
      have : s - 1 ≠ 0 := ne_zero_of_re_pos (by simp [e])
      change _ = _ + (-logDeriv E s - m)
      rw [h.logDeriv_eq (by linarith)]
      obtain rfl | ⟨rfl, rfl⟩ := z <;> simp
      field_simp; ring) x hx).trans <| by
        gcongr A * (_ * ?_)
        exact (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)).trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have b : ‖(m / 2 : ℂ)‖ ≤ ψ.logCond 0 * (x : ℝ) ^ (1 / 2 + ε) :=
    le_trans (by simp; linarith [Nat.cast_le_one (α := ℝ).2 h.le]) (le_mul_of_one_le_right this.le (Real.one_le_rpow x1 (by positivity)))
  have c : _ ≤ 2 / ε * (2 * ψ.logCond 0) * (x : ℝ) ^ (1 / 2 + ε) := (ψ.rest_le pos x).trans <| by
    gcongr; linarith [ψ.finrank_le 0, Real.log_natCast_nonneg ψ.level]
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_sub_le_of_le (norm_add_le_of_le a b) ((norm_sum_le ..).trans c)).trans_eq ?_)
  · rw [show (if ψ.IsPower 0 then (x : ℂ) else 0) = m * x by obtain e | e := z <;> simp [h.isPower_iff, e]]
    simp only [Pi.sub_apply, sum_sub_distrib, mangoldt, primed, Nat.primesLE_eq_filter_Icc_one, sum_filter]; ring
  · rw [Real.mul_rpow (by simp) (by simp)]; ring

theorem abel {a : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} (anti : Antitone w) (pos : 0 ≤ w) {x : ℕ} (h : ∀ y ≤ x, ‖∑ n ∈ Icc 1 y, a n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 x, w n * a n‖ ≤ w 0 * B := by
  suffices ‖∑ n ∈ Icc 1 x, w n * a n - w x * ∑ n ∈ Icc 1 x, a n‖ ≤ (w 0 - w x) * B by
    simpa [sub_mul] using norm_add_le_of_le this (norm_mul_le_of_le (Complex.norm_of_nonneg (pos x)).le (h x le_rfl))
  induction x with
  | zero => simp
  | succ x ih =>
    refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le (ih fun y l => h y (by omega))
      (norm_mul_le_of_le (Complex.norm_of_nonneg (sub_nonneg.2 (anti x.le_succ))).le (h x x.le_succ))).trans_eq (by ring))
    simp only [sum_Icc_succ_top (Nat.le_add_left 1 x)]; push_cast; ring

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

theorem sum_maximal {x : ℝ} (h : 0 ≤ x) : ‖∑ᶠ (𝔭 : Ideal (𝓞 K)) (_ : 𝔭.IsMaximal ∧ 𝔭.absNorm ≤ x), ψ.χ 𝔭 -
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, ψ.coeff p‖ ≤ √x * Module.finrank ℚ K := by
  let T := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊).toFinset.filter (·.IsMaximal)
  have mem {𝔭} : 𝔭 ∈ T ↔ 𝔭.IsMaximal ∧ 𝔭.absNorm ≤ x := by simp [T, Nat.le_floor_iff h, and_comm]
  have e : ∑ p ∈ Nat.primesLE ⌊x⌋₊, ψ.coeff p = ∑ 𝔭 ∈ T with 𝔭.absNorm.Prime, ψ.χ 𝔭 := by
    refine .trans (sum_congr rfl fun p k => sum_congr (Finset.ext fun 𝔭 => ?_) fun _ _ => rfl)
      (sum_fiberwise_of_maps_to (g := Ideal.absNorm) (by simp +contextual [T, Nat.mem_primesLE]) _)
    simp only [mem_ofNorm, mem_filter, iff_and_self, mem, Nat.mem_primesLE, Nat.le_floor_iff h] at k ⊢
    rintro rfl
    exact ⟨⟨(Ideal.isPrime_of_irreducible_absNorm k.2).isMaximal (mt Ideal.absNorm_eq_zero_iff.2 k.2.ne_zero), k.1⟩, k.2⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ fun _ => mem.symm, e, ← sum_filter_add_sum_filter_not T (·.absNorm.Prime), add_sub_cancel_left]
  refine (norm_sum_le_of_le _ fun 𝔭 _ => ψ.norm_le 𝔭).trans ?_
  grw [← Nat.floor_le x.sqrt_nonneg, sum_const, nsmul_one, ← Nat.cast_mul, Nat.cast_le]
  rw [mul_comm]
  refine (card_le_mul_card_image_of_maps_to (f := fun 𝔭 : Ideal (𝓞 K) => 𝔭.absNorm.minFac) (t := Icc 1 ⌊√x⌋₊) (fun 𝔭 k => ?_)
    (Module.finrank ℚ K) fun p _ => ?_).trans (by simp)
  · rw [mem_filter, mem] at k
    have := k.1.1
    have := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (NeZero.ne 𝔭))) k.2
    exact mem_Icc.2 ⟨Nat.minFac_pos _, Nat.le_floor (Real.le_sqrt_of_sq_le (le_trans (mod_cast this) k.1.2))⟩
  obtain ⟨S, sub, e⟩ := subset_set_image_iff.1 (show (↑{𝔭 ∈ {𝔭 ∈ T | ¬𝔭.absNorm.Prime} | 𝔭.absNorm.minFac = p} : Set (Ideal (𝓞 K))) ⊆
      IsDedekindDomain.HeightOneSpectrum.asIdeal '' {v | v.asIdeal.absNorm.minFac = p} from fun 𝔭 k => by
    simp only [mem_coe, mem_filter, mem] at k
    have := k.1.1.1
    exact ⟨⟨𝔭, this.isPrime, NeZero.ne 𝔭⟩, k.2, rfl⟩)
  refine (congrArg card e).ge.trans (card_image_le.trans ?_)
  obtain rfl | ⟨v, k⟩ := S.eq_empty_or_nonempty
  · simp
  exact card_over_le ((Nat.minFac_prime (isPrimePow_absNorm v).ne_one).one_lt.trans_eq (sub k)) sub

theorem primeSums (rh : Statement.RiemannHypothesis) : PrimeSums := fun K _ _ ψ np ε pos => by
  obtain ⟨C, h⟩ := norm_sum_primes_le_of_riemannHypothesis ε pos
  replace h := h (rh K ψ) fun s k => (np s k).elim
  refine .of_bound ((Real.log 2)⁻¹ * |C * ψ.logCond 0| + Module.finrank ℚ K) ((eventually_ge_atTop 1).mono fun x one => ?_)
  have p : 0 ≤ x := by linarith
  have l (n : ℕ) : 0 < Real.log (max n 2) := Real.log_pos (by simp)
  have a := abel (a := primed ψ.coeff) (w := fun n => (Real.log (max n 2))⁻¹) (B := |C * ψ.logCond 0| * x ^ (1 / 2 + ε)) (x := ⌊x⌋₊)
    (fun a b le => inv_anti₀ (l a) (by gcongr)) (fun n => (inv_pos.2 (l n)).le) fun y le => by
      refine le_of_eq_of_le (by simp [np, primed, Nat.primesLE_eq_filter_Icc_one, sum_filter]) ((h y).trans ?_)
      gcongr; exacts [le_abs_self _, (Nat.le_floor_iff p).1 le]
  rw [sum_congr rfl (g := fun n => if n.Prime then ψ.coeff n else 0) fun n _ => by
    rw [primed, mul_ite, mul_zero]
    refine ite_congr rfl (fun k => ?_) fun _ => rfl
    have := l n
    rw [max_eq_left (mod_cast k.two_le)] at this ⊢
    rw [ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.2 this.ne')], ← sum_filter, ← Nat.primesLE_eq_filter_Icc_one] at a
  have := norm_add_le_of_le (ψ.sum_maximal p) a
  rw [sub_add_cancel, Real.sqrt_eq_rpow] at this
  grw [this, Real.rpow_le_rpow_of_exponent_le one (by linarith : 1 / 2 ≤ 1 / 2 + ε), Real.norm_of_nonneg (by positivity)]
  simp; exact le_of_eq (by ring)

end GaussianFoundations.Statement.Hecke
