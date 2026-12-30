-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LaplaceTransforms

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set MeasureTheory Statement Ideles
open scoped Real FourierTransform SchwartzMap

theorem exists_fejer {δ : ℝ} (p : 0 < δ) : ∃ ψ : 𝓢(ℝ, ℂ), (∀ t, ψ t ≠ 0 → |t| < δ) ∧ (∀ x, (‖𝓕 ψ x‖ : ℂ) = 𝓕 ψ x) ∧
    ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1, c ≤ ‖𝓕 ψ x‖ := by
  obtain ⟨b, -, supp, im, ne⟩ := exists_kernel (R := 1 + δ⁻¹) (by positivity)
  refine ⟨SchwartzMap.convolution (.mul ℂ ℂ) b b, fun t n => ?_, ?_⟩
  · rw [SchwartzMap.convolution_apply] at n
    obtain ⟨x, hx, y, hy, rfl⟩ := support_convolution_subset _ n
    refine (abs_add_le ..).trans_lt ((add_lt_add (mem_ball_zero_iff.1 (supp hx)) (mem_ball_zero_iff.1 (supp hy))).trans ?_)
    field_simp; linarith
  simp only [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
  refine ⟨fun x => by rw [← (𝓕 b x).re_add_im, im]; simp, isCompact_Icc.exists_forall_le' (by fun_prop) fun x m => ?_⟩
  exact norm_pos_iff.2 (mul_self_ne_zero.2 (ne x (by rw [abs_of_nonneg m.1]; linarith [m.2, inv_pos.2 p])))

theorem laplace_exp {s c : ℂ} (r : ℂ) (l : c.re < s.re) : IntegrableOn (fun t : ℝ => exp (-s * t) * (r * exp (c * t))) (Ioi 0) ∧
    ∫ t : ℝ in Ioi 0, exp (-s * t) * (r * exp (c * t)) = r / (s - c) := by
  have l : (-s + c).re < 0 := by simpa
  simp only [mul_left_comm _ r, ← exp_add, ← add_mul, integral_const_mul, integral_exp_mul_complex_Ioi l]
  exact ⟨(integrableOn_exp_mul_complex_Ioi l 0).const_mul r, by rw [neg_div, ← div_neg]; simp; ring⟩

theorem local_mean {S : ℝ → ℝ} {β : ℝ} (β₀ : 0 ≤ β) (S₀ : ∀ t, 0 ≤ S t) (conv : Converges (volume.restrict (Ioi 0)) (·) (S ·) β) {B : ℂ → ℂ}
    (an : AnalyticAt ℂ B β) (e : ∀ᶠ s in 𝓝 (β : ℂ), β < s.re → laplace (volume.restrict (Ioi 0)) (·) (S ·) s = B s / (s - β)) :
    ∃ C, ∀ᶠ T in atTop, IntegrableOn S (Ioc T (T + 1)) ∧ ∫ t in Ioc T (T + 1), S t ≤ C * Real.exp (β * T) := by
  let F (t : ℝ) : ℂ := S t - B β * exp (β * t)
  obtain ⟨A, lt⟩ := exists_gt ‖dslope B β β‖
  obtain ⟨δ, δ₀, near⟩ := Metric.eventually_nhds_iff.1 (e.and ((analyticAt_dslope an).continuousAt.norm.eventually_lt_const lt))
  obtain ⟨ψ, supp, real, c, c₀, low⟩ := exists_fejer (δ := δ / 2 / (2 * π)) (by positivity)
  refine ⟨Real.exp (β + 2) / c * ((∫ t, ‖ψ t‖ * A) + ∫ t, ‖B β‖ * ‖𝓕 ψ t‖), ?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_inv_atTop_zero.eventually_lt_const (half_pos δ₀)] with T T₁ small
  have T₀ : 0 < T := by linarith
  obtain ⟨σ, eσ⟩ : ∃ σ, σ = β + T⁻¹ := ⟨_, rfl⟩
  have l : β < σ := by simpa [eσ]
  have a : ‖laplace (volume.restrict (Ioi 0)) (·) (fun t => F t * 𝓕 ψ (t - T)) σ‖ ≤ ∫ t, ‖ψ t‖ * A := by
    rw [← (laplace_fourier measurable_id' ψ T (by simp only [F, mul_sub]; exact (conv σ l).sub (laplace_exp (s := σ) (c := β) _ l).1)).2]
    refine norm_integral_le_of_norm_le (ψ.integrable.norm.mul_const _) (.of_forall fun t => ?_)
    by_cases z : ψ t = 0
    · simp [z]
    have l : β < (σ + 2 * π * t * I).re := by simpa
    obtain ⟨e, lt⟩ := @near (σ + 2 * π * t * I) (by
      have := (lt_div_iff₀' (by positivity)).1 (supp t z)
      grw [eσ, ofReal_add, add_assoc, dist_self_add_left, norm_add_le]
      simp [abs_of_pos T₀, abs_of_pos Real.pi_pos]; linarith)
    refine norm_mul_le_of_le (by simp [norm_exp]) (le_of_eq_of_le (congrArg _ ?_) lt.le)
    have k := laplace_exp (c := β) (B β) l
    rw [dslope_of_ne _ fun e => l.ne' (congrArg re e), slope_def_field, sub_div, ← e l, ← k.2]
    simp only [laplace, F, mul_sub]; exact integral_sub (conv _ l) k.1
  have mul {f : ℝ → ℂ} (i : IntegrableOn f (Ioi 0) volume) : IntegrableOn (fun t => f t * 𝓕 ψ (t - T)) (Ioi 0) :=
    Integrable.mul_bdd i (by fun_prop) (.of_forall fun t => (𝓕 ψ).norm_le_seminorm ℝ _)
  have b : ‖∫ t : ℝ in Ioi 0, exp (-σ * t) * (B β * exp (β * t)) * 𝓕 ψ (t - T)‖ ≤ ∫ t, ‖B β‖ * ‖𝓕 ψ t‖ := by
    have i := (((𝓕 ψ).integrable (μ := volume)).norm.const_mul ‖B β‖).comp_sub_right T
    refine (norm_integral_le_of_norm_le i.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun t (p : 0 < t) => ?_)).trans
      ((setIntegral_le_integral i (.of_forall fun t => by positivity)).trans (integral_sub_right_eq_self (‖B β‖ * ‖𝓕 ψ ·‖) T).le)
    rw [mul_left_comm, ← exp_add, norm_mul, norm_mul]; gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (by simp [norm_exp, p, l.le])
  have E (t : ℝ) : exp (-σ * t) * S t * 𝓕 ψ (t - T) = (Real.exp (-σ * t) * S t * ‖𝓕 ψ (t - T)‖ : ℝ) := by simp [real]
  simp only [laplace, F, ← mul_assoc, mul_sub, sub_mul] at a
  have i := mul (conv σ l)
  have j := mul (laplace_exp (s := σ) (c := β) (B β) l).1
  simp only [← mul_assoc] at j b
  have le := norm_add_le_of_le a b
  rw [integral_sub i j, sub_add_cancel] at le
  simp only [E, integral_complex_ofReal, norm_real] at le i
  have i : IntegrableOn (fun t => Real.exp (-σ * t) * S t * ‖𝓕 ψ (t - T)‖) (Ioi 0) := i.re
  have sub : Ioc T (T + 1) ⊆ Ioi 0 := fun t m => T₀.trans m.1
  have iS : IntegrableOn S (Ioc T (T + 1)) := (IntegrableOn.continuousOn_mul_of_subset (g := fun t : ℝ => exp (σ * t)) (by fun_prop)
    (IntegrableOn.mono_set (conv σ l) sub) isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).re.congr (.of_forall (by simp [exp_neg]))
  refine ⟨iS, (setIntegral_mono_on iS ((i.mono_set sub).const_mul (Real.exp (β + 2 + β * T) / c)) measurableSet_Ioc fun t m => ?_).trans ?_⟩
  · have := S₀ t
    have u : -(β + 2 + β * T) ≤ -σ * t := by
      have : T⁻¹ * t ≤ 2 := (inv_mul_le_iff₀ T₀).2 (by linarith [m.2])
      rw [eσ]; nlinarith [m.2]
    grw [← low (t - T) ⟨by linarith [m.1], by linarith [m.2]⟩, ← u, Real.exp_neg]
    exact le_of_eq (by field_simp)
  grw [integral_const_mul, setIntegral_mono_set (s := Ioc T (T + 1)) i (.of_forall fun t => by have := S₀ t; positivity) sub.eventuallyLE, (le_abs_self _).trans le,
    Real.exp_add]
  exact le_of_eq (by ring)

variable {g : ℝ → ℝ} {a : ℕ → ℝ} (c : Continuous g) (k : HasCompactSupport g) (neg : ∀ u, g u ≠ 0 → u < 0)

include c k in
theorem entire_lap : Differentiable ℂ (lap (g ·)) := fun s => by
  have : Converges volume (-·) (g ·) (s.re - 1) := fun s _ =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (k.comp_left ofReal_zero).mul_left
  exact ((this.analyticAt (by fun_prop) s (by simp)).congr (.of_forall fun s => by simp [lap, laplace])).differentiableAt

/-- `∑ n ∈ Finset.Icc 1 ⌊t.exp⌋₊, a n * g (Real.log n - t)`, as used in `HeckeCharacters₂.hasSum_windowSum`, `HeckeCharacters₂.laplace_windowSum`. -/
def windowSum (g : ℝ → ℝ) (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊t.exp⌋₊, a n * g (Real.log n - t)

include neg

theorem hasSum_windowSum (z : a 0 = 0) (t) : HasSum (fun n : ℕ => a n * g (Real.log n - t)) (windowSum g a t) :=
  hasSum_sum_of_ne_finset_zero fun n => not_imp_comm.1 fun h => Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero fun e => h (by simp [e, z]),
    Nat.le_floor (Real.le_exp_of_log_le (sub_neg.1 (neg _ (right_ne_zero_of_mul h))).le)⟩

include c k

theorem laplace_windowSum (z : a 0 = 0) {s : ℂ} (sum : LSeriesSummable (a ·) s) : IntegrableOn (fun t : ℝ => exp (-s * t) * windowSum g a t) (Ioi 0) ∧
    ∫ t : ℝ in Ioi 0, exp (-s * t) * windowSum g a t = LSeries (a ·) s * lap (g ·) s := by
  let G (u : ℝ) : ℂ := exp (s * u) * g u
  have i : Integrable G := Continuous.integrable_of_hasCompactSupport (by fun_prop) (k.comp_left ofReal_zero).mul_left
  have i (n : ℕ) := (i.comp_sub_left (Real.log n)).const_mul (LSeries.term (a ·) s n)
  have S : Summable fun n => ∫ t, ‖LSeries.term (a ·) s n * G (Real.log n - t)‖ := by
    simp only [norm_mul (LSeries.term ..), integral_const_mul, integral_sub_left_eq_self (‖G ·‖)]
    exact sum.norm.mul_right _
  have H (t : ℝ) : HasSum (fun n => LSeries.term (a ·) s n * G (Real.log n - t)) (exp (-s * t) * windowSum g a t) :=
    ((hasSum_ofReal.2 (hasSum_windowSum neg z t)).mul_left (exp (-s * t))).congr_fun fun n => by
      obtain rfl | h := eq_or_ne n 0
      · simp [z]
      simp only [G, LSeries.term_of_ne_zero h, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 h), ofReal_sub, ofReal_mul, mul_sub, exp_sub, neg_mul,
        exp_neg, natCast_log, mul_comm _ s]
      field_simp
  refine ⟨(integrable_of_hasSum i S H).restrict, ?_⟩
  have := hasSum_integral_of_summable_integral_norm i S
  simp only [(H _).tsum_eq, integral_const_mul, integral_sub_left_eq_self G] at this
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t n => ?_).trans (this.unique (sum.hasSum.mul_right _))
  have (m : ℕ) : g (Real.log m - t) = 0 := by_contra fun e => n ((Real.log_natCast_nonneg m).trans_lt (sub_neg.1 (neg _ e)))
  simp [windowSum, this]

variable {K : Type} [Field K] [NumberField K] (rh : (1 : Hecke K).RiemannHypothesisForCharacter)
include rh

theorem mean_mangoldt (ea : (fun n => (a n : ℂ)) = (1 : Hecke K).mangoldt) {C : ℝ} {S : ℝ → ℝ} (S₀ : ∀ t, 0 ≤ S t)
    (eS : ∀ t, S t = t.exp * (∫ u, u.exp * g u) + C * (t / 2).exp - windowSum g a t) :
    ∃ C, ∀ᶠ T in atTop, IntegrableOn S (Ioc T (T + 1)) ∧ ∫ t in Ioc T (T + 1), S t ≤ C * Real.exp (1 / 2 * T) := by
  obtain ⟨m, τ, E, h⟩ := (1 : Hecke K).exists_E
  obtain ⟨rfl, τ₀⟩ := h.isPower_iff.1 Hecke.isPower_one
  have dg := entire_lap c k
  have ds := (entire_dslope dg 1).analyticAt
  let G (s) := C / (s - (1 / 2 : ℝ)) - dslope (lap (g ·)) 1 s + lap (g ·) s * logDeriv E s
  have an (s : ℂ) (l : 1 / 2 < s.re) : AnalyticAt ℂ G s :=
    have a : AnalyticAt ℂ (logDeriv E) s := (h.mild.1.analyticAt s).deriv.div (h.mild.1.analyticAt s) (h.riemannHypothesis_iff_ne_zero.1 rh s l)
    have n : s - (1 / 2 : ℝ) ≠ 0 := ne_zero_of_re_pos (by simpa using l)
    ((analyticAt_const.fun_div (g := fun s : ℂ => s - (1 / 2 : ℝ)) (analyticAt_id.sub analyticAt_const) n).fun_sub (ds s)).fun_add ((dg.analyticAt s).fun_mul a)
  have eq (s : ℂ) (l : 1 < s.re) : IntegrableOn (fun t : ℝ => exp (-s * t) * S t) (Ioi 0) ∧ G s = laplace (volume.restrict (Ioi 0)) (·) (S ·) s := by
    have x := laplace_exp (s := s) (c := 1) (lap (g ·) 1) l
    have y := laplace_exp (s := s) (c := (1 / 2 : ℝ)) C (by rw [ofReal_re]; linarith)
    have z := laplace_windowSum c k neg (a := a) (s := s) (by simpa [Hecke.mangoldt, LSeries.logMul] using congrFun ea 0)
      (by rw [ea]; exact Hecke.summable_mangoldt _ l)
    have e (t) : (S t : ℂ) = lap (g ·) 1 * exp (1 * t) + C * exp ((1 / 2 : ℝ) * t) - windowSum g a t := by
      simp [eS, lap, ← integral_complex_ofReal, mul_comm, div_eq_mul_inv]
    simp only [laplace, e, mul_add, mul_sub, G]
    refine ⟨(Integrable.fun_add x.1 y.1).sub' z.1, ?_⟩
    rw [integral_sub (Integrable.fun_add x.1 y.1) z.1, integral_add x.1 y.1, x.2, y.2, z.2, ea, h.logDeriv_eq l, ← τ₀,
      dslope_of_ne _ fun e => l.ne' (congrArg re e), slope_def_field]
    simp; ring
  have R : Residues (laplace (volume.restrict (Ioi 0)) (·) (S ·)) fun _ => 0 :=
    (Residues.of_analytic an).congr (fun s l => (eq s l).2) fun _ _ => rfl
  have conv := R.converges (R := S) measurable_id'
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ m => (mem_Ioi.1 m).le) S₀ (fun s l => (eq s l).1) le_rfl fun _ _ => rfl
  have e := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (f := G) (U := {s : ℂ | 1 / 2 < s.re}) (z₀ := 2) an (conv.analyticAt measurable_id')
    (convex_halfSpace_re_gt _).isPreconnected (by norm_num) ((eventually_re (β := 1) (by simp)).mono fun s l => (eq s l).2)
  obtain ⟨B, aB, -, eB⟩ := logDeriv_local (h.mild.1.analyticAt (1 / 2 : ℝ)) (h.order_ne_top _)
  refine local_mean one_half_pos.le S₀ conv (B := fun s => C - (s - (1 / 2 : ℝ)) * dslope (lap (g ·)) 1 s + lap (g ·) s * B s)
    ((analyticAt_const.sub (.mul (by fun_prop) (ds _))).add ((dg.analyticAt _).mul aB)) ((eventually_nhdsWithin_iff.1 eB).mono fun s x l => ?_)
  have n : s - (1 / 2 : ℝ) ≠ 0 := sub_ne_zero.2 fun e => l.ne' (congrArg re e)
  rw [← e l, add_div, sub_div, mul_div_cancel_left₀ _ n, mul_div_assoc]
  simp only [G, x (sub_ne_zero.1 n)]

theorem mean_error_of_neg {E : ℝ → ℝ}
    (eE : ∀ t, E t = ∑' v : DegOne K, Real.log (pnorm v.1) * g (Real.log (pnorm v.1) - t) - t.exp * ∫ u, u.exp * g u)
    {C : ℝ} (up : ∀ᶠ t in atTop, E t ≤ C * (t / 2).exp) : ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, -(C * (T / 2).exp) ≤ ∫ t in T..T + 1, E t := by
  let a (n : ℕ) : ℝ := Real.log n * ∑ x ∈ powers K n, 1 / ((x.2 : ℕ) : ℝ)
  let b (n : ℕ) : ℝ := if n.Prime then Real.log n * (Hecke.ofNorm K n).card else 0
  have ea : (fun n => (a n : ℂ)) = (1 : Hecke K).mangoldt := by
    ext; simp [a, Hecke.mangoldt, Hecke.logCoeff, Hecke.one_χ (IsDedekindDomain.HeightOneSpectrum.ne_bot _)]
  have ab {p : ℕ} (hp : p.Prime) : a p = b p := ofReal_injective <| by
    rw [congrFun ea, Hecke.mangoldt_prime _ hp, Hecke.coeff,
      Finset.sum_congr rfl fun 𝔞 m => Hecke.one_χ (mt Ideal.absNorm_eq_zero_iff.2 (Hecke.mem_ofNorm.1 m ▸ hp.ne_zero))]
    simp [b, hp]
  have eE (t) : E t = windowSum g b t - t.exp * ∫ u, u.exp * g u := by
    have S : Summable fun v : DegOne K => Real.log (pnorm v.1) * g (Real.log (pnorm v.1) - t) :=
      summable_of_hasFiniteSupport ((finite_log_le K t).subset fun _ h => (sub_neg.1 (neg _ (right_ne_zero_of_mul h))).le)
    rw [eE, (S.hasSum.tsum_fiberwise (pnorm ·.1)).unique ((hasSum_windowSum neg (a := b) (by simp [b]) t).congr_fun fun p => ?_)]
    rw [tsum_congr (g := fun _ => Real.log p * g (Real.log p - t)) (by rintro ⟨v, rfl⟩; rfl), tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
    simp only [b]; split_ifs with hp
    · rw [← ncard_coe_finset, BijOn.ncard_eq (f := fun v : DegOne K => v.1.asIdeal) (s := (fun v : DegOne K => pnorm v.1) ⁻¹' {p}) (t := Hecke.ofNorm K p)
        ⟨fun _ e => Hecke.mem_ofNorm.2 e, fun v _ w _ e => by ext1; ext1; exact e, fun 𝔞 m => ?_⟩]; ring
      obtain rfl := Hecke.mem_ofNorm.1 m
      exact ⟨⟨⟨𝔞, Ideal.isPrime_of_irreducible_absNorm hp, mt Ideal.absNorm_eq_zero_iff.2 hp.ne_zero⟩, hp⟩, rfl, rfl⟩
    · rw [preimage_singleton_eq_empty.2 fun ⟨v, e⟩ => hp (e ▸ v.2)]; simp
  obtain ⟨B, hB⟩ := k.exists_bound_of_continuous c
  have B₀ := (norm_nonneg _).trans (hB 0)
  obtain ⟨D, rest⟩ : ∃ D, ∀ t, |windowSum g a t - windowSum g b t| ≤ D * (t / 2).exp := by
    obtain ⟨D, le⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    refine ⟨Module.finrank ℚ K * B * D, fun t => ?_⟩
    grw [Real.exp_half, mul_assoc, ← le, Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum, Finset.sum_filter, windowSum, windowSum,
      ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le (E := ℝ) _ fun n _ => ?_
    split_ifs with hp
    · simp [ab hp]
    have := (1 : Hecke K).norm_mangoldt n
    rw [← ea, norm_real] at this
    simp only [b, hp, ite_false, zero_mul, sub_zero]
    exact (norm_mul_le_of_le this (hB _)).trans_eq (by ring)
  obtain ⟨y, up⟩ := eventually_atTop.1 up
  let C' := max (C + D) (∑ n ∈ Finset.Icc 1 ⌊y.exp⌋₊, ‖a n‖ * B)
  have C₀ : 0 ≤ C' := by positivity
  let M := ∫ u, u.exp * g u
  let S (t : ℝ) := t.exp * M + (C' + |M| * (y / 2).exp) * (t / 2).exp - windowSum g a t
  obtain ⟨A, mean⟩ := mean_mangoldt c k neg rh ea (S := S) (fun t => sub_nonneg.2 (by
    obtain l | l := le_total y t
    · have : (C + D) * (t / 2).exp ≤ (C' + |M| * (y / 2).exp) * (t / 2).exp := by
        gcongr ?_ * _; exact le_add_of_le_of_nonneg (le_max_left ..) (by positivity)
      linarith [up t l, eE t, (abs_le.1 (rest t)).2]
    have x : -M * t.exp ≤ |M| * (y / 2).exp * (t / 2).exp := by rw [mul_assoc, ← Real.exp_add]; gcongr; exacts [neg_le_abs M, by linarith]
    suffices windowSum g a t ≤ C' * (t / 2).exp by linarith
    obtain n | p := lt_or_ge t 0
    · rw [windowSum, Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 n)]; exact (by positivity : 0 ≤ C' * (t / 2).exp)
    refine (le_abs_self _).trans ((norm_sum_le_of_le _ fun n _ => norm_mul_le_of_le le_rfl (hB _)).trans
      (le_trans (le_max_of_le_right ?_) (le_mul_of_one_le_right C₀ (Real.one_le_exp (by positivity)))))
    gcongr)) fun _ => rfl
  refine ⟨|A| + |D| * Real.exp (1 / 2), mean.mono fun T ⟨i, le⟩ => ?_⟩
  rw [intervalIntegral.integral_of_le (by simp)]
  by_cases iE : IntegrableOn E (Ioc T (T + 1))
  swap; rw [integral_undef iE, neg_nonpos]; positivity
  have := setIntegral_ge_of_const_le_real (c := -(|D| * Real.exp (1 / 2 + T / 2))) measurableSet_Ioc (by simp) (fun t m => ?_) (iE.add i)
  · rw [integral_add' iE i, Real.exp_add] at this
    grw [one_div_mul_eq_div, le_abs_self A] at le
    simp at this; linarith
  have x : D * (t / 2).exp ≤ |D| * Real.exp (1 / 2 + T / 2) := by gcongr; exacts [le_abs_self D, by linarith [m.2]]
  have y : 0 ≤ (C' + |M| * (y / 2).exp) * (t / 2).exp := by positivity
  simp only [Pi.add_apply, S]; linarith [eE t, (abs_le.1 (rest t)).2]

end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations
open Ideles Filter Real MeasureTheory

theorem mean_error (K : Type) [Field K] [NumberField K] (rh : Statement.RiemannHypothesis) {g : ℝ → ℝ} (c : Continuous g) (k : HasCompactSupport g) :
    let E (t : ℝ) := ∑' v : DegOne K, log (pnorm v.1) * g (log (pnorm v.1) - t) - exp t * ∫ u, exp u * g u
    (∃ C, ∀ᶠ t in atTop, E t ≤ C * exp (t / 2)) → ∃ C, ∀ᶠ T in atTop, -(C * exp (T / 2)) ≤ ∫ t in T..T + 1, E t := by
  intro E ⟨C, up⟩
  obtain ⟨a, lt⟩ := k.isBounded.subset_ball 0
  obtain ⟨D, low⟩ := HeckeCharacters₂.mean_error_of_neg (g := fun u => g (u + a)) (by fun_prop) (k.comp_homeomorph (.addRight a))
    (fun u n => by simpa using lt_of_abs_lt (mem_ball_zero_iff.1 (lt (subset_tsupport g n)))) (rh K 1) (E := fun t => E (t - a))
    (fun t => by
      simp only [E, sub_add]
      rw [← integral_add_right_eq_self (fun u => exp u * g u) a]
      simp only [exp_add, mul_right_comm _ (exp a), integral_mul_const, exp_sub]; field_simp)
    (C := C / exp (a / 2)) (((tendsto_atTop_add_const_right _ (-a) tendsto_id).eventually up).mono fun t h => h.trans_eq (by
      simp only [id, add_div, neg_div, exp_add, exp_neg]; ring))
  refine ⟨D * exp (a / 2), ((tendsto_atTop_add_const_left _ a tendsto_id).eventually low).mono fun T h => ?_⟩
  simpa [intervalIntegral.integral_comp_sub_right E, add_div, exp_add, mul_assoc, add_assoc] using h

end GaussianFoundations
