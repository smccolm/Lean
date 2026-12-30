import GaussianModel.Foundations.Theta.FaithfulCodes

noncomputable section
namespace GaussianFoundations.Theta
open Filter Topology MeasureTheory
open Ideles hiding Class
variable {K : Type} [Field K] [NumberField K] [PrimeFacts K]

theorem weilBound_of_flows
    (H : ∀ N ≠ 0, ∃ (Z : Flow) (q : Onto K Z), (primes q (.refl _)).WeilInequality ∧ ∀ u, q.map u = 1 → u ∈ U K N) : WeilBound K := by
  intro χ ε e
  obtain ⟨N, n, h⟩ := exists_U_le_ker χ
  obtain ⟨Z, q, weil, ker⟩ := H N n
  obtain ⟨χ', eq⟩ := q.exists_factor χ fun c k => h c (ker c k)
  have := q.isMulCommutative
  obtain ⟨V, v, near⟩ := exists_nhds_split_inv (s := {u | ‖(χ' u : ℂ) - 1‖ < ε ∧ |Z.pos u| < ε})
    (((isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)).mem_nhds (by simpa))
  obtain ⟨ψ, c, s, p, sub, pos, mass, C, weil⟩ := weil V v
  let G (u σ : Z) := Z.exp σ * ψ σ * ψ (σ * u)
  have cG : Continuous G.uncurry := by unfold G Function.uncurry; fun_prop
  have small {u σ} (h : G u σ ≠ 0) : σ ∈ tsupport ψ ∧ ‖(χ' u : ℂ) - 1‖ < ε ∧ |Z.pos u| < ε := by
    have a := subset_tsupport ψ (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    exact ⟨a, by simpa [mul_comm' σ] using near _ (sub (subset_tsupport ψ (right_ne_zero_of_mul h))) _ (sub a)⟩
  have cF : Continuous fun u => ∫ σ, G u σ := continuousOn_univ.1 <|
    continuousOn_integral_of_compact_support s cG.continuousOn fun _ _ _ n => by_contra fun h => n (small h).1
  have total : ∫ u, Real.exp (Ideles.pos u) * ∫ σ, G (q.map u) σ = (∫ σ, ψ σ) ^ 2 := calc
    _ = ∫ u, Z.exp u * ∫ σ, G u σ := by
      have := integral_map (μ := volume) (map_continuous q.map).aemeasurable (Z.continuous_exp.mul cF).aestronglyMeasurable
      simpa [(Facts.measurePreserving q).map_eq, Flow.exp] using this.symm
    _ = ∫ σ, ∫ u, Z.exp u * G u σ := by
      simp only [← integral_const_mul]
      refine integral_integral_swap_of_hasCompactSupport (Z.continuous_exp.fst'.mul cG)
        (.intro ((Z.isCompact_preimage_pos (isCompact_Icc (a := -ε) (b := ε))).prod s) fun x n => by_contra fun h => n ?_)
      have := small (right_ne_zero_of_mul h)
      exact ⟨abs_le.1 this.2.2.le, this.1⟩
    _ = ∫ σ, ψ σ * ∫ u, Z.exp u * ψ u := by
      congr with σ
      rw [← integral_mul_left_eq_self (fun u => Z.exp u * ψ u) σ, ← integral_const_mul]
      congr with u; simp [G]; ring
    _ = _ := by rw [integral_mul_const, mass, sq]
  have supp u (h : ∫ σ, G (q.map u) σ ≠ 0) : ‖(χ u : ℂ) - 1‖ < ε ∧ |Ideles.pos u| < ε := by
    obtain ⟨σ, h⟩ := exists_ne_zero_of_integral_ne_zero h
    simpa [eq] using (small h).2
  obtain ⟨y, weil⟩ := (atTop_basis.comap _).eventually_iff.1 weil
  refine ⟨fun u => ∫ σ, G (q.map u) σ, cF.comp (map_continuous q.map),
    .intro (Facts.isCompact_preimage_pos (isCompact_Icc (a := -ε) (b := ε))) fun u n => by_contra fun h => n (abs_le.1 (supp u h).2.le),
    fun u => integral_nonneg fun σ => mul_nonneg (mul_nonneg (Z.exp_pos σ).le (p _)) (p _),
    fun h => (pow_pos pos 2).ne (by simp [← total, show ∀ u, ∫ σ, G (q.map u) σ = 0 from congrFun h]), supp, C, y, fun z l => ?_⟩
  rw [total, mul_comm (Real.exp _), Real.exp_half, ← q.pos_map]
  simpa only [map_mul, map_inv, ← pos_primeClass, ← q.pos_map] using! weil.2 (x := q.map z) (by simpa)

end GaussianFoundations.Theta
