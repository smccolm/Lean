-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.Defs
import GaussianModel.Foundations.Hecke.LFunctions.PrimePowers
import GaussianModel.Foundations.Hecke.WienerIkehara

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Ideles Filter Topology MeasureTheory Set

variable {K : Type} [Field K] [NumberField K]

instance : Countable (DegOne K) := countable_univ_iff.1 <|
  (countable_iUnion fun n : ℕ => (finite_pnorm_le K n).countable).mono fun v _ => mem_iUnion.2 ⟨pnorm v.1, le_refl (_ : ℝ)⟩

variable (K) in
/-- Construction for measures used in `HeckeCharacters₂.tame_primes`, `HeckeCharacters₂.primes_apply`. -/
def primes : Measure (Class K) := .sum fun v : DegOne K => ENNReal.ofReal (Real.log (pnorm v.1) / pnorm v.1) • .dirac (primeClass v.1)

variable (K) in
/-- `volume.restrict (pos ⁻¹' Ioi 0)`, as used in `HeckeCharacters₂.tame_half`, `HeckeCharacters₂.residues_half`. -/
def half : Measure (Class K) := volume.restrict (pos ⁻¹' Ioi 0)

theorem primeMass_nonneg (S : Set (DegOne K)) : 0 ≤ primeMass S := finsum_nonneg fun _ => finsum_nonneg fun _ => by positivity

theorem sum_log_pnorm_le {x : ℝ} (p : 0 ≤ x) {T : Finset (DegOne K)} (h : ∀ v ∈ T, pnorm v.1 ≤ x) :
    ∑ v ∈ T, Real.log (pnorm v.1) ≤ Module.finrank ℚ K * (Real.log 4 * x) := by
  grw [← Chebyshev.theta_le_log4_mul_x p, Chebyshev.theta, Finset.mul_sum]
  refine (Finset.sum_fiberwise_of_maps_to' (g := fun v : DegOne K => pnorm v.1) (f := fun p : ℕ => Real.log p) fun v m =>
    Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨v.2.pos, Nat.le_floor (h v m)⟩, v.2⟩).ge.trans (Finset.sum_le_sum fun p m => ?_)
  have p := (Finset.mem_filter.1 m).2
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.card_map (.subtype _)]
  gcongr
  exact card_over_le p.one_lt (Finset.forall_mem_map.2 fun v m => v.2.minFac_eq.trans (Finset.mem_filter.1 m).2)

variable [Facts K]

theorem integral_primes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : Class K → E) :
    ∫ u, f u ∂primes K = ∑' v : DegOne K, (Real.log (pnorm v.1) / pnorm v.1) • f (primeClass v.1) :=
  (integral_sum_dirac (by simp)).trans (tsum_congr fun v => by rw [ENNReal.toReal_ofReal (by positivity)])

theorem hasSum_primes {f : Class K → ℂ} (i : Integrable f (primes K)) :
    HasSum (fun v : DegOne K => (Real.log (pnorm v.1) / pnorm v.1) • f (primeClass v.1)) (∫ u, f u ∂primes K) :=
  (hasSum_integral_measure i).congr_fun fun v => by rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity)]

theorem primes_apply {S : Set (Class K)} {y : ℝ} (h : ∀ u ∈ S, pos u ≤ y) :
    primes K S = .ofReal (primeMass {v : DegOne K | primeClass v.1 ∈ S}) := by
  have f : {v : DegOne K | primeClass v.1 ∈ S}.Finite := (finite_log_le K y).subset fun v m => by simpa using h _ m
  rw [primeMass, finsum_mem_eq_finite_toFinset_sum _ f, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, primes,
    Measure.sum_apply_of_countable, tsum_eq_sum (s := f.toFinset) (by simp +contextual)]
  exact Finset.sum_congr rfl (by simp +contextual)

variable (K)

theorem tame_primes : Tame (primes K) pos := by
  refine ⟨by unfold primes; infer_instance, continuous_pos.measurable,
    Measure.ae_sum_iff.2 fun v => Measure.ae_smul_measure (by simp [Real.log_natCast_nonneg]) _,
    .ofReal (Module.finrank ℚ K * Real.log 4 * Real.exp 1), by simp, fun a => ?_⟩
  have f : {v : DegOne K | primeClass v.1 ∈ pos ⁻¹' Icc a (a + 1)}.Finite := (finite_log_le K (a + 1)).subset fun v m => by simpa using m.2
  have b (v) (m : v ∈ f.toFinset) : Real.log (pnorm v.1) ∈ Icc a (a + 1) := pos_primeClass v.1 ▸ f.mem_toFinset.1 m
  rw [primes_apply fun _ m => m.2, primeMass, finsum_mem_eq_finite_toFinset_sum _ f]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (∑ v ∈ f.toFinset, Real.log (pnorm v.1)) / Real.exp a := by
        rw [Finset.sum_div]; gcongr with v m; exact (Real.le_log_iff_exp_le (mod_cast v.2.pos)).1 (b v m).1
    _ ≤ _ := by
        grw [sum_log_pnorm_le (Real.exp_nonneg _) fun v m => Real.le_exp_of_log_le (b v m).2, Real.exp_add]
        exact le_of_eq (by field_simp)

theorem tame_half : Tame (half K) pos :=
  ⟨by unfold half; infer_instance, continuous_pos.measurable,
    ae_restrict_of_forall_mem (continuous_pos.measurable measurableSet_Ioi) fun _ h => (mem_Ioi.1 h).le, 1, by simp, fun a =>
    (Measure.restrict_apply_le ..).trans (by simp [Facts.measurePreserving_pos.measure_preimage nullMeasurableSet_Icc])⟩

end GaussianFoundations.HeckeCharacters₂
