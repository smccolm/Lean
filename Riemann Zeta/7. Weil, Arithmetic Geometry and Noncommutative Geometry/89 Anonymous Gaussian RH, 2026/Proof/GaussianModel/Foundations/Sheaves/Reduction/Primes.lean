import GaussianModel.Foundations.Sheaves.Reduction.Defs
import GaussianModel.Foundations.Sheaves.Reduction.Length
import GaussianModel.Foundations.Defs.Code

noncomputable section
namespace GaussianFoundations.Reduction
variable {L : Lin} [Ranked L] [Degrees L] {ι P : Type} [Finite ι] (π : PrimeDivisors L P) {Δ : P → ℝ} {s : Finset P} {X Y : L.Sub ι}

theorem posDiv_prime (p : P) {t : ℝ} (h : 0 < t) : PosDiv (t • π.div p) := .smul ⟨π.div_nonneg p, by simp [π.divisorDegree_div]⟩ h
theorem prime_nonneg (p : P) {t : ℝ} (h : 0 ≤ t) : 0 ≤ t • π.div p := fun x => mul_nonneg h (π.div_nonneg p x)

theorem prime_inf {p q : P} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : p ≠ q) : a • π.div p ⊓ b • π.div q = 0 := by
  refine le_antisymm (fun x => ?_) (le_inf (prime_nonneg π p ha) (prime_nonneg π q hb))
  have : min ((π.div p).1 x) ((π.div q).1 x) = 0 := congrArg (·.1 x) (π.div_inf n)
  obtain ⟨e, -⟩ | ⟨e, -⟩ := min_eq_iff.1 this <;> simp [e]

theorem mul_distAt_primes (h : ∀ p ∈ s, 0 ≤ Δ p) (X Y : L.Sub ι) :
    (∑ p ∈ s, Δ p) * distAt (∑ p ∈ s, Δ p • π.div p) X Y = ∑ p ∈ s, Δ p * distAt (Δ p • π.div p) X Y := by
  simpa [π.divisorDegree_div] using mul_distAt_sum X Y (fun p m => prime_nonneg π p (h p m)) fun p m q m' => prime_inf π (h p m) (h q m')

theorem liouville (h : ∀ p ∈ s, 0 ≤ Δ p) (hX : Bdl X) (hY : Bdl Y) :
    ∑ p ∈ s, Δ p * (dist X Y - distAt (Δ p • π.div p) X Y) ≤ 2 * ht X + 2 * ht Y := by
  simpa [π.divisorDegree_div] using sum_distAt_liouville (fun p m => prime_nonneg π p (h p m)) (fun p m q m' => prime_inf π (h p m) (h q m')) hX hY

end GaussianFoundations.Reduction
