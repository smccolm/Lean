-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.Basic

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Finset Statement Module
open scoped Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {p : ℕ} {P : Ideal (𝓞 K)}

variable (K) in
/-- Construction for frobenius used in `HeckeCharacters₂.mem_above`, `HeckeCharacters₂.frobWeight`. -/
def above (p : ℕ) : Finset (Ideal (𝓞 K)) := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset

theorem mem_above (hp : p.Prime) : P ∈ above K p ↔ P.IsMaximal ∧ (p : 𝓞 K) ∈ P := by
  rw [above, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (by simp [hp.ne_zero]), Ideal.span_singleton_le_iff_mem]
  exact and_congr_left fun m => ⟨fun h => h.isMaximal fun e => by simp [e, hp.ne_zero] at m, fun h => h.isPrime⟩

/-- Construction for frobenius used in `HeckeCharacters₂.sum_frobWeight`, `HeckeCharacters₂.sum_frobWeight_one`. -/
def frobWeight (g : 𝓞 K → 𝓞 K) (p : ℕ) : ℂ := ∑ P ∈ above K p, if ∀ x, g x - x ^ p ∈ P then P.inertiaDeg ℤ else 0

variable [IsGalois F K]

theorem frob_iff (hp : p.Prime) [P.IsMaximal] (m : (p : 𝓞 K) ∈ P) (g : Gal(K/F)) :
    (∀ x, g • x - x ^ p ∈ P) ↔ (P.under (𝓞 F)).absNorm = p ∧ IsArithFrobAt (𝓞 F) g P := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, h⟩; exact h⟩
  suffices e : Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = p by subst e; exact ⟨rfl, h⟩
  have e : ∀ x : 𝓞 F ⧸ P.under (𝓞 F), x = x ^ p := Ideal.Quotient.mk_surjective.forall.2 fun x => by
    rw [← map_pow, Ideal.Quotient.eq]; simpa [Ideal.mem_comap] using h (algebraMap _ _ x)
  have z : (p : 𝓞 F ⧸ P.under (𝓞 F)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (by simpa [Ideal.mem_comap])
  let := Ideal.Quotient.field (P.under (𝓞 F))
  let := Fintype.ofFinite (𝓞 F ⧸ P.under (𝓞 F))
  have := (CharP.charP_iff_prime_eq_zero hp).2 z
  have a := Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff _ p _).1 (FiniteField.cast_card_eq_zero (𝓞 F ⧸ P.under (𝓞 F))))
  have b := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) ((FiniteField.forall_pow_eq_one_iff (𝓞 F ⧸ P.under (𝓞 F)) (p - 1)).1 fun x =>
    mul_eq_right.1 ((pow_sub_one_mul hp.ne_zero x).trans (Units.ext (e x).symm)))
  have := hp.pos
  rw [Nat.card_eq_fintype_card]; omega

variable (F P) in
theorem exists_frob [P.IsMaximal] : ∃ g : Gal(K/F), IsArithFrobAt (𝓞 F) g P := IsArithFrobAt.exists_of_isInvariant ..

theorem card_frob [P.IsMaximal] : #{g : Gal(K/F) | IsArithFrobAt (𝓞 F) g P} = P.ramificationIdx (𝓞 F) := by
  obtain ⟨g, h⟩ := exists_frob F P
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 F)) P Gal(K/F), ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/F)) _ P,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.mulRight g⁻¹).subtypeEquiv fun k => ⟨fun a => a.mul_inv_mem_inertia h, fun a x => ?_⟩)
  simpa [mul_smul] using P.add_mem (a (g • x)) (h x)

theorem sum_frobWeight (hp : p.Prime) (c : Ideal (𝓞 F) → ℂ) (χ : Gal(K/F) → ℂ) (h : ∀ (P : Ideal (𝓞 K)) g, P.IsMaximal →
    (P.under (𝓞 F)).absNorm = p → IsArithFrobAt (𝓞 F) g P → c (P.under (𝓞 F)) = χ g) :
    ∑ g, χ g * frobWeight (K := K) (g • ·) p = finrank F K * ∑ 𝔭 ∈ Hecke.ofNorm F p, c 𝔭 := by
  trans ∑ P ∈ above K p with P.under (𝓞 F) ∈ Hecke.ofNorm F p, (P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) : ℕ) * c (P.under (𝓞 F))
  · simp only [frobWeight, mul_sum]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun P m => ?_
    obtain ⟨max, m⟩ := (mem_above hp).1 m
    simp only [frob_iff hp m, Hecke.mem_ofNorm]
    by_cases e : (P.under (𝓞 F)).absNorm = p
    swap; simp [e]
    have : P.LiesOver (.span {(p : ℤ)}) := (Ideal.liesOver_span_iff max.ne_top (Nat.prime_iff_prime_int.1 hp)).2 (by simpa)
    have := (Ideal.pow_inertiaDeg p P).trans (Ideal.absNorm_pow_inertiaDeg (P.under (𝓞 F)) P).symm
    rw [e] at this
    simp only [e, true_and, ite_true, Nat.pow_right_injective hp.two_le this, mul_ite, mul_zero]
    rw [← sum_filter, sum_congr rfl fun g k => congrArg (· * _) (h P g max e (mem_filter.1 k).2).symm, sum_const, card_frob]
    simp; ring
  rw [← sum_fiberwise_eq_sum_filter, mul_sum]
  refine sum_congr rfl fun 𝔭 m => ?_
  obtain rfl := Hecke.mem_ofNorm.1 m
  have := (Ideal.isPrime_of_irreducible_absNorm hp).isMaximal (mt Ideal.absNorm_eq_zero_iff.2 hp.ne_zero)
  rw [sum_congr rfl fun P k => by rw [(mem_filter.1 k).2], ← sum_mul, ← Nat.cast_sum, ← IsGalois.card_aut_eq_finrank,
    ← Ideal.sum_ramification_inertia_eq_card 𝔭 (𝓞 K)]
  congr 2
  refine sum_subtype _ (fun P => ?_) _
  rw [mem_filter, mem_above hp]
  exact ⟨fun k => ⟨k.1.1.isPrime, ⟨k.2.symm⟩⟩, fun ⟨_, o⟩ =>
    ⟨⟨.of_liesOver_isMaximal P 𝔭, by simpa using (P.mem_of_liesOver 𝔭 _).1 𝔭.absNorm_mem⟩, o.1.symm⟩⟩

variable (F K) in
theorem sum_frobWeight_one (hp : p.Prime) : ∑ g : Gal(K/F), frobWeight (K := K) (g • ·) p = finrank F K * (1 : Hecke F).coeff p := by
  simpa [Hecke.coeff] using sum_frobWeight (K := K) hp (1 : Hecke F).χ 1 fun P _ _ _ _ => Hecke.one_χ (NeZero.ne _)

end GaussianFoundations.HeckeCharacters₂
