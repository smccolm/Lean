import GaussianModel.Foundations.ArtinReciprocity.Defs
import GaussianModel.Foundations.ArtinReciprocity.ProductOfPrimes
import GaussianModel.Foundations.ArtinReciprocity.FirstInequality

namespace GaussianFoundations.Artin
open NumberField Ideal UniqueFactorizationMonoid
open scoped IsMulCommutative Classical

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] [IsCyclic Gal(K/F)]

theorem exists_ray_isFrob : ∃ (r : ℕ) (art : Ideal (𝓞 F) → Gal(K/F)), Ray r art ∧ IsFrob r art := by
  obtain ⟨s, B, _, ψ, h₀, norm, card⟩ := first_inequality F K
  obtain ⟨t, pos, f, hf⟩ := exists_isFrob F K
  have h := h₀.mono (dvd_mul_right s t) (mul_pos h₀.one_lt.pos pos)
  have hf : IsFrob (s * t) f := fun P g m w => hf P g m (w.dvd (dvd_mul_left ..))
  replace norm (𝔞 : Ideal (𝓞 K)) (w : Away (s * t) 𝔞) := norm 𝔞 (w.dvd (dvd_mul_right ..))
  generalize s * t = r at h hf norm
  replace card := card.trans <| Set.ncard_le_ncard (t := ψ '' {𝔞 | Away r 𝔞}) (ht := h.finite) fun _ ⟨𝔞, w, e⟩ =>
    have ⟨𝔮, p, l, _, k⟩ := h₀.exists_prime w r
    ⟨𝔮, Nat.coprime_of_lt_prime h.one_lt.ne_bot l p, k.trans e⟩
  let art (𝔞 : Ideal (𝓞 F)) := ((normalizedFactors 𝔞).map f).prod
  have mul {𝔞 𝔟} (a : Away r 𝔞) (b : Away r 𝔟) : art (𝔞 * 𝔟) = art 𝔞 * art 𝔟 := by
    simp [art, normalizedFactors_mul (a.ne_bot h.one_lt) (b.ne_bot h.one_lt)]
  have ker {𝔞} (w : Away r 𝔞) (e : art 𝔞 = 1) : ψ 𝔞 = 1 := by
    have P (S : Multiset (Ideal (𝓞 F))) : Away r S.prod → ψ S.prod = (S.map ψ).prod := by
      induction S using Multiset.induction with
      | empty => simp [h.top]
      | cons p S ih => simp +contextual [away_mul, h.mul, ih]
    have m (p : normalizedFactors 𝔞) : p.1 ∈ normalizedFactors 𝔞 := Multiset.coe_mem
    obtain ⟨q, _, a, b, c⟩ := exists_prime_prod hf h
      (fun p => have k := prime_of_normalized_factor _ (m p); (isPrime_of_prime k).isMaximal k.ne_zero)
      fun p => w.mono (le_of_dvd (dvd_of_mem_normalizedFactors (m p)))
    rw [Finset.prod, Multiset.map_univ] at b c
    specialize P (normalizedFactors 𝔞)
    rw [Ideal.prod_normalizedFactors_eq_self (w.ne_bot h.one_lt)] at P
    obtain ⟨Q, _, ⟨rfl⟩⟩ := q.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    obtain ⟨g, k⟩ := exists_frob F Q
    rw [← hf Q g ‹_› a k, b.trans e] at k
    rw [← relNorm_eq_under k] at a c
    rw [P w, ← c, norm _ (away_relNorm.1 a)]
  let T := (fun 𝔞 => (art 𝔞, ψ 𝔞)) '' {𝔞 | Away r 𝔞}
  have inj : T.InjOn Prod.fst := by
    rintro _ ⟨𝔞, a : Away r 𝔞, rfl⟩ _ ⟨𝔟, b : Away r 𝔟, rfl⟩ (e : art 𝔞 = art 𝔟)
    obtain ⟨n, k⟩ := mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers (art 𝔟)))
    have k : art (𝔟 ^ n) = (art 𝔟)⁻¹ := by rw [← k]; simp [art, Multiset.map_nsmul, Multiset.prod_nsmul]
    have x := ker (a.mul (b.pow n)) (by simp [mul a (b.pow n), k, e])
    rw [← ker (b.mul (b.pow n)) (by simp [mul b (b.pow n), k]), h.mul a (b.pow n), h.mul b (b.pow n)] at x
    exact Prod.ext e (mul_right_cancel x)
  have fin : T.Finite := .of_finite_image (Set.toFinite _) inj
  have back : T.InjOn Prod.snd := Set.injOn_of_ncard_image_eq (hs := fin) <| (Set.ncard_image_le fin).antisymm <| by
    rw [← inj.ncard_image, Set.image_image Prod.snd]; exact (Set.ncard_le_card _).trans card
  refine ⟨r, art, ⟨h.one_lt, mul, fun {a} d p => ?_⟩, fun P g m w k => .trans ?_ (hf P g m w k)⟩
  · exact congr($(back ⟨_, away_span d, rfl⟩ ⟨⊤, away_top, rfl⟩ ((h.ray d p).trans h.top.symm)).1).trans (by simp [art, ← one_eq_top])
  · simp [art, normalizedFactors_irreducible (prime_of_isPrime (NeZero.ne (P.under (𝓞 F))) inferInstance).irreducible]

instance reciprocity : Reciprocity where
  exists_hecke F K _ _ _ _ _ _ _ χ := by
    obtain ⟨r, art, h, frob⟩ := exists_ray_isFrob F K
    obtain ⟨ψ, t, rad, c, e⟩ := (h.comp χ).exists_hecke
    exact ⟨ψ, t, rad, fun P g m w k => by rw [e _ ((c _).1 w), frob P g m ((c _).1 w) k]⟩

end GaussianFoundations.Artin
