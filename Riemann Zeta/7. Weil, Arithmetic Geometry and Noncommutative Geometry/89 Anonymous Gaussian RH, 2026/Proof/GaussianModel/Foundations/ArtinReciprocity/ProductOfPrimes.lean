import GaussianModel.Foundations.ArtinReciprocity.FrobeniusArtinMap
import GaussianModel.Foundations.ArtinReciprocity.DirichletRayClassCharacters

namespace GaussianFoundations.Artin
open NumberField Ideal Filter

theorem frequently_roots {ι : Type} [Finite ι] {n : ℕ} (hn : 0 < n) (N D k : ι → ℕ) (hN : ∀ i, 0 < N i) (hD : ∀ i, 0 < D i) :
    ∃ᶠ ℓ in atTop, ℓ.Prime ∧ ∃ c : ZMod ℓ, IsPrimitiveRoot c n ∧ ∀ i, ∃ a, N i * a ^ D i = c ^ k i := by
  obtain ⟨T, _, _, ζ, β, hζ, hβ⟩ : ∃ (T : Type) (_ : Field T) (_ : NumberField T) (ζ : 𝓞 T) (β : ι → 𝓞 T),
      IsPrimitiveRoot ζ n ∧ ∀ i, β i ^ D i = N i * ζ ^ k i := by
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
    choose β hβ using fun i => IsAlgClosed.exists_pow_nat_eq (N i * ζ ^ k i) (hD i)
    have int (i) : IsIntegral ℤ (β i) := .of_pow (hD i) (by simpa [hβ] using ((hζ.isIntegral hn).pow (k i)).nsmul (N i))
    let T := IntermediateField.adjoin ℚ (insert ζ (Set.range β))
    have : NumberField T := { to_finiteDimensional := IntermediateField.finiteDimensional_adjoin <| by
                                rintro _ (rfl | ⟨i, rfl⟩); exacts [(hζ.isIntegral hn).tower_top, (int i).tower_top] }
    let j := (algebraMap T ℂ).comp (algebraMap (𝓞 T) T)
    have inj : Function.Injective j := Subtype.val_injective.comp RingOfIntegers.coe_injective
    have lift {x} (m : x ∈ insert ζ (Set.range β)) (h : IsIntegral ℤ x) : ∃ y, j y = x :=
      ⟨⟨⟨x, IntermediateField.subset_adjoin _ _ m⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 h⟩, rfl⟩
    obtain ⟨z, hz⟩ := lift (.inl rfl) (hζ.isIntegral hn)
    choose b hb using fun i => lift (.inr ⟨i, rfl⟩) (int i)
    exact ⟨T, _, this, z, b, .of_map_of_injective (hz ▸ hζ) inj, fun i => inj (by simp [hz, hb, hβ])⟩
  refine frequently_atTop.2 fun B => ?_
  obtain ⟨C, hC⟩ := Finite.exists_le N
  obtain ⟨𝔮, p, l, -⟩ := (ray_absNorm (F := T) one_lt_two).exists_prime away_top (B + C + n)
  have := isMaximal_of_prime p
  have := Fact.mk p
  let := Fintype.ofFinite (𝓞 T ⧸ 𝔮)
  have j : 𝓞 T →+* ZMod 𝔮.absNorm := (ZMod.ringEquivOfPrime (𝓞 T ⧸ 𝔮) p Fintype.card_eq_nat_card).symm.toRingHom.comp (Ideal.Quotient.mk 𝔮)
  have nz {m : ℕ} (a : 0 < m) (b : m < 𝔮.absNorm) := mt (ZMod.natCast_eq_zero_iff ..).1 (Nat.not_dvd_of_pos_of_lt a b)
  have := NeZero.mk (nz hn (by omega))
  refine ⟨_, by omega, p, (j ζ)⁻¹, .inv (Polynomial.isRoot_cyclotomic_iff.1 ?_), fun i => ⟨(j (β i))⁻¹, ?_⟩⟩
  · simpa using (hζ.isRoot_cyclotomic hn).map (f := j)
  · rw [inv_pow, ← map_pow, hβ, map_mul, map_natCast, mul_inv, mul_inv_cancel_left₀ (nz (hN i) (by grind)), map_pow, inv_pow]

variable {F K B : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] [CommMonoid B] {r : ℕ}
  {f : Ideal (𝓞 F) → Gal(K/F)} {ψ : Ideal (𝓞 F) → B} (hf : IsFrob r f) (hψ : Ray r ψ)
include hf hψ

theorem cross {M n : ℕ} [NeZero M] (hn : 0 < n) {g : Gal(K/F)} {c : ZMod M} (hc : IsPrimitiveRoot c n) (hg : g ^ n = 1) :
    ∃ S : Submonoid (Ideal (𝓞 F)), (∃ D > 0, ∀ 𝔞, 𝔞 ^ D ∈ S) ∧
      (∀ p (k : ℕ), p.IsMaximal → Away r p → f p = g ^ k → p.absNorm = c ^ k → p ∈ S) ∧
      ∀ 𝔞 ∈ S, ∀ k ℓ : ℕ, 0 < ℓ → Away r 𝔞 → Away ℓ 𝔞 → 𝔞.absNorm = c ^ k →
        ∃ q, q.IsMaximal ∧ Away r q ∧ f q = g ^ k ∧ ψ q = ψ 𝔞 ∧ (q.absNorm : ZMod ℓ) = 𝔞.absNorm := by
  obtain ⟨E, _, _, _, hE⟩ := hf.exists_field (.powers (g, c))
  have away {𝔞 : Ideal (𝓞 F)} {k : ℕ} (e : 𝔞.absNorm = c ^ k) : Away M 𝔞 := (ZMod.isUnit_iff_coprime ..).1 (e ▸ (hc.isUnit hn.ne').pow k)
  refine ⟨MonoidHom.mrange (relNorm (𝓞 F) (S := 𝓞 E)), ⟨_, Module.finrank_pos, fun 𝔞 => ⟨_, relNorm_algebraMap _ 𝔞⟩⟩,
    fun p k m a e e' => ((hE p m a (away e')).1 ⟨k, by simp [e, e']⟩).imp fun _ => And.right, ?_⟩
  rintro _ ⟨𝔞, rfl⟩ k ℓ pos a b e
  have h := (hψ.relNorm E).mono (dvd_mul_right r (M * ℓ)) (mul_pos hψ.one_lt.pos (mul_pos (NeZero.pos M) pos))
  obtain ⟨𝔮, p, -, w, eq⟩ := (h.prod (ray_absNorm h.one_lt)).exists_prime ((away_relNorm (F := F)).1 (a.mul_right ((away e).mul_right b))) 0
  have m := isMaximal_of_prime p
  rw [Prod.mk.injEq, ZMod.natCast_eq_natCast_iff, ← absNorm_relNorm (𝓞 F) _ 𝔞] at eq
  rw [← absNorm_relNorm (𝓞 F) _ 𝔮] at eq p
  have w := ((away_relNorm (F := F)).2 w).dvd (dvd_mul_right ..)
  have e := ((ZMod.natCast_eq_natCast_iff ..).2 (eq.2.of_mul_left _ |>.of_mul_right _)).trans e
  refine ⟨_, isMaximal_of_prime p, w, ?_, eq.1, (ZMod.natCast_eq_natCast_iff ..).2 (eq.2.of_mul_left _ |>.of_mul_left _)⟩
  obtain ⟨i, hi⟩ := (hE _ (isMaximal_of_prime p) w (away e)).2 ⟨𝔮, m, rfl⟩
  simp only [Prod.pow_mk, Prod.mk.injEq, e, (hc.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq, ← hc.eq_orderOf] at hi
  exact hi.1.symm.trans (pow_eq_pow_of_modEq hi.2 hg)

theorem move {p : Ideal (𝓞 F)} (m : p.IsMaximal) (w : Away r p) : ∃ D > 0, ∀ᶠ ℓ in atTop, ℓ.Prime → ∀ a : ZMod ℓ,
    IsUnit (p.absNorm * a ^ D) → ∃ q, q.IsMaximal ∧ Away r q ∧ f q = f p ∧ ψ q = ψ p ∧ q.absNorm = p.absNorm * a ^ D := by
  have l : 1 < p.absNorm := HeightOneSpectrum.one_lt_absNorm ⟨p, inferInstance, NeZero.ne _⟩
  obtain ⟨n, hn, hg⟩ := (isOfFinOrder_of_finite (f p)).exists_pow_eq_one
  obtain ⟨M, _, hc⟩ : ∃ M, NeZero M ∧ IsPrimitiveRoot (p.absNorm : ZMod M) n := by
    have pos {i} (h : 0 < i) := Nat.sub_pos_of_lt (Nat.one_lt_pow h.ne' l)
    have k (M i) : (p.absNorm : ZMod M) ^ i = 1 ↔ M ∣ p.absNorm ^ i - 1 := by
      simp [← ZMod.natCast_eq_zero_iff, Nat.one_le_pow _ _ l.pos, sub_eq_zero]
    exact ⟨_, ⟨(pos hn).ne'⟩, .mk_of_lt _ hn ((k ..).2 dvd_rfl) fun i a b => mt (k ..).1
      (Nat.not_dvd_of_pos_of_lt (pos a) (Nat.sub_lt_sub_right (Nat.one_le_pow _ _ l.pos) (Nat.pow_lt_pow_right l b)))⟩
  obtain ⟨S, ⟨D, pos, hD⟩, mem, hS⟩ := cross hf hψ hn hc hg
  refine ⟨Module.finrank ℤ (𝓞 F) * D, mul_pos Module.finrank_pos pos, (eventually_gt_atTop (r * M)).mono fun ℓ lt hℓ a u => ?_⟩
  have := Fact.mk hℓ
  obtain ⟨b, e, k⟩ := Nat.chineseRemainder (Nat.coprime_of_lt_prime (mul_ne_zero hψ.one_lt.ne_bot (NeZero.ne M)) lt hℓ) a.val 1
  have wb := away_natCast (F := F) ((k.of_mul_right _).gcd_eq.trans r.gcd_one_left)
  have N : ((p * span {(b : 𝓞 F)} ^ D).absNorm : ZMod ℓ) = p.absNorm * a ^ (Module.finrank ℤ (𝓞 F) * D) := by
    simp [absNorm_span_natCast, -absNorm_span_singleton, (ZMod.natCast_eq_natCast_iff ..).2 e, pow_mul]
  have := hS _ (S.mul_mem (mem p 1 m w (by simp) (by simp)) (hD (span {(b : 𝓞 F)}))) 1 ℓ hℓ.pos (w.mul (wb.pow D))
    ((ZMod.isUnit_iff_coprime ..).1 (N ▸ u))
    (by simp [absNorm_span_natCast, -absNorm_span_singleton, (ZMod.natCast_eq_natCast_iff ..).2 (k.of_mul_left _)])
  rwa [N, pow_one, hψ.mul w (wb.pow D), hψ.pow wb, hψ.ray (by simpa using map_dvd (Int.castRingHom (𝓞 F)) (k.of_mul_right _).symm.dvd)
    (fun φ => by simpa [pos_iff_ne_zero] using wb.ne_zero hψ.one_lt), one_pow, mul_one] at this

open scoped IsMulCommutative in
theorem exists_prime_prod [IsCyclic Gal(K/F)] {ι : Type} [Fintype ι] {p : ι → Ideal (𝓞 F)} (m : ∀ i, (p i).IsMaximal) (w : ∀ i, Away r (p i)) :
    ∃ q, q.IsMaximal ∧ Away r q ∧ f q = ∏ i, f (p i) ∧ ψ q = ∏ i, ψ (p i) := by
  obtain ⟨σ, gen⟩ := IsCyclic.exists_monoid_generator (α := Gal(K/F))
  obtain ⟨n, hn, hσ⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
  choose k hk using fun i => gen (f (p i))
  choose D pos hD using fun i => move hf hψ (m i) (w i)
  obtain ⟨ℓ, ⟨hℓ, c, hc, e⟩, h⟩ := ((frequently_roots hn (fun i => (p i).absNorm) D k
    (fun i => Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.1 (NeZero.ne _))) pos).and_eventually (eventually_all.2 hD)).exists
  have := Fact.mk hℓ
  choose a e using e
  choose q m w fq ψq N using fun i => h i hℓ (a i) (e i ▸ (hc.isUnit hn.ne').pow _)
  obtain ⟨S, -, mem, hS⟩ := cross hf hψ hn hc hσ
  have P (s : Finset ι) : Away r (∏ i ∈ s, q i) ∧ ψ (∏ i ∈ s, q i) = ∏ i ∈ s, ψ (p i) := by
    induction s using Finset.cons_induction with
    | empty => simp [away_top, hψ.top]
    | cons i s _ ih => simp [(w i).mul ih.1, hψ.mul (w i) ih.1, ih.2, ψq]
  obtain ⟨𝔮, a, b, c, d, -⟩ := hS _ (S.prod_mem fun i _ => mem _ (k i) (m i) (w i) ((fq i).trans (hk i).symm) ((N i).trans (e i)))
    (∑ i, k i) 1 one_pos (P .univ).1 (Nat.coprime_one_right _) (by simp [N, e, Finset.prod_pow_eq_pow_sum])
  exact ⟨𝔮, a, b, by simp [c, ← hk, Finset.prod_pow_eq_pow_sum], d.trans (P _).2⟩

end GaussianFoundations.Artin
