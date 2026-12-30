-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ArtinReciprocity.RayClassGroups

namespace GaussianFoundations.Artin
open NumberField Ideal UniqueFactorizationMonoid
open scoped IsMulCommutative Pointwise

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {r : ℕ}

theorem isMaximal_of_prime {𝔮 : Ideal (𝓞 F)} (h : 𝔮.absNorm.Prime) : 𝔮.IsMaximal :=
  (isPrime_of_irreducible_absNorm h).isMaximal fun e => h.ne_zero (by simp [e])

theorem frob_iff [IsGalois F K] {g : Gal(K/F)} {P : Ideal (𝓞 K)} : IsArithFrobAt (𝓞 F) g P ↔ ∀ x, g • x - x ^ (P.under (𝓞 F)).absNorm ∈ P := .rfl

theorem relNorm_eq_under {P : Ideal (𝓞 K)} [P.IsMaximal] (h : ∀ x, x - x ^ (P.under (𝓞 F)).absNorm ∈ P) :
    relNorm (𝓞 F) P = P.under (𝓞 F) := by
  let := Ideal.Quotient.field P
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  have l : 1 < (P.under (𝓞 F)).absNorm := HeightOneSpectrum.one_lt_absNorm ⟨P.under (𝓞 F), inferInstance, NeZero.ne _⟩
  have d : P.absNorm - 1 ∣ (P.under (𝓞 F)).absNorm - 1 := by
    rw [show P.absNorm = Fintype.card (𝓞 K ⧸ P) from Nat.card_eq_fintype_card (α := 𝓞 K ⧸ P), ← FiniteField.forall_pow_eq_one_iff]
    intro x
    obtain ⟨y, e⟩ := Ideal.Quotient.mk_surjective x.1
    rw [← mul_eq_right (b := x), ← pow_succ, Nat.sub_add_cancel l.le, Units.ext_iff, Units.val_pow_eq_pow_val, ← e]
    exact (Ideal.Quotient.eq.2 (h y)).symm
  obtain ⟨c, e⟩ : P.under (𝓞 F) ∣ relNorm (𝓞 F) P := dvd_iff_le.2 (relNorm_le_comap _ P)
  have le := (tsub_le_tsub_iff_right l.le).1 (Nat.le_of_dvd (by omega) d)
  have z := mt absNorm_eq_zero_iff.1 (NeZero.ne P)
  rw [← absNorm_relNorm (𝓞 F) _ P, e, map_mul] at le z
  rw [e, absNorm_eq_one_iff.1 (le_antisymm (by nlinarith) (Nat.pos_of_ne_zero (right_ne_zero_of_mul z))), mul_top]

/-- Predicate for frobenius artin map used in `Artin.exists_isFrob`, `Artin.IsFrob.exists_field`. -/
def IsFrob [IsGalois F K] (r : ℕ) (f : Ideal (𝓞 F) → Gal(K/F)) : Prop :=
  ∀ (P : Ideal (𝓞 K)) (g : Gal(K/F)), P.IsMaximal → Away r (P.under (𝓞 F)) → IsArithFrobAt (𝓞 F) g P → f (P.under (𝓞 F)) = g

variable [IsGalois F K]

variable (F) in
theorem exists_frob (P : Ideal (𝓞 K)) [P.IsMaximal] : ∃ g : Gal(K/F), IsArithFrobAt (𝓞 F) g P := IsArithFrobAt.exists_of_isInvariant ..

variable (F K) in
theorem exists_isFrob [IsMulCommutative Gal(K/F)] : ∃ r > 0, ∃ f : Ideal (𝓞 F) → Gal(K/F), IsFrob r f := by
  have (g : Gal(K/F)) : ∃ r : ℕ, 0 < r ∧ ∀ P : Ideal (𝓞 K), g ∈ P.inertia _ → g ≠ 1 → (r : 𝓞 K) ∈ P := by
    by_cases! h : ∀ x : 𝓞 K, g • x = x
    · exact ⟨1, one_pos, fun _ _ n => (n (IsGaloisGroup.faithful (𝓞 F) (B := 𝓞 K) |>.eq_of_smul_eq_smul (by simpa using h))).elim⟩
    obtain ⟨x, n⟩ := h
    exact ⟨(span {g • x - x}).absNorm, Nat.pos_of_ne_zero (by simpa [sub_eq_zero]),
      fun P m _ => P.span_singleton_le_iff_mem.2 (m x) (absNorm_mem _)⟩
  choose r pos mem using this
  let S (p) (g : Gal(K/F)) := ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ P.under (𝓞 F) = p ∧ IsArithFrobAt (𝓞 F) g P
  refine ⟨∏ g, r g, Finset.prod_pos fun g _ => pos g, fun p => Classical.epsilon (S p), fun P g m a h => ?_⟩
  obtain ⟨Q, _, e, k⟩ := Classical.epsilon_spec (p := S _) ⟨g, P, m, rfl, h⟩
  obtain ⟨τ, e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 K) Gal(K/F) Q P e
  have k := k.conj τ
  rw [← e, mul_inv_cancel_comm] at k
  by_contra n
  exact (a.dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ _))).notMem IsPrime.ne_top'
    (by simpa using mem _ P (k.mul_inv_mem_inertia h) (mt mul_inv_eq_one.1 n))

omit [IsGalois F K] in
theorem exists_compositum (M : ℕ) [NeZero M] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
    (_ : IsScalarTower F K L) (_ : IsGalois F L) (ζ : L), IsPrimitiveRoot ζ M := by
  let C := CyclotomicField M K
  let L := IntermediateField.normalClosure F C (AlgebraicClosure C)
  let i : K →ₐ[F] L := (IsScalarTower.toAlgHom F C L).comp (IsScalarTower.toAlgHom F K C)
  let := i.toRingHom.toAlgebra
  exact ⟨L, inferInstance, .of_module_finite F _, inferInstance, this, @IsScalarTower.of_algebraMap_eq F K L _ _ _ _ this _ fun x => (i.commutes x).symm,
    {}, _, (IsCyclotomicExtension.zeta_spec M K C).map_of_injective (algebraMap C L).injective⟩

theorem IsFrob.exists_field {f : Ideal (𝓞 F) → Gal(K/F)} (hf : IsFrob r f) {M : ℕ} [NeZero M] (H : Submonoid (Gal(K/F) × ZMod M)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E), ∀ p : Ideal (𝓞 F), p.IsMaximal → Away r p → Away M p →
      ((f p, (p.absNorm : ZMod M)) ∈ H ↔ ∃ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal ∧ relNorm (𝓞 F) 𝔭 = p) := by
  obtain ⟨L, _, _, _, _, _, _, ζ, hζ⟩ := exists_compositum (F := F) (K := K) M
  let ρ : Gal(L/F) →* Gal(K/F) × ZMod M := (AlgEquiv.restrictNormalHom K).prod ((Units.coeHom _).comp (hζ.autToPow F))
  have val (P : Ideal (𝓞 L)) [P.IsMaximal] {p} (e : P.under (𝓞 F) = p) (a : Away r p) (b : Away M p) {γ} (h : IsArithFrobAt (𝓞 F) γ P) :
      ρ γ = (f p, (p.absNorm : ZMod M)) := by
    subst e
    refine Prod.ext ?_ ?_
    · rw [← under_under (B := 𝓞 K) P] at a ⊢
      refine (hf _ _ inferInstance a (frob_iff.2 fun x => ?_)).symm
      have : algebraMap _ (𝓞 L) ((ρ γ).1 • x) = γ • algebraMap _ (𝓞 L) x := RingOfIntegers.ext (γ.restrictNormal_commutes K x)
      rw [under_under, mem_comap, map_sub, map_pow, this]; exact h _
    have e : γ ζ = ζ ^ (P.under (𝓞 F)).absNorm :=
      congrArg (algebraMap (𝓞 L) L) (h.apply_of_pow_eq_one hζ.toInteger_isPrimitiveRoot.pow_eq_one (by simpa using b.notMem IsPrime.ne_top') :)
    rw [← hζ.autToPow_spec F γ, (hζ.isOfFinOrder (NeZero.ne M)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at e
    simpa [ρ] using e
  let E := IntermediateField.fixedField (Subgroup.closure (H.comap ρ : Set Gal(L/F)))
  have mem (γ) : ρ γ ∈ H ↔ γ ∈ E.fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_fixedField, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite, Submonoid.closure_eq]; rfl
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun p _ a b => ⟨fun m => ?_, fun ⟨𝔭, _, e⟩ => ?_⟩⟩
  · obtain ⟨P, _, ⟨e⟩⟩ := p.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L)
    obtain ⟨γ, h⟩ := exists_frob F P
    rw [← val P e.symm a b h, mem] at m
    refine ⟨P.under _, inferInstance, (relNorm_eq_under fun x => ?_).trans ((under_under P).trans e.symm)⟩
    have : algebraMap _ (𝓞 L) (x : 𝓞 E) = γ • algebraMap _ (𝓞 L) x := RingOfIntegers.ext (m x.1).symm
    rw [under_under, mem_comap, map_sub, this, map_pow]; exact h _
  obtain ⟨P, _, ⟨o⟩⟩ := 𝔭.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L)
  obtain ⟨γ, h⟩ := exists_frob E P
  have u : P.under (𝓞 F) = p := by
    rw [← under_under (B := 𝓞 E), ← o]; exact (IsMaximal.eq_of_le ‹_› IsPrime.ne_top' (e ▸ relNorm_le_comap _ 𝔭)).symm
  rw [frob_iff, ← o, ← absNorm_relNorm (𝓞 F), e, ← u] at h
  rw [← val P u a b (γ := γ.restrictScalars F) h, mem]
  exact γ.commutes

end GaussianFoundations.Artin
