-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ArtinReciprocity.NumbersWithLogarithms
import GaussianModel.Foundations.ArtinReciprocity.RayClassGroups

noncomputable section
namespace GaussianFoundations.Artin
open NumberField Ideal Cover
open scoped nonZeroDivisors Pointwise

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {𝔞 𝔟 : Ideal (𝓞 K)} {r : ℕ}

/-- Construction for first inequality used in `Artin.mem_conjIdeal`. -/
def conjIdeal (g : Gal(K/F)) := FractionalIdeal.ringEquivOfRingEquiv K K (MulSemiringAction.toRingEquiv _ (𝓞 K) g)

omit [NumberField F] in
theorem mem_conjIdeal {g : Gal(K/F)} {I} {x : K} : x ∈ conjIdeal g I ↔ ∃ y ∈ I, g y = x := by
  have e : (IsFractionRing.ringEquivOfRingEquiv (MulSemiringAction.toRingEquiv _ (𝓞 K) g) : K ≃+* K).toRingHom = g :=
    IsFractionRing.ringHom_ext (A := 𝓞 K) (IsFractionRing.ringEquivOfRingEquiv_algebraMap _)
  exact exists_congr fun y => and_congr_right' (DFunLike.congr_fun e y).congr_left

/-- Construction for first inequality used in `Artin.frac_smul`, `Artin.ideal_smul`. -/
scoped instance instMulDistribMulActionAlgEquivUnitsFractionalIdealRingOfIntegersNonZeroDivisors : MulDistribMulAction Gal(K/F) (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  smul g := Units.map (conjIdeal g).toMonoidHom
  one_smul _ := Units.ext (FractionalIdeal.ext fun _ => mem_conjIdeal.trans (by simp))
  mul_smul g h I := Units.ext (show conjIdeal _ I.1 = conjIdeal g (conjIdeal h I.1) by ext; simp [mem_conjIdeal])
  smul_mul _ := (Units.map _).map_mul
  smul_one _ := (Units.map _).map_one

omit [NumberField F] in
theorem mem_smul_ideal {g : Gal(K/F)} {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {x : K} : x ∈ (g • I).1 ↔ ∃ y ∈ I.1, g y = x := mem_conjIdeal

omit [NumberField F] in
theorem ideal_smul (g : Gal(K/F)) (a : Cover K) : ideal (g • a) = g • ideal a := by
  ext x
  simp only [mem_smul_ideal, coe_ideal, FractionalIdeal.mem_spanSingleton, exists_exists_eq_and, Algebra.smul_def, map_mul]
  exact (MulAction.surjective g).exists

open Classical in
/-- Construction for first inequality used in `Artin.coe_frac`, `Artin.frac_mul`. -/
def frac (𝔞 : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ := if h : 𝔞 = ⊥ then 1 else .mk0 𝔞 (by simpa)

theorem coe_frac (h : 𝔞 ≠ ⊥) : (frac 𝔞).1 = 𝔞 := by simp [frac, h]
theorem frac_mul (a : 𝔞 ≠ ⊥) (b : 𝔟 ≠ ⊥) : frac (𝔞 * 𝔟) = frac 𝔞 * frac 𝔟 := Units.ext (by simp [coe_frac, a, b])

omit [NumberField F] in
theorem frac_smul (g : Gal(K/F)) (h : 𝔞 ≠ ⊥) : frac (g • 𝔞) = g • frac 𝔞 := by
  ext x
  simp only [mem_smul_ideal, coe_frac h, coe_frac ((smul_ne_zero_iff_ne g).2 h), FractionalIdeal.mem_coeIdeal, exists_exists_and_eq_and]
  exact (MulAction.surjective g).exists.trans (exists_congr fun _ => and_congr_left' smul_mem_pointwise_smul_iff)

theorem ideal_eq_frac {a : Cover K} {b : 𝓞 K} (e : (a.x : K) = b) : ideal a = frac (span {b}) :=
  Units.ext (by rw [coe_ideal, coe_frac (by simpa [e] using a.x.ne_zero), FractionalIdeal.coeIdeal_span_singleton, e])

theorem Away.smul [IsGalois F K] (h : Away r 𝔞) (g : Gal(K/F)) : Away r (g • 𝔞) := by rwa [← away_relNorm (F := F), relNorm_smul, away_relNorm]

theorem Away.map {𝔞 : Ideal (𝓞 F)} (h : Away r 𝔞) : Away r (𝔞.map (algebraMap _ (𝓞 K))) := by
  rw [← away_relNorm (F := F), relNorm_algebraMap]; exact h.pow _

namespace Level
variable (L : Level F K)

/-- Construction for first inequality used in `Artin.Level.stable_D`, `Artin.Level.map_W_le`. -/
def D : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  carrier := {I | ∃ 𝔞 𝔟, Away L.r 𝔞 ∧ Away L.r 𝔟 ∧ frac 𝔞 / frac 𝔟 = I}
  one_mem' := ⟨⊤, ⊤, away_top, away_top, div_self' _⟩
  mul_mem' := by
    rintro _ _ ⟨_, _, a, b, rfl⟩ ⟨_, _, c, d, rfl⟩
    have l := L.one_lt
    exact ⟨_, _, a.mul c, b.mul d, by rw [frac_mul (a.ne_bot l) (c.ne_bot l), frac_mul (b.ne_bot l) (d.ne_bot l), mul_div_mul_comm]⟩
  inv_mem' := by rintro _ ⟨_, _, a, b, rfl⟩; exact ⟨_, _, b, a, (inv_div ..).symm⟩

theorem stable_D [IsGalois F K] : Stable Gal(K/F) L.D := by
  rintro g _ ⟨_, _, a, b, rfl⟩
  exact ⟨_, _, a.smul g, b.smul g, by rw [frac_smul g (a.ne_bot L.one_lt), frac_smul g (b.ne_bot L.one_lt), smul_div']⟩

theorem map_W_le : L.W.map ideal ≤ L.D := by
  rintro _ ⟨w, m, rfl⟩
  obtain ⟨a, b, e⟩ := (L.small m.1).mono (i := 1)
  have k (b : 𝓞 K) : Away L.r (span {1 + L.r * b}) := away_span (by simp)
  have f (b : 𝓞 K) := ideal_eq_frac (a := ⟨.mk0 _ (one_add_ne_zero L.one_lt b), 0, 0⟩) (b := 1 + L.r * b) (by simp)
  refine ⟨_, _, k (a + b), k b, div_eq_iff_eq_mul.2 ?_⟩
  rw [← f b, ← map_mul]
  exact (ideal_eq_frac (by simp [mul_def]; linear_combination e)).symm

theorem one_lt_pow : 1 < L.r ^ 6 := Nat.one_lt_pow (by decide) L.one_lt

theorem relIndex_W : (L.W.map ideal).relIndex L.D ≠ 0 := by
  have l := L.one_lt_pow
  have h : Ray (L.r ^ 6) fun 𝔞 => QuotientGroup.mk' (L.W.map ideal) (frac 𝔞) := by
    refine ⟨l, fun a b => by rw [frac_mul (a.ne_bot l) (b.ne_bot l), map_mul], fun {a} d p => (QuotientGroup.eq_one_iff _).2 ?_⟩
    have a0 := (away_span d).ne_zero l
    obtain ⟨v, e⟩ := p.exists_log a0
    exact ⟨⟨.mk0 _ a0, v, 0⟩, ⟨L.mem_U (mod_cast d) rfl, e⟩, ideal_eq_frac rfl⟩
  rw [← QuotientGroup.ker_mk' (L.W.map ideal), Subgroup.relIndex_ker]
  refine Nat.card_ne_zero.2 ⟨inferInstance, (h.finite.div h.finite).subset ?_⟩
  rintro _ ⟨_, ⟨𝔞, 𝔟, a, b, rfl⟩, rfl⟩
  exact ⟨_, ⟨𝔞, a.pow_right 6, rfl⟩, _, ⟨𝔟, b.pow_right 6, rfl⟩, rfl⟩

variable [IsGalois F K]

theorem descent (h : Away L.r 𝔞) (inv : ∀ g : Gal(K/F), g • frac 𝔞 = frac 𝔞) :
    ∃ 𝔠 : Ideal (𝓞 F), Away L.r 𝔠 ∧ 𝔠.map (algebraMap _ (𝓞 K)) = 𝔞 := by
  have mem (g : Gal(K/F)) {x} (m : x ∈ 𝔞) : g • x ∈ 𝔞 := by
    have := (frac_smul g (h.ne_bot L.one_lt)).trans (inv g)
    rw [Units.ext_iff, coe_frac (h.ne_bot L.one_lt), coe_frac ((h.smul g).ne_bot L.one_lt), FractionalIdeal.coeIdeal_inj] at this
    exact this ▸ smul_mem_pointwise_smul_iff.2 m
  refine ⟨𝔞.under _, (away_relNorm.2 h).mono (relNorm_le_comap _ _), map_comap_le.antisymm fun x m => ?_⟩
  obtain ⟨θ, hθ⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 L.int_θ
  choose b hb using fun g => (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 (L.int_b g)
  have e : L.r ^ 2 * x = ∑ g, b g * ∑ k : Gal(K/F), k • (θ * g • x) := RingOfIntegers.coe_injective <| by
    have (g : Gal(K/F)) (x : 𝓞 K) : algebraMap _ K (g • x) = g x := rfl
    rw [map_mul, ← L.expand (algebraMap _ K x)]
    simp only [map_sum, map_mul, this, hb, RingOfIntegers.coe_eq_algebraMap, hθ, tr, AddMonoidHom.mk'_apply, Finset.mul_sum, map_natCast, map_pow]
    congr! 2; ring
  obtain ⟨u, v, c⟩ := (h.pow_right 2).cast (R := 𝓞 K)
  rw [show x = u * x * algebraMap (𝓞 F) _ 𝔞.absNorm + v * (L.r ^ 2 * x) by simp at c ⊢; linear_combination -x * c, e]
  refine add_mem (mul_mem_left _ _ (mem_map_of_mem _ (by simpa using 𝔞.absNorm_mem)))
    (mul_mem_left _ _ (_root_.sum_mem fun g _ => mul_mem_left _ _ ?_))
  obtain ⟨t, e⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 F) (∑ k : Gal(K/F), k • (θ * g • x)) fun j : Gal(K/F) =>
    Finset.smul_sum.trans (Fintype.sum_equiv (.mulLeft j) _ _ fun _ => rfl)
  exact e ▸ mem_map_of_mem _ (mem_comap.2 (e ▸ _root_.sum_mem fun k _ => mem k (mul_mem_left _ _ (mem g m))))

theorem nrm_frac (h : Away L.r 𝔞) : nrm Gal(K/F) (frac 𝔞) = frac ((relNorm (𝓞 F) 𝔞).map (algebraMap _ (𝓞 K))) := by
  have l := L.one_lt
  have w : Away L.r (∏ g : Gal(K/F), g • 𝔞) := Finset.prod_induction _ _ (fun _ _ => Away.mul) (by simpa using away_top) fun g _ => h.smul g
  have e : nrm Gal(K/F) (frac 𝔞) = frac (∏ g : Gal(K/F), g • 𝔞) := Units.ext <| by
    simp only [nrm_apply, Units.coe_prod, ← frac_smul _ (h.ne_bot l), coe_frac ((h.smul _).ne_bot l), coe_frac (w.ne_bot l)]
    exact (map_prod (FractionalIdeal.coeIdealHom _ K) ..).symm
  obtain ⟨𝔠, _, f⟩ := L.descent w fun g => e ▸ smul_nrm g _
  have := congrArg (relNorm (𝓞 F)) f
  simp only [relNorm_algebraMap, map_prod, relNorm_smul, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
    ← IsGaloisGroup.card_eq_finrank' Gal(K/F) (𝓞 F) (𝓞 K)] at this
  rw [e, ← f, pow_left_injective Nat.card_pos.ne' this]

end Level

variable (F K) in
theorem first_inequality [IsGalois F K] [IsCyclic Gal(K/F)] : ∃ (r : ℕ) (B : Type) (_ : CommGroup B) (ψ : Ideal (𝓞 F) → B) (_ : Ray r ψ),
    (∀ 𝔞 : Ideal (𝓞 K), Away r 𝔞 → ψ (relNorm (𝓞 F) 𝔞) = 1) ∧ Nat.card Gal(K/F) ≤ (ψ '' {𝔞 | Away r 𝔞}).ncard := by
  obtain ⟨L⟩ : Nonempty (Level F K) := inferInstance
  obtain ⟨σ, gen⟩ := IsCyclic.exists_generator (α := Gal(K/F))
  have dvd := (L.card_dvd σ).trans
    (ambiguous σ ideal_smul L.stable_W L.stable_D L.map_W_le L.relIndex_W (L.hilbert90_W gen) (L.herbrand_units gen))
  set T := (L.W ⊓ (dif σ).ker).map ideal ⊔ L.D.map (nrm Gal(K/F))
  let ψ (𝔞 : Ideal (𝓞 F)) := QuotientGroup.mk' T (frac (𝔞.map (algebraMap _ (𝓞 K))))
  have l := L.one_lt_pow
  have h : Ray (L.r ^ 6) ψ := by
    refine ⟨l, fun a b => by simp only [ψ, Ideal.map_mul, frac_mul (a.map.ne_bot l) (b.map.ne_bot l), map_mul], fun d p => ?_⟩
    obtain ⟨w, m, e⟩ := L.exists_invariant σ d p
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨w, m, by rw [map_span, Set.image_singleton]; exact ideal_eq_frac e⟩)
  have one (𝔞 : Ideal (𝓞 K)) (a : Away L.r 𝔞) : ψ (relNorm (𝓞 F) 𝔞) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.mem_sup_right ⟨_, ⟨𝔞, ⊤, a, away_top, Units.ext (by simp [coe_frac])⟩, L.nrm_frac a⟩)
  refine ⟨_, _, _, ψ, h, fun 𝔞 a => one 𝔞 (a.dvd (dvd_pow_self _ (by decide))), ?_⟩
  rw [← QuotientGroup.ker_mk' T, Subgroup.relIndex_ker] at dvd
  suffices sub : ((L.D ⊓ (dif σ).ker).map (QuotientGroup.mk' T) : Set _) ⊆ ψ '' {𝔞 | Away (L.r ^ 6) 𝔞} from
    (Nat.le_of_dvd (Nat.card_pos_iff.2 ⟨inferInstance, h.finite.subset sub⟩) dvd).trans (Set.ncard_le_ncard sub h.finite)
  rintro _ ⟨I, ⟨⟨𝔞, 𝔟, a, b, e⟩, k⟩, rfl⟩
  obtain ⟨𝔡, f⟩ := dvd_iff_le.2 (map_le_of_le_comap (relNorm_le_comap (𝓞 F) 𝔟))
  have d := (away_mul.1 (f ▸ (away_relNorm.2 b).map)).2
  have l := L.one_lt
  have e : frac (𝔞 * 𝔡) = I * nrm Gal(K/F) (frac 𝔟) := by
    rw [L.nrm_frac b, f, frac_mul (a.ne_bot l) (d.ne_bot l), frac_mul (b.ne_bot l) (d.ne_bot l), ← e, ← mul_assoc, div_mul_cancel]
  obtain ⟨𝔠, c, f⟩ := L.descent (a.mul d) fun g => by rw [e, smul_mul', smul_nrm, smul_eq_self_of_mem_zpowers (gen g) ((dif_eq_one σ).1 k)]
  exact ⟨𝔠, c.pow_right 6, by
    simp only [ψ, f, e, L.nrm_frac b]; exact QuotientGroup.mk_mul_of_mem _ ((QuotientGroup.eq_one_iff _).1 (one 𝔟 b))⟩

end GaussianFoundations.Artin
