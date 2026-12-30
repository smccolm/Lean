-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ArtinReciprocity.CongruenceSubgroup
import GaussianModel.Foundations.ArtinReciprocity.LatticeHerbrandQuotient

noncomputable section
namespace GaussianFoundations.Artin
open NumberField Complex ComplexEmbedding ComplexConjugate Finset
open scoped nonZeroDivisors

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- Construction for numbers with logarithms used in `Artin.Cover.nrm_def`, `Artin.smul_embedding`. -/
scoped instance instMulActionAlgEquivRingHomComplex : MulAction Gal(K/F) (K →+* ℂ) where
  smul g φ := φ.comp (g⁻¹ : Gal(K/F))
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [NumberField F] [NumberField K] in
@[simp] theorem smul_embedding (g : Gal(K/F)) (φ : K →+* ℂ) (x : K) : (g • φ) x = φ (g⁻¹ x) := rfl
omit [NumberField F] [NumberField K] in
@[simp] theorem conjugate_smul (g : Gal(K/F)) (φ : K →+* ℂ) : conjugate (g • φ) = g • conjugate φ := rfl

scoped instance instIsCancelSMulAlgEquivRingHomComplex : IsCancelSMul Gal(K/F) (K →+* ℂ) where
  right_cancel' _ _ φ e := inv_injective (AlgEquiv.ext fun x => φ.injective congr($e x))

variable (K) in
/-- Structure for numbers with logarithms with fields `x`, `v`, `k`. See `Artin.Level.log_eq`. -/
@[ext] structure Cover where
  /-- Field of `Cover` used by `Artin.Cover.mul_def`, `Artin.Cover.inv_def`. -/
  x : Kˣ
  /-- Field of `Cover` used by `Artin.Cover.inv_def`, `Artin.Cover.mul_def`. -/
  v : (K →+* ℂ) → ℝ
  /-- Field of `Cover` used by `Artin.Cover.mul_def`, `Artin.Cover.inv_def`. -/
  k : ℤ

namespace Cover

instance : CommGroup (Cover K) where
  mul a b := ⟨a.x * b.x, a.v + b.v, a.k + b.k⟩
  one := ⟨1, 0, 0⟩
  inv a := ⟨a.x⁻¹, -a.v, -a.k⟩
  mul_assoc _ _ _ := Cover.ext (mul_assoc ..) (add_assoc ..) (add_assoc ..)
  one_mul _ := Cover.ext (one_mul _) (zero_add _) (zero_add _)
  mul_one _ := Cover.ext (mul_one _) (add_zero _) (add_zero _)
  inv_mul_cancel _ := Cover.ext (inv_mul_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  mul_comm _ _ := Cover.ext (mul_comm ..) (add_comm ..) (add_comm ..)

omit [NumberField K] in
theorem mul_def (a b : Cover K) : a * b = ⟨a.x * b.x, a.v + b.v, a.k + b.k⟩ := rfl
omit [NumberField K] in
theorem one_def : (1 : Cover K) = ⟨1, 0, 0⟩ := rfl
omit [NumberField K] in
theorem inv_def (a : Cover K) : a⁻¹ = ⟨a.x⁻¹, -a.v, -a.k⟩ := rfl

instance : MulDistribMulAction Gal(K/F) (Cover K) where
  smul g a := ⟨g • a.x, fun φ => a.v (g⁻¹ • φ), a.k⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul g a b := Cover.ext (smul_mul' g a.x b.x) rfl rfl
  smul_one g := Cover.ext (smul_one (N := Kˣ) g) rfl rfl

omit [NumberField F] [NumberField K] in
theorem smul_def (g : Gal(K/F)) (a : Cover K) : g • a = ⟨g • a.x, fun φ => a.v (g⁻¹ • φ), a.k⟩ := rfl

theorem nrm_def (a : Cover K) :
    nrm Gal(K/F) a = ⟨nrm Gal(K/F) a.x, ∑ g : Gal(K/F), fun φ => a.v (g⁻¹ • φ), ∑ _g : Gal(K/F), a.k⟩ := by
  simp only [nrm_apply]
  induction (univ : Finset Gal(K/F)) using Finset.cons_induction with
  | empty => rfl
  | cons g S _ ih => simp only [prod_cons, sum_cons, ih]; rfl

/-- Construction for numbers with logarithms used in `Artin.Cover.coe_ideal`, `Artin.Cover.ideal_eq_one`. -/
def ideal : Cover K →* (FractionalIdeal (𝓞 K)⁰ K)ˣ := (toPrincipalIdeal (𝓞 K) K).comp (.mk' x fun _ _ => rfl)

theorem coe_ideal (a : Cover K) : (ideal a).1 = .spanSingleton _ (a.x : K) := coe_toPrincipalIdeal _

theorem ideal_eq_one {a : Cover K} : ideal a = 1 ↔ ∃ u : (𝓞 K)ˣ, (u : K) = a.x := by
  rw [eq_comm, Units.ext_iff, coe_ideal, Units.val_one, ← FractionalIdeal.spanSingleton_one, FractionalIdeal.spanSingleton_eq_spanSingleton]
  simp [Units.smul_def, Algebra.smul_def]

end Cover

omit [NumberField K] in
@[simp] theorem complexValue_zero₂ (φ : K →+* ℂ) : cx 0 φ = 0 := by apply Complex.ext <;> simp [cx]
omit [NumberField K] in
theorem complexValue_add (v w) (φ : K →+* ℂ) : cx (v + w) φ = cx v φ + cx w φ := by apply Complex.ext <;> simp [cx] <;> ring
omit [NumberField K] in
theorem complexValue_neg (v) (φ : K →+* ℂ) : cx (-v) φ = -cx v φ := by apply Complex.ext <;> simp [cx] <;> ring
omit [NumberField K] in
theorem cx_conjugate_eq_conj (v) (φ : K →+* ℂ) : cx v (conjugate φ) = conj (cx v φ) := by apply Complex.ext <;> simp [cx, conjugate, add_comm]

namespace Level
open Cover
variable (L : Level F K) {σ : Gal(K/F)}

/-- Construction for numbers with logarithms used in `Artin.Level.stable_W`, `Artin.Level.hilbert90_W`. -/
def W : Subgroup (Cover K) where
  carrier := {a | a.x ∈ L.U ∧ ∀ φ, exp (cx a.v φ) = φ a.x}
  one_mem' := by simp [one_def]
  mul_mem' a b := ⟨mul_mem a.1 b.1, by simp [Cover.mul_def, complexValue_add, exp_add, a.2, b.2]⟩
  inv_mem' a := ⟨L.U.inv_mem a.1, by simp [Cover.inv_def, complexValue_neg, exp_neg, a.2]⟩

theorem stable_W : Stable Gal(K/F) L.W := fun g _ h => ⟨L.stable_U g _ h.1, fun φ => h.2 (g⁻¹ • φ)⟩

theorem mem_U {a : 𝓞 K} {x : Kˣ} (d : (L.r ^ 6 : 𝓞 K) ∣ a - 1) (e : (x : K) = a) : x ∈ L.U :=
  have ⟨b, h⟩ := d
  L.mem_Λ ⟨b, 0, by simp [e, eq_add_of_sub_eq h]⟩

theorem exists_fixed {t : 𝓞 F} (d : ((L.r ^ 6 : ℕ) : 𝓞 F) ∣ t - 1) : ∃ x ∈ L.U, (x : K) = algebraMap F K t := by
  have d : (L.r ^ 6 : 𝓞 K) ∣ algebraMap _ _ t - 1 := by simpa using map_dvd (algebraMap _ (𝓞 K)) d
  refine ⟨.mk0 (algebraMap _ (𝓞 K) t : K) ?_, L.mem_U d rfl, rfl⟩
  obtain ⟨b, h⟩ := d
  exact Small.ne_zero L.one_lt (Small.mono (j := 6) ⟨b, 0, by simp [eq_add_of_sub_eq h]⟩)

omit [NumberField F] [NumberField K] in
theorem smul_comp (g : Gal(K/F)) (φ : K →+* ℂ) : (g • φ).comp (algebraMap F K) = φ.comp (algebraMap F K) := by ext; simp

theorem exists_invariant (σ : Gal(K/F)) {t : 𝓞 F} (d : ((L.r ^ 6 : ℕ) : 𝓞 F) ∣ t - 1) (p : Pos (t : F)) :
    ∃ a ∈ L.W ⊓ (dif σ).ker, (a.x : K) = algebraMap F K t := by
  obtain ⟨x, m, e⟩ := L.exists_fixed d
  obtain ⟨c, hc⟩ := p.exists_log fun z => x.ne_zero (by rw [e, z, map_zero])
  exact ⟨⟨x, fun φ => c (φ.comp (algebraMap F K)), 0⟩, ⟨⟨m, fun φ => e ▸ hc (φ.comp _)⟩,
    (dif_eq_one σ).2 (by ext <;> simp [Cover.smul_def, smul_comp, e])⟩, e⟩

theorem hilbert90_W [IsGalois F K] (gen : ∀ g, g ∈ Subgroup.zpowers σ) : L.W ⊓ (nrm Gal(K/F)).ker ≤ L.W.map (dif σ) := by
  rintro a ⟨⟨m, ex⟩, h : _ = _⟩
  rw [nrm_def, one_def, Cover.mk.injEq] at h
  obtain ⟨y, my, ey⟩ := L.hilbert90 gen m h.1
  obtain ⟨b, hb⟩ := exists_primitive gen a.v fun φ => by simpa using congrFun h.2.1 φ
  let u (φ : K →+* ℂ) := φ y / exp (cx b φ)
  have step (φ) : u (σ⁻¹ • φ) = u φ := by
    have e := ex φ
    rw [show cx a.v φ = cx b φ - cx b (σ⁻¹ • φ) by apply Complex.ext <;> simp [cx, ← hb] <;> ring, ← ey] at e
    simp [exp_sub, dif_apply, div_eq_div_iff] at e
    simp [u, div_eq_div_iff]; linear_combination e
  have desc (φ : K →+* ℂ) : u (lift K (φ.comp (algebraMap F K))) = u φ := by
    obtain ⟨g, e⟩ := exists_comp_symm_eq_of_comp_eq (k := F) φ _ (lift_comp_algebraMap (K := K) _).symm
    obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 (Subgroup.zpowers_inv (g := σ) ▸ gen g)
    rw [← e]; clear e; show u (σ⁻¹ ^ i • φ) = _
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', mul_smul, step, ih]
  have uc (ψ : F →+* ℂ) : u (lift K (conjugate ψ)) = conj (u (lift K ψ)) := by
    rw [show conjugate ψ = (conjugate (lift K ψ)).comp (algebraMap F K) by ext; simp, desc]
    simp [u, cx_conjugate_eq_conj, exp_conj]
  have u0 (φ) : u φ ≠ 0 := by simp [u]
  obtain ⟨t, d, p⟩ := exists_signs (pow_pos L.one_lt.pos 6) (fun φ : F →+* ℝ => (u (lift K (ofRealHom.comp φ))).re) fun φ z => by
    have := uc (ofRealHom.comp φ)
    rw [show conjugate (ofRealHom.comp φ) = ofRealHom.comp φ from RingHom.ext fun _ => conj_ofReal _] at this
    exact u0 _ (Complex.ext z (conj_eq_iff_im.1 this.symm))
  obtain ⟨x, mx, e⟩ := L.exists_fixed d
  have t0 : (t : F) ≠ 0 := fun z => x.ne_zero (by rw [e, z, map_zero])
  obtain ⟨c, hc⟩ := exists_log (fun ψ : F →+* ℂ => ψ t * u (lift K ψ)) (by simp [uc]) (fun ψ => mul_ne_zero ((map_ne_zero ψ).2 t0) (u0 _))
    (by simpa using p)
  refine ⟨⟨x * y, (fun φ => c (φ.comp (algebraMap F K))) + b, 0⟩, ⟨mul_mem mx my, fun φ => ?_⟩, ?_⟩
  · rw [complexValue_add, exp_add]
    exact (congrArg (· * _) (hc (φ.comp _))).trans (by rw [desc]; simp [u, e, mul_assoc])
  have : a.k = 0 := by simpa using h.2.2
  ext <;> simp [dif_apply, div_eq_mul_inv, Cover.mul_def, Cover.inv_def, Cover.smul_def, smul_comp, e, ← hb, ← ey, this]
  · field_simp [(map_ne_zero (algebraMap F K)).2 t0]
  · ring

theorem log_eq {a : Cover K} (h : a ∈ L.W) (φ : K →+* ℂ) : Real.log ‖φ a.x‖ = a.v φ + a.v (conjugate φ) := by
  rw [← h.2, norm_exp, Real.log_exp]; rfl

/-- `a.v φ + a.k`, as used in `Artin.Level.span_units`, `Artin.Level.finite_units`. -/
def point (a : Cover K) (φ : K →+* ℂ) : ℝ := a.v φ + a.k

theorem finite_units (C : ℝ) : {a | a ∈ L.W ⊓ ideal.ker ∧ ‖point a‖ ≤ C}.Finite := by
  refine Set.Finite.of_injOn (f := fun a => ((a.x : K), a.k, fun φ => ⌊a.v φ⌋)) ?_ ?_
    ((Embeddings.finite_of_norm_le K ℂ (Real.exp (4 * C))).prod ((Set.finite_Icc ⌈-C⌉ ⌊C⌋).prod
      (Set.Finite.pi' fun _ => Set.finite_Icc ⌊-2 * C⌋ ⌊2 * C⌋)))
  · rintro a ⟨⟨m, k⟩, le⟩
    obtain ⟨u, e⟩ := ideal_eq_one.1 k
    have b (φ) : -C ≤ a.v φ + a.k ∧ a.v φ + a.k ≤ C := abs_le.1 ((norm_le_pi_norm _ φ).trans le)
    have : |(a.k : ℝ)| ≤ C := by
      have := norm_sum_le_of_le univ (f := fun w : InfinitePlace K => w.mult * Real.log (w u) + w.mult * (2 * a.k))
        (n := fun w => w.mult * (2 * C)) fun w _ => by
          rw [← mul_add, norm_mul, Real.norm_natCast, e, ← w.norm_embedding_eq, L.log_eq m, Real.norm_eq_abs]
          gcongr; have := b w.embedding; have := b (conjugate w.embedding); grind
      rw [sum_add_distrib, Units.sum_mult_mul_log, zero_add, ← sum_mul, ← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at this
      simpa [Module.finrank_pos] using this
    rw [abs_le] at this
    refine ⟨⟨show IsIntegral ℤ (a.x : K) from e ▸ u.1.2, fun φ => Real.le_exp_of_log_le ?_⟩, ⟨Int.ceil_le.2 this.1, Int.le_floor.2 this.2⟩,
      fun φ => ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩⟩ <;> linarith [b φ, b (conjugate φ), L.log_eq m φ]
  rintro a ⟨⟨m, _⟩, _⟩ b ⟨⟨n, _⟩, _⟩ e
  simp only [Prod.mk.injEq] at e
  refine Cover.ext (Units.ext e.1) (funext fun φ => ?_) e.2.1
  have lt (φ) := abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun e.2.2 φ))
  have := @log_exp (cx a.v φ - cx b.v φ)
  rw [exp_sub, m.2, n.2, e.1, div_self (by simp), log_one, Complex.ext_iff] at this
  simp only [sub_im, sub_re, cx, zero_re, zero_im] at this
  have := lt φ; have := lt (conjugate φ); have := Real.two_le_pi; grind

theorem span_units : Submodule.span ℝ (point '' SetLike.coe (L.W ⊓ ideal.ker)) = ⊤ := by
  classical
  set S := Submodule.span ℝ (point '' SetLike.coe (L.W ⊓ ideal.ker))
  have mem {x : Kˣ} {v : (K →+* ℂ) → ℝ} (k : ℤ) (h : ⟨x, v, k⟩ ∈ L.W) (u : (𝓞 K)ˣ) (e : (u : K) = x) : (fun φ => v φ + k) ∈ S :=
    Submodule.subset_span ⟨_, ⟨h, ideal_eq_one.2 ⟨u, e⟩⟩, rfl⟩
  have one := @mem 1 0 1 ⟨one_mem _, by simp⟩ 1 (by simp)
  have odd (v : (K →+* ℂ) → ℝ) : (fun φ => v φ - v (conjugate φ)) ∈ S := by
    have k (c : (K →+* ℂ) → ℤ) := @mem 1 (fun φ => Real.pi * (c φ - c (conjugate φ))) 0 ⟨one_mem _, fun φ =>
      (exp_eq_one_iff.2 ⟨c φ - c (conjugate φ), by apply Complex.ext <;> simp [cx, conjugate] <;> ring⟩).trans (by simp)⟩ 1 (by simp)
    convert S.sum_mem (t := univ) fun ψ _ => S.smul_mem (v ψ) (S.smul_mem Real.pi⁻¹ (k (Pi.single ψ 1))) using 1
    ext φ; simp [Pi.single_apply, mul_sub]
  have unit (u : (𝓞 K)ˣ) : (fun φ : K →+* ℂ => Real.log ‖φ u‖) ∈ S := by
    let J := Ideal.span {(L.r ^ 6 : 𝓞 K)}
    have : Finite (𝓞 K ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa [J] using L.one_lt.ne_bot)
    obtain ⟨n, pos, e⟩ := (isOfFinOrder_of_finite (Units.map (Ideal.Quotient.mk J : 𝓞 K →* 𝓞 K ⧸ J) (u ^ 2))).exists_pow_eq_one
    have u0 : (u : K) ^ n ≠ 0 := by simp
    obtain ⟨v, hv⟩ := (pos_sq u0).exists_log (by simp)
    have m : (⟨.mk0 _ (pow_ne_zero 2 u0), v, 0⟩ : Cover K) ∈ L.W :=
      ⟨L.mem_U (a := (u ^ 2) ^ n) (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simpa using congrArg Units.val e)))
        (by simp; ring), hv⟩
    convert S.smul_mem (2 * n : ℝ)⁻¹ (S.sub_mem (S.smul_mem 2 (mem 0 m ((u ^ n) ^ 2) (by simp))) (odd v)) using 1
    ext φ
    have := L.log_eq m φ
    simp only [Units.val_mk0, map_pow, norm_pow, Real.log_pow] at this
    simp; field_simp; linear_combination this
  have even (y : Units.dirichletUnitTheorem.logSpace K) : ∃ s : InfinitePlace K → ℝ, s ∘ InfinitePlace.mk ∈ S ∧ ∑ w, w.mult * s w = 0 ∧
      ∀ w : {w : InfinitePlace K // w ≠ Units.dirichletUnitTheorem.w₀}, w.1.mult * s w = y w := by
    have m := (Units.dirichletUnitTheorem.unitLattice_span_eq_top K).ge (Submodule.mem_top (x := y))
    induction m using Submodule.span_induction with
    | mem y m =>
      obtain ⟨u, _, rfl⟩ := m
      exact ⟨fun w => Real.log (w u.toMul), unit _, Units.sum_mult_mul_log _, fun _ => rfl⟩
    | zero => exact ⟨0, S.zero_mem, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨s, m, a, b⟩ := a; obtain ⟨t, n, c, d⟩ := ‹∃ _, _›
      exact ⟨s + t, S.add_mem m n, by simp [mul_add, sum_add_distrib, a, c], fun w => by simp [mul_add, b, d]⟩
    | smul c _ _ a =>
      obtain ⟨s, m, a, b⟩ := a
      exact ⟨c • s, S.smul_mem c m, by simp [mul_left_comm _ c, ← mul_sum, a], fun w => by simp [mul_left_comm _ c, b]⟩
  refine eq_top_iff.2 fun v _ => ?_
  let t (w : InfinitePlace K) := v w.embedding + v (conjugate w.embedding)
  obtain ⟨c, hc⟩ : ∃ c, ∑ w, w.mult * (t w - c) = 0 := ⟨(∑ w, w.mult * t w) / Module.finrank ℚ K, by
    simp [mul_sub, ← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_div_cancel₀, Module.finrank_pos.ne']⟩
  obtain ⟨s, m, a, b⟩ := even fun w => w.1.mult * (t w - c)
  have e (w) : s w = t w - c := by
    refine mul_left_cancel₀ (w.mult_coe_ne_zero) ?_
    obtain rfl | n := eq_or_ne w Units.dirichletUnitTheorem.w₀
    · rw [Fintype.sum_eq_add_sum_subtype_ne _ Units.dirichletUnitTheorem.w₀] at a hc
      simp only [b] at a; linarith
    exact b ⟨w, n⟩
  convert S.smul_mem 2⁻¹ (S.add_mem (S.add_mem m (S.smul_mem c one)) (odd v)) using 1
  ext φ
  obtain k | k := InfinitePlace.embedding_mk_eq φ <;> simp [e, t, k, conjugate] <;> ring

theorem herbrand_units (gen : ∀ g, g ∈ Subgroup.zpowers σ) :
    h1 σ (L.W ⊓ ideal.ker) = h0 σ (L.W ⊓ ideal.ker) ∧ h0 σ (L.W ⊓ ideal.ker) ≠ 0 := by
  refine herbrand_lattice (ι := point) (fun a b => by ext; simp [point, Cover.mul_def]; ring) (fun _ _ _ => rfl) ?_ L.span_units gen L.finite_units
  rintro g a ⟨m, k⟩
  obtain ⟨u, e⟩ := ideal_eq_one.1 k
  exact ⟨L.stable_W g a m, ideal_eq_one.2 ⟨Units.map (MulDistribMulAction.toMonoidHom _ g) u, congrArg g e⟩⟩

theorem card_dvd (σ : Gal(K/F)) :
    Nat.card Gal(K/F) ∣ (L.W.map (nrm Gal(K/F)) ⊓ ideal.ker).relIndex (L.W ⊓ ideal.ker ⊓ (dif σ).ker) := by
  obtain ⟨⟨a, _, e⟩, _⟩ := (L.W.map (nrm Gal(K/F)) ⊓ ideal.ker).pow_relIndex_mem (K := L.W ⊓ ideal.ker ⊓ (dif σ).ker) (g := ⟨1, 0, 1⟩)
    ⟨⟨⟨one_mem _, by simp⟩, ideal_eq_one.2 ⟨1, by simp⟩⟩, (dif_eq_one σ).2 (by ext <;> simp [Cover.smul_def])⟩
  have pw (n : ℕ) : ((⟨1, 0, 1⟩ : Cover K) ^ n).k = n := by induction n <;> simp_all [pow_succ, Cover.mul_def, one_def]
  exact Int.natCast_dvd_natCast.1 ⟨a.k, by simpa [pw, nrm_def] using congr(($e.symm).k)⟩

end Level
end GaussianFoundations.Artin
