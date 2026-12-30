-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.ArchimedeanComponents
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function mixedEmbedding MeasureTheory Module

variable (K : Type) [Field K] [NumberField K]

/-- `IdeleClassGroup (𝓞 K) K`, as used in `Ideles.pos_mul`, `Ideles.pos_one`. -/
abbrev Class := IdeleClassGroup (𝓞 K) K

instance : CommGroup (Class K) := QuotientGroup.Quotient.commGroup _

variable {K}

/-- Construction for ideles used in `Ideles.inorm_eq`, `Ideles.inorm_pos`. -/
def inorm : Idele K →* ℝ where
  toFun x := (∏ w, ‖(inf w x).1‖ ^ w.mult) * ∏ᶠ v, ‖(fin v x).1‖
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, Units.val_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
    rw [finprod_mul_distrib (eventually_unit x) (eventually_unit y)]; ring

theorem inorm_apply (x : Idele K) : inorm x = (∏ w, ‖(inf w x).1‖ ^ w.mult) * ∏ᶠ v, ‖(fin v x).1‖ := rfl

theorem inorm_eq (x : Idele K) : inorm x = mixedEmbedding.norm (arch x.1) * ∏ᶠ v, ‖ev v x.1‖ := by
  simp only [mixedEmbedding.norm_apply, normAtPlace_arch]; rfl

theorem inorm_pos (x : Idele K) : 0 < inorm x :=
  lt_of_le_of_ne' (mul_nonneg (by positivity) (finprod_nonneg fun _ => norm_nonneg _)) ((Group.isUnit x).map inorm).ne_zero

@[simp] theorem inorm_diag (a : Kˣ) : inorm (diag a) = 1 := by
  have h := NumberField.FiniteAdeleRing.unitEmbedding_norm_eq_inv_abs_norm a
  rw [NumberField.FiniteAdeleRing.norm_eq_finprod_of_unit] at h
  have : ∏ᶠ v, ‖ev v (diag a).1‖ = ((|Algebra.norm ℚ (a : K)|⁻¹ : ℚ) : ℝ) := h
  rw [inorm_eq, this, show (diag a).1 = algebraMap K _ a from rfl, arch_algebraMap, norm_eq_norm]
  simp

/-- Construction for ideles used in `Ideles.pos_mk`, `Ideles.pos_mul`. -/
def pos (c : Class K) : ℝ :=
  -Real.log (QuotientGroup.lift (IdeleGroup.principalSubgroup (𝓞 K) K) inorm (by rintro _ ⟨a, rfl⟩; exact inorm_diag a) c)

theorem pos_mk (x : Idele K) : pos (x : Class K) = -Real.log (inorm x) := rfl

theorem inorm_eq_exp (x : Idele K) : inorm x = Real.exp (-pos (x : Class K)) := by
  rw [pos_mk, neg_neg, Real.exp_log (inorm_pos x)]

@[simp] theorem pos_mul (c c' : Class K) : pos (c * c') = pos c + pos c' := by
  induction c using QuotientGroup.induction_on with | H x
  induction c' using QuotientGroup.induction_on with | H y
  rw [← QuotientGroup.mk_mul, pos_mk, map_mul, Real.log_mul (inorm_pos x).ne' (inorm_pos y).ne', neg_add]; rfl

@[simp] theorem pos_one : pos (1 : Class K) = 0 := by simp [pos]
@[simp] theorem pos_inv (c : Class K) : pos c⁻¹ = -pos c := by simp [pos]
@[simp] theorem pos_div (c c' : Class K) : pos (c / c') = pos c - pos c' := by simp [div_eq_mul_inv, sub_eq_add_neg]
@[simp] theorem pos_pow (c : Class K) (n : ℕ) : pos (c ^ n) = n * pos c := by simp [pos]
@[simp] theorem pos_zpow (c : Class K) (n : ℤ) : pos (c ^ n) = n * pos c := by simp [pos]

@[fun_prop] theorem continuous_inorm : Continuous (inorm (K := K)) := by
  refine continuous_of_continuousAt_one inorm (ContinuousAt.congr
    ((mixedEmbedding.continuous_norm K).comp (continuous_arch.comp Units.continuous_val)).continuousAt (units_nhds.mono fun x h => ?_))
  simp [inorm_eq, ← fin_eq_ev, h]

@[fun_prop] theorem continuous_pos : Continuous (pos (K := K)) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_inorm.log fun x => (inorm_pos x).ne').neg

variable (K) in
/-- Construction for ideles used in `Ideles.ev_realIdele`, `Ideles.fin_realIdele`. -/
def realIdele (t : ℝ) : Idele K :=
  archIdele (Units.map (algebraMap ℝ (mixedSpace K)).toMonoidHom (.mk0 _ (Real.exp_ne_zero (-t / finrank ℚ K))))

@[simp] theorem arch_realIdele (t : ℝ) : arch (realIdele K t).1 = algebraMap ℝ _ (Real.exp (-t / finrank ℚ K)) := arch_archIdele _
@[simp] theorem ev_realIdele (v) (t : ℝ) : ev v (realIdele K t).1 = 1 := rfl
@[simp] theorem fin_realIdele (v) (t : ℝ) : fin v (realIdele K t) = 1 := fin_archIdele ..

theorem inf_realIdele (w : InfinitePlace K) (t : ℝ) :
    InfinitePlace.Completion.extensionEmbedding w (inf w (realIdele K t)).1 = Real.exp (-t / finrank ℚ K) :=
  extensionEmbedding_of_arch (arch_realIdele t) w

theorem realIdele_add (s t : ℝ) : realIdele K (s + t) = realIdele K s * realIdele K t :=
  Units.ext (Adele.ext (by simp only [Units.val_mul, map_mul, arch_realIdele, neg_add, add_div, Real.exp_add]) (by simp))

@[simp] theorem realIdele_zero : realIdele K 0 = 1 := by simpa using realIdele_add (K := K) 0 0

theorem realIdele_neg (t : ℝ) : realIdele K (-t) = (realIdele K t)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← realIdele_add])

@[simp] theorem inorm_realIdele (t : ℝ) : inorm (realIdele K t) = Real.exp (-t) := by
  have : (finrank ℚ K : ℝ) ≠ 0 := mod_cast finrank_pos.ne'
  rw [inorm_eq, arch_realIdele, Algebra.algebraMap_eq_smul_one, mixedEmbedding.norm_smul]
  simp [← Real.exp_nat_mul, mul_div_cancel₀ _ this]

@[fun_prop] theorem continuous_realIdele : Continuous (realIdele K) := by
  have : Continuous fun t => (realIdele K t).1 :=
    continuous_withArch (f := fun t : ℝ => algebraMap ℝ _ (Real.exp (-t / finrank ℚ K))) (by fun_prop) continuous_const
  exact Units.continuous_iff.2 ⟨this, by simpa [comp_def, realIdele_neg] using this.comp continuous_neg⟩

variable (K) in
/-- `realIdele K t`, as used in `Ideles.real_add`, `Ideles.real_neg`. -/
def real (t : ℝ) : Class K := realIdele K t

theorem real_add (s t : ℝ) : real K (s + t) = real K s * real K t := by simp [real, realIdele_add]
@[simp] theorem real_zero : real K 0 = 1 := by simp [real]
theorem real_neg (t : ℝ) : real K (-t) = (real K t)⁻¹ := by simp [real, realIdele_neg]
@[simp] theorem pos_real (t : ℝ) : pos (real K t) = t := by simp [real, pos_mk]
@[fun_prop] theorem continuous_real : Continuous (real K) := QuotientGroup.continuous_mk.comp continuous_realIdele

/-- `v.asIdeal.absNorm`, as used in `Ideles.one_lt_pnorm`, `Ideles.pos_primeClass`. -/
abbrev pnorm (v : Place K) : ℕ := v.asIdeal.absNorm

theorem one_lt_pnorm (v : Place K) : 1 < pnorm v := HeightOneSpectrum.one_lt_absNorm v

variable (K) in
/-- `{v : Place K // (pnorm v).Prime}`, as used in `mean_error`, `finite_log_le`. -/
abbrev DegOne := {v : Place K // (pnorm v).Prime}

/-- `v.intValuation_exists_uniformizer.choose`, as used in `Ideles.norm_uniformiser`, `Ideles.intValuation_uniformiser`. -/
def uniformiser (v : Place K) : 𝓞 K := v.intValuation_exists_uniformizer.choose

theorem intValuation_uniformiser (v : Place K) : v.intValuation (uniformiser v) = WithZero.exp (-1) :=
  v.intValuation_exists_uniformizer.choose_spec

theorem norm_uniformiser (v : Place K) : ‖algebraMap K (v.adicCompletion K) (uniformiser v)‖ = (pnorm v : ℝ)⁻¹ := by
  refine (FinitePlace.norm_embedding_int K v (uniformiser v)).trans ?_
  rw [intValuation_uniformiser, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change (((pnorm v : NNReal) ^ (-1 : ℤ) : NNReal) : ℝ) = _
  simp

/-- Construction for ideles used in `Ideles.ev_primeIdele`, `Ideles.inf_primeIdele`. -/
def primeIdele (v : Place K) : Idele K := atFin v (.mk0 (algebraMap K _ (uniformiser v)) fun h => by
  have := norm_uniformiser v
  rw [h, norm_zero, eq_comm, inv_eq_zero, Nat.cast_eq_zero] at this
  exact absurd this (one_lt_pnorm v).ne_bot)

@[simp] theorem inf_primeIdele (w) (v : Place K) : inf w (primeIdele v) = 1 := inf_atFin _
@[simp] theorem arch_primeIdele (v : Place K) : arch (primeIdele v).1 = 1 := arch_eq_one_iff.2 (by simp)

theorem ev_primeIdele (v : Place K) : ev v (primeIdele v).1 = algebraMap K _ (uniformiser v) := by
  rw [← fin_eq_ev, primeIdele, fin_self]; rfl

@[simp] theorem norm_ev_primeIdele (v : Place K) : ‖ev v (primeIdele v).1‖ = (pnorm v : ℝ)⁻¹ := by rw [ev_primeIdele, norm_uniformiser]

theorem ev_primeIdele_ne {v v' : Place K} (h : v' ≠ v) : ev v' (primeIdele v).1 = 1 := by rw [← fin_eq_ev, primeIdele, fin_ne h]; rfl

@[simp] theorem inorm_primeIdele (v : Place K) : inorm (primeIdele v) = (pnorm v : ℝ)⁻¹ := by
  rw [inorm_eq, finprod_eq_single _ v fun v' h => by simp [ev_primeIdele_ne h]]
  simp

/-- `primeIdele v`, as used in `Ideles.pos_primeClass`, `Ideles.independent`. -/
def primeClass (v : Place K) : Class K := primeIdele v

@[simp] theorem pos_primeClass (v : Place K) : pos (primeClass v) = Real.log (pnorm v) := by simp [primeClass, pos_mk]

variable (K) in
/-- Construction for ideles used in `Ideles.mem_level`, `Ideles.level_le`. -/
def level (N : ℕ) : Subgroup (Idele K) where
  carrier := {x | (∀ w, inf w x = 1) ∧ ∀ v, ‖(fin v x).1‖ = 1 ∧ ‖(fin v x).1 - 1‖ ≤ ‖(N : v.adicCompletion K)‖}
  one_mem' := by simp
  mul_mem' {x y} p q := ⟨by simp [p.1, q.1], fun v => ⟨by simp [(p.2 v).1, (q.2 v).1], by
    have := IsUltrametricDist.norm_add_le_max ((fin v x).1 * ((fin v y).1 - 1)) ((fin v x).1 - 1)
    rw [norm_mul, (p.2 v).1, one_mul, mul_sub_one, sub_add_sub_cancel] at this
    exact this.trans (max_le (q.2 v).2 (p.2 v).2)⟩⟩
  inv_mem' {x} p := ⟨by simp [p.1], fun v => ⟨by simp [(p.2 v).1], by
    rw [map_inv, ← one_mul ‖_‖, ← (p.2 v).1, ← norm_mul, mul_sub_one, Units.mul_inv, norm_sub_rev]; exact (p.2 v).2⟩⟩

theorem mem_level {N : ℕ} {x : Idele K} :
    x ∈ level K N ↔ arch x.1 = 1 ∧ ∀ v, ‖ev v x.1‖ = 1 ∧ ‖ev v x.1 - 1‖ ≤ ‖(N : v.adicCompletion K)‖ := by
  rw [arch_eq_one_iff]; rfl

variable (K)

/-- `(level K N).map (QuotientGroup.mk' _)`, as used in `Ideles.U_le`, `Ideles.pos_of_U`. -/
def U (N : ℕ) : Subgroup (Class K) := (level K N).map (QuotientGroup.mk' _)

instance (priority := high) : MeasurableSpace (Class K) := borel _
instance : BorelSpace (Class K) := ⟨rfl⟩

instance : MeasureSpace (Class K) := ⟨Classical.epsilon fun μ => μ.IsHaarMeasure ∧ MeasurePreserving pos μ⟩

/-- Structure for ideles with fields `map`, `surjective`, `pos_map`, `map_real`. See `Ideles.Onto.lie`. -/
structure Onto (Z : Flow) where
  /-- Field of `Onto` used by `Ideles.Onto.trans_map`, `Ideles.Onto.lie`. -/
  map : Class K →ₜ* Z
  surjective : Surjective map
  pos_map : ∀ c, Z.pos (map c) = pos c
  map_real : ∀ t, map (real K t) = Z.real t

attribute [simp] Onto.pos_map Onto.map_real

/-- Conditions for ideles with fields including `t2`, `locallyCompact`, `secondCountable`, `haar`. See `HeckeCharacters₂.mertens`. -/
class Facts : Prop where
  t2 : T2Space (Class K)
  locallyCompact : LocallyCompactSpace (Class K)
  secondCountable : SecondCountableTopology (Class K)
  haar : (volume : Measure (Class K)).IsHaarMeasure
  isCompact_preimage_pos {s : Set ℝ} : IsCompact s → IsCompact (pos ⁻¹' s : Set (Class K))
  measurePreserving_pos : MeasurePreserving (pos (K := K))
  measurePreserving {Z : Flow} (f : Onto K Z) : MeasurePreserving f.map
  exists_U_subset {V : Set (Class K)} : V ∈ 𝓝 1 → ∃ N ≠ 0, (U K N : Set (Class K)) ⊆ V
  exists_U_le_ker (χ : Class K →ₜ* Circle) : ∃ N ≠ 0, ∀ u ∈ U K N, χ u = 1

attribute [instance] Facts.t2 Facts.locallyCompact Facts.secondCountable Facts.haar

end GaussianFoundations.Ideles
