-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.Metric
import GaussianModel.Foundations.Flow.LieNoSmallSubgroups

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function mixedEmbedding Set MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {N M : ℕ} {Z Z' : Flow}

theorem level_le (h : N ∣ M) : level K M ≤ level K N := fun _ m => ⟨m.1, fun v => ⟨(m.2 v).1, (m.2 v).2.trans (norm_nat_le_of_dvd v h)⟩⟩
theorem U_le (h : N ∣ M) : U K M ≤ U K N := Subgroup.map_mono (level_le h)

theorem sub_one_of_level {u : Idele K} (h : u ∈ level K N) : u.1 - 1 ∈ small K N 0 := by
  rw [mem_level] at h; exact ⟨by simp [h.1], fun v => by simpa using (h.2 v).2⟩

theorem inorm_of_level {u : Idele K} (h : u ∈ level K N) : inorm u = 1 := by simp [inorm_apply, h.1, (h.2 _).1]
theorem pos_of_U {c : Class K} (h : c ∈ U K N) : pos c = 0 := by obtain ⟨u, h, rfl⟩ := h; simp [pos_mk, inorm_of_level h]

theorem isCompact_level : IsCompact (level K N : Set (Idele K)) := by
  have sub {u : Idele K} (h : u ∈ level K N) : u.1 ∈ cube K 1 := ⟨by simp [(mem_level.1 h).1], fun v => (h.2 v).1.le⟩
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (isCompact_cube.prod (isCompact_cube.image MulOpposite.continuous_op))).of_isClosed_subset ?_ fun u h => ⟨sub h, _, sub (inv_mem h), rfl⟩
  change IsClosed {x | x ∈ level K N}
  simp only [mem_level, ofPred_and, ofPred_forall]
  exact (isClosed_eq (by fun_prop) continuous_const).inter <| isClosed_iInter fun v =>
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)

theorem isCompact_U : IsCompact (U K N : Set (Class K)) := isCompact_level.image QuotientGroup.continuous_mk

theorem exists_U_subset {V : Set (Class K)} (h : V ∈ 𝓝 1) : ∃ N ≠ 0, (U K N : Set (Class K)) ⊆ V := by
  obtain ⟨r, p, k⟩ := exists_near_subset (QuotientGroup.continuous_mk.tendsto 1 h)
  have near {u} (m : u ∈ level K ⌊1 / r⌋₊.factorial) : Near r u := ⟨by simp [(mem_level.1 m).1, p.le],
    fun N n l => multiples_le (Nat.dvd_factorial n.bot_lt (Nat.le_floor ((le_div_iff₀ p).2 l))) (sub_one_of_level m).2⟩
  exact ⟨⌊1 / r⌋₊.factorial, Nat.factorial_ne_zero _, by rintro _ ⟨u, m, rfl⟩; exact k u (near m) (near (inv_mem m))⟩

theorem exists_U_le_ker (χ : Class K →ₜ* Circle) : ∃ N ≠ 0, ∀ u ∈ U K N, χ u = 1 := by
  obtain ⟨N, n, h⟩ := exists_U_subset ((map_continuous χ).tendsto' 1 1 (map_one χ)
    (Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial))
  exact ⟨N, n, fun u m => Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ => by simpa using h (pow_mem m k)⟩

theorem independent {v v' : Place K} (ne : v ≠ v') {m n : ℤ} (h : primeClass v ^ m / primeClass v' ^ n ∈ U K N) : m = 0 ∧ n = 0 := by
  obtain ⟨u, mem, e⟩ := h
  obtain ⟨a, e⟩ := (QuotientGroup.eq (a := u) (b := primeIdele v ^ m / primeIdele v' ^ n)).1 e
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain rfl : a = 1 := Units.ext ((algebraMap K w.Completion).injective (by rw [← inf_diag, ← inf_diag, e]; simp [mem.1]))
  rw [map_one, eq_inv_mul_iff_mul_eq, mul_one] at e
  have key (v : Place K) (k : ℤ) : (pnorm v : ℝ) ^ k = 1 ↔ k = 0 := zpow_eq_one_iff_right₀ (pnorm_pos v).le (one_lt_pnorm' v).ne'
  have one (v) : ‖ev v u.1‖ = 1 := (mem.2 v).1
  rw [e, div_eq_mul_inv] at one
  exact ⟨by simpa [ev_primeIdele_ne ne, key] using one v, by simpa [ev_primeIdele_ne ne.symm, key] using one v'⟩

variable (K) in
/-- Construction for ideles used in `Ideles.onto_map`, `Ideles.toQuotient`. -/
def onto : Onto K (flow K) := ⟨toFlow K, (toFlow K).surjective, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem onto_map (c : Class K) : (onto K).map c = toFlow K c := rfl

namespace Onto
variable (f : Onto K Z)

/-- `⟨f.map, f.surjective, f.pos_map, f.map_real⟩`, as used in `Ideles.Onto.hom_toFlow`, `Ideles.Onto.trans`. -/
def hom : (flow K).Hom Z := ⟨f.map, f.surjective, f.pos_map, f.map_real⟩

/-- Construction for ideles used in `Ideles.Onto.trans_map`, `Ideles.toQuotient`. -/
def trans (g : Z.Hom Z') : Onto K Z' := ⟨(g.comp f.hom).1, (g.comp f.hom).surjective, (g.comp f.hom).pos_map, (g.comp f.hom).map_real⟩

@[simp] theorem hom_toFlow (c : Class K) : f.hom (toFlow K c) = f.map c := rfl
@[simp] theorem trans_map (g : Z.Hom Z') (c : Class K) : (f.trans g).map c = g (f.map c) := rfl

include f in
theorem isMulCommutative : IsMulCommutative Z := f.hom.isMulCommutative

theorem lie (n : N ≠ 0) (h : ∀ u ∈ U K N, f.map u = 1) : Z.Lie := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (mixedSpace K)
  let E : Multiplicative (mixedSpace K) →* (mixedSpace K)ˣ :=
    MonoidHom.toHomUnits ⟨⟨fun t => NormedSpace.exp t.toAdd, NormedSpace.exp_zero⟩, fun _ _ => NormedSpace.exp_add⟩
  have c : Continuous fun t => (archIdele (E (.ofAdd t))).1 := continuous_withArch NormedSpace.exp_continuous continuous_const
  refine Flow.lie_of_open (E := mixedSpace K) ⟨fun t => f.map (archIdele (E (.ofAdd t))), by simp, by simp⟩
    ((map_continuous f.map).comp (QuotientGroup.continuous_mk.comp (Units.continuous_iff.2 ⟨c, c.comp continuous_neg⟩))) fun V m => ?_
  have ex := HasStrictFDerivAt.map_nhds_eq_of_equiv (f' := .refl ℝ (mixedSpace K)) (hasStrictFDerivAt_exp_zero (𝕂 := ℝ))
  rw [NormedSpace.exp_zero] at ex
  have o : IsOpenMap fun x : Idele K => f.map x := IsOpenMap.comp (Y := Class K) f.hom.isOpenMap QuotientGroup.isOpenMap_coe
  have near : ∀ᶠ x : Idele K in 𝓝 1, x.1 - 1 ∈ multiples K N :=
    (Units.continuous_val.sub continuous_const).tendsto' 1 0 (sub_self _) ((isOpen_multiples n).mem_nhds (zero_mem _))
  refine (show 𝓝 1 ≤ Filter.map (fun x : Idele K => f.map x) (𝓝 1) by simpa using o.nhds_le 1) (mem_map.2 ?_)
  filter_upwards [near, (continuous_inv.tendsto' 1 1 inv_one).eventually near,
    (continuous_arch.comp Units.continuous_val).tendsto' (1 : Idele K) 1 (map_one arch) (ex.ge (image_mem_map (mem_map.1 m)))]
  rintro x a b ⟨t, mem, e⟩
  have := h _ ⟨_, mem_level_of a b, rfl⟩
  simp only [map_mul, map_inv, inv_mul_eq_one, ← show E (.ofAdd t) = archPart x from Units.ext e] at this
  exact mem_of_eq_of_mem (s := V) this.symm mem

theorem exists_level (h : Z.Lie) : ∃ N ≠ 0, ∀ u ∈ U K N, f.map u = 1 := by
  obtain ⟨V, m, k⟩ := h
  obtain ⟨N, n, h⟩ := exists_U_subset ((map_continuous f.map).tendsto' 1 1 (map_one _) m)
  exact ⟨N, n, fun u m => (k ((U K N).map f.map.toMonoidHom) (image_subset_iff.2 h)).le ⟨u, m, rfl⟩⟩

theorem independent (ker : ∀ c, f.map c = 1 → c ∈ U K N) {v v' : Place K} (ne : v ≠ v') {m n : ℤ}
    (h : f.map (primeClass v) ^ m = f.map (primeClass v') ^ n) : m = 0 ∧ n = 0 := Ideles.independent ne (ker _ (by simp [h]))

theorem exists_factor {G : Type*} [Group G] [TopologicalSpace G] (χ : Class K →ₜ* G) (h : ∀ c, f.map c = 1 → χ c = 1) :
    ∃ ψ : Z →ₜ* G, ∀ c, ψ (f.map c) = χ c := by
  let ψ := f.map.toMonoidHom.liftOfSurjective f.surjective ⟨χ.toMonoidHom, h⟩
  have e (c) : ψ (f.map c) = χ c := f.map.toMonoidHom.liftOfRightInverse_comp_apply ..
  exact ⟨⟨ψ, f.hom.isOpenQuotientMap.continuous_comp_iff.1 ((map_continuous χ).congr fun c => (e c).symm)⟩, e⟩

end Onto

section
variable (S : Subgroup (Class K)) (closed : IsClosed (S : Set (Class K))) (zero : ∀ c ∈ S, pos c = 0)

/-- `S`, as used in `Ideles.quotient`, `Ideles.toQuotient`. -/
def inFlow : Subgroup (flow K) := S

/-- `(flow K).quotient (inFlow S) closed zero`, as used in `Ideles.lie_quotient`, `Ideles.exists_lift`. -/
def quotient : Flow := (flow K).quotient (inFlow S) closed zero

/-- `(onto K).trans ((flow K).toQuotient (inFlow S) closed zero)`, as used in `Ideles.toQuotient_eq_one`, `Ideles.dist_toQuotient_le`. -/
def toQuotient : Onto K (quotient S closed zero) := (onto K).trans ((flow K).toQuotient (inFlow S) closed zero)

instance : IsMulCommutative (quotient S closed zero) := (toQuotient S closed zero).isMulCommutative

variable {S closed zero}

@[simp] theorem toQuotient_eq_one {c : Class K} : (toQuotient S closed zero).map c = 1 ↔ c ∈ S :=
  Flow.toQuotient_eq_one (S := inFlow S) (z := toFlow K c)

theorem lie_quotient (n : N ≠ 0) (h : U K N ≤ S) : (quotient S closed zero).Lie :=
  (toQuotient S closed zero).lie n fun _ m => toQuotient_eq_one.2 (h m)

theorem dist_toQuotient_le (c c' : Class K) :
    dist ((toQuotient S closed zero).map c) ((toQuotient S closed zero).map c') ≤ dist (toFlow K c) (toFlow K c') :=
  Flow.dist_toQuotient_le (S := inFlow S) (toFlow K c) (toFlow K c')

theorem exists_lift (c : Class K) (z : quotient S closed zero) :
    ∃ c', (toQuotient S closed zero).map c' = z ∧ dist (toFlow K c) (toFlow K c') = dist ((toQuotient S closed zero).map c) z :=
  Flow.exists_lift (S := inFlow S) (toFlow K c) z

end

theorem exists_finset {ι : Type*} (S : ι → Subgroup (flow K)) (closed : ∀ i, IsClosed (S i : Set (flow K)))
    (h : ∀ u, (flow K).pos u = 0 → (∀ i, u ∈ S i) → u = 1) (n : N ≠ 0) :
    ∃ T : Finset ι, ∀ c, pos c = 0 → (∀ i ∈ T, toFlow K c ∈ S i) → c ∈ U K N := by
  obtain ⟨T, k⟩ := (lie_quotient n le_rfl).exists_finset (toQuotient (U K N) isCompact_U.isClosed fun _ => pos_of_U).hom S closed
    fun u p m => by rw [h u p m, map_one]
  exact ⟨T, fun c p m => by simpa using k (toFlow K c) p m⟩

private theorem volume_spec : (volume : Measure (Class K)).IsHaarMeasure ∧ MeasurePreserving (pos (K := K)) :=
  have h : ∃ μ : Measure (flow K), μ.IsHaarMeasure ∧ MeasurePreserving (flow K).pos μ := ⟨volume, inferInstance, (flow K).measurePreserving_pos⟩
  Classical.epsilon_spec (p := fun μ : Measure (Class K) => μ.IsHaarMeasure ∧ MeasurePreserving pos μ volume) h

theorem measurePreserving_toFlow : MeasurePreserving (toFlow K) :=
  ⟨measurable_id, Measure.map_id.trans (@Flow.eq_volume (flow K) _ (volume_spec (K := K)).1.toIsMulLeftInvariant volume_spec.2)⟩

instance instFacts : Facts K where
  t2 := inferInstance
  locallyCompact := (inferInstance : LocallyCompactSpace (flow K))
  secondCountable := (inferInstance : SecondCountableTopology (flow K))
  haar := volume_spec.1
  isCompact_preimage_pos := (flow K).isCompact_preimage_pos
  measurePreserving_pos := volume_spec.2
  measurePreserving f := f.hom.measurePreserving.comp measurePreserving_toFlow
  exists_U_subset := exists_U_subset
  exists_U_le_ker := exists_U_le_ker

end GaussianFoundations.Ideles
