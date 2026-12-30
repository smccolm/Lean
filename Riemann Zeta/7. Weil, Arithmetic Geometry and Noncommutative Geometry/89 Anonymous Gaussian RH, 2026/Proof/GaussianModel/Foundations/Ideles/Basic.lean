-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function

/-- Construction for ideles in `Ideles`. -/
def near (F : Type) [NormedField F] [IsUltrametricDist F] {r : ℝ} (pos : 0 < r) : OpenSubgroup Fˣ where
  carrier := {y | ‖y.1‖ = 1 ∧ ‖y.1 - 1‖ < r}
  one_mem' := by simpa
  mul_mem' {x y} p q := ⟨by simp [p.1, q.1], by
    have := IsUltrametricDist.norm_add_le_max (x.1 * (y.1 - 1)) (x.1 - 1)
    rw [norm_mul, p.1, one_mul, mul_sub_one, sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt q.2 p.2)⟩
  inv_mem' {x} p := ⟨by simp [p.1], by
    rw [← one_mul ‖_‖, ← p.1, ← norm_mul, mul_sub_one, x.mul_inv, norm_sub_rev]; exact p.2⟩
  isOpen' := .and (by simpa [Metric.sphere] using (IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero).preimage Units.continuous_val)
    (isOpen_lt (by fun_prop) continuous_const)

variable (K : Type) [Field K] [NumberField K]

/-- `IdeleGroup (𝓞 K) K`, as used in `Ideles.fin_ne`, `Ideles.inf_ne`. -/
abbrev Idele := IdeleGroup (𝓞 K) K
/-- `HeightOneSpectrum (𝓞 K)`, as used in `Ideles.fin_ne`, `Ideles.fin_val`. -/
abbrev Place := HeightOneSpectrum (𝓞 K)

variable {K}

/-- `IdeleGroup.unitEmbedding (𝓞 K) K`, as used in `Ideles.fin_diag`, `Ideles.inf_diag`. -/
abbrev diag : Kˣ →* Idele K := IdeleGroup.unitEmbedding (𝓞 K) K
/-- `IdeleGroup.ofAdicCompletion (𝓞 K) K v`, as used in `Ideles.inf_atFin`, `Ideles.fin_ne`. -/
abbrev atFin (v : Place K) : (v.adicCompletion K)ˣ →* Idele K := IdeleGroup.ofAdicCompletion (𝓞 K) K v
/-- `IdeleGroup.ofCompletion (𝓞 K) K w`, as used in `Ideles.fin_atInf`, `Ideles.continuous_atInf`. -/
abbrev atInf (w : InfinitePlace K) : w.Completionˣ →* Idele K := IdeleGroup.ofCompletion (𝓞 K) K w

/-- Construction for ideles used in `Ideles.fin_ne`, `Ideles.fin_val`. -/
def fin (v : Place K) : Idele K →* (v.adicCompletion K)ˣ := Units.map ⟨⟨fun x => x.2 v, rfl⟩, fun _ _ => rfl⟩
/-- Construction for ideles used in `Ideles.inf_ne`, `Ideles.inf_self`. -/
def inf (w : InfinitePlace K) : Idele K →* w.Completionˣ := Units.map ⟨⟨fun x => x.1 w, rfl⟩, fun _ _ => rfl⟩

variable {v v' : Place K} {w w' : InfinitePlace K}

@[simp] theorem fin_atInf (u) : fin v (atInf w u) = 1 := Units.ext rfl
@[simp] theorem inf_atFin (u) : inf w (atFin v u) = 1 := Units.ext rfl

open Classical in
@[simp] theorem fin_self (u) : fin v (atFin v u) = u := Units.ext (by
  convert! Pi.mulSingle_eq_same (M := fun v : Place K => v.adicCompletion K) v u.1)

open Classical in
@[simp] theorem inf_self (u) : inf w (atInf w u) = u := Units.ext
  (@Pi.mulSingle_eq_same _ InfinitePlace.Completion _ (Classical.decEq _) w u.1)

theorem fin_ne (h : v' ≠ v) (u) : fin v' (atFin v u) = 1 := Units.ext
  (@Pi.mulSingle_eq_of_ne _ (fun v : Place K => v.adicCompletion K) _ (Classical.decEq _) _ _ h u.1)

theorem inf_ne (h : w' ≠ w) (u) : inf w' (atInf w u) = 1 := Units.ext
  (@Pi.mulSingle_eq_of_ne _ InfinitePlace.Completion _ (Classical.decEq _) _ _ h u.1)

theorem fin_diag (a : Kˣ) : (fin v (diag a)).1 = algebraMap K _ a := rfl
theorem inf_diag (a : Kˣ) : (inf w (diag a)).1 = algebraMap K _ a := rfl

theorem continuous_fin (v : Place K) : Continuous (fin v) :=
  Continuous.units_map _ ((RestrictedProduct.continuous_eval v).comp continuous_snd)

theorem continuous_inf (w : InfinitePlace K) : Continuous (inf w) := Continuous.units_map _ ((continuous_apply w).comp continuous_fst)

theorem continuous_atInf (w : InfinitePlace K) : Continuous (atInf w) :=
  letI := Classical.decEq (InfinitePlace K)
  Continuous.units_map _ ((continuous_mulSingle w).prodMk continuous_const)

theorem fin_val (x : Idele K) : (fin v x).1 = x.1.2 v := rfl

theorem mem_integers {y : v.adicCompletion K} : y ∈ v.adicCompletionIntegers K ↔ ‖y‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff, HeightOneSpectrum.mem_adicCompletionIntegers]

theorem eventually_unit (x : Idele K) : ∀ᶠ v in cofinite, ‖(fin v x).1‖ = 1 := by
  have : IsUnit x.1.2 := .of_mul_eq_one x.2.2 (congrArg Prod.snd x.val_inv)
  filter_upwards [(FiniteAdeleRing.isUnit_iff.1 this).2] with v h
  rwa [fin_val, Valued.toNormedField.norm_eq_one_iff]

theorem units_nhds : ∀ᶠ x : Idele K in 𝓝 1, ∀ v, ‖(fin v x).1‖ = 1 := by
  have h : ∀ᶠ x : Idele K in 𝓝 1, ∀ v : Place K, (fin v x).1 ∈ v.adicCompletionIntegers K :=
    ((RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _).preimage
      (continuous_snd.comp (Units.continuous_val (M := AdeleRing (𝓞 K) K)))).mem_nhds fun v => one_mem (v.adicCompletionIntegers K)
  filter_upwards [h, (continuous_inv.tendsto' 1 1 inv_one).eventually h] with x a b v
  have b := mem_integers.1 (b v)
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at b
  exact le_antisymm (mem_integers.1 (a v)) b

theorem tendsto_one {ι : Type} {l : Filter ι} {x : ι → Idele K} (a : ∀ i w, inf w (x i) = 1) (b : ∀ i v, ‖(fin v (x i)).1‖ = 1)
    (c : ∀ v, Tendsto (fun i => (fin v (x i)).1) l (𝓝 1)) : Tendsto x l (𝓝 1) := by
  have key (x : ι → Idele K) (a : ∀ i w, inf w (x i) = 1) (b : ∀ i v, ‖(fin v (x i)).1‖ = 1)
      (c : ∀ v, Tendsto (fun i => (fin v (x i)).1) l (𝓝 1)) : Tendsto (fun i => (x i).1) l (𝓝 1) := by
    let y (i) (v : Place K) : v.adicCompletionIntegers K := ⟨fin v (x i), mem_integers.2 (b i v).le⟩
    have t : Tendsto y l (𝓝 1) := tendsto_pi_nhds.2 fun v => tendsto_subtype_rng.2 (c v)
    have t := ((RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)
      (A := fun v : Place K => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))).continuous.tendsto _).comp t
    have s : Tendsto (fun i => (x i).1.1) l (𝓝 1) := tendsto_const_nhds.congr fun i => funext fun w => congrArg Units.val (a i w).symm
    exact s.prodMk_nhds t
  exact Units.isInducing_embedProduct.tendsto_nhds_iff.2 ((key x a b c).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp
    (key (fun i => (x i)⁻¹) (by simp [a]) (by simp [b]) fun v => by simpa using (c v).inv₀ one_ne_zero)))

theorem exists_near (T : Finset (Place K)) (x : Idele K) {ε : ℝ} (h : 0 < ε) :
    ∃ a : K, (∀ w, dist (inf w x).1 (algebraMap K _ a) < ε) ∧ ∀ v ∈ T, dist (fin v x).1 (algebraMap K _ a) < ε := by
  choose b hb using fun w => (InfinitePlace.Completion.denseRange_coe w).exists_dist_lt (inf w x).1 (half_pos h)
  choose c hc using fun v : Place K => (v.denseRange_algebraMap K).exists_dist_lt (fin v x).1 (half_pos h)
  let f : InfinitePlace K ⊕ T → AbsoluteValue K ℝ := Sum.elim (·.1) fun v => HeightOneSpectrum.adicAbv K v.1
  have lt (v : Place K) (a : 𝓞 K) : HeightOneSpectrum.adicAbv K v a < 1 ↔ a ∈ v.asIdeal := v.adicAbv_coe_lt_one_iff ..
  have ne (w : InfinitePlace K) (v : Place K) : ¬w.1.IsEquiv (HeightOneSpectrum.adicAbv K v) := fun e => by
    have : w (2 : ℕ) ≤ 1 := e.le_one_iff.2 (HeightOneSpectrum.adicAbv_natCast_le_one K v 2)
    norm_num [← w.norm_embedding_eq, map_ofNat] at this
  have dense := AbsoluteValue.denseRange_algebraMap_pi (v := f) (by
    rintro (w | v)
    · exact w.isNontrivial
    · obtain ⟨a, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.1.ne_bot
      exact ⟨a, by simpa, ((lt v a).2 m).ne⟩) (by
    rintro (w | v) (w' | v') n e
    · exact n (congrArg _ (InfinitePlace.eq_iff_isEquiv.2 e))
    · exact ne _ _ e
    · exact ne _ _ e.symm
    · exact n (congrArg _ (by ext a; rw [← lt, ← lt]; exact e.lt_one_iff)))
  obtain ⟨a, ha⟩ := dense.exists_dist_lt (Sum.rec b fun v => WithAbs.toAbs _ (c v)) (half_pos h)
  replace ha := (dist_pi_lt_iff (half_pos h)).1 ha
  refine ⟨a, fun w => (dist_triangle _ _ _).trans_lt ((add_lt_add (hb w) ?_).trans_eq (add_halves ε)),
    fun v m => (dist_triangle _ _ _).trans_lt ((add_lt_add (hc v) ?_).trans_eq (add_halves ε))⟩
  · exact (UniformSpace.Completion.dist_eq (b w) (WithAbs.toAbs _ a)).trans_lt (ha (.inl w))
  · rw [dist_eq_norm, ← map_sub]
    exact (FinitePlace.norm_embedding v _).trans_lt ((dist_eq_norm ..).symm.trans_lt (ha (.inr ⟨v, m⟩)))

variable (χ : Idele K →ₜ* Circle)

theorem exists_level : ∃ (S : Finset (Place K)) (r : ℝ), 0 < r ∧ ∀ x, (∀ w, inf w x = 1) → (∀ v, ‖(fin v x).1‖ = 1) →
    (∀ v ∈ S, ‖(fin v x).1 - 1‖ < r) → χ x = 1 := by
  classical
  by_contra! n
  have (i : Finset (Place K) × ℕ) : ∃ x, (∀ w, inf w x = 1) ∧ (∀ v, ‖(fin v x).1‖ = 1) ∧
      (∀ v ∈ i.1, ‖(fin v x).1 - 1‖ < 1 / (i.2 + 1)) ∧ χ x ∉ Circle.centeredArc (Real.pi / 2) := by
    have pos : (0 : ℝ) < 1 / (i.2 + 1) := by positivity
    obtain ⟨x, a, b, c, d⟩ := n i.1 _ pos
    by_contra! n
    exact d (Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ => map_pow χ x k ▸
      n (x ^ k) (by simp [a]) (by simp [b]) fun v m => by rw [map_pow]; exact ((near _ pos).pow_mem (x := fin v x) ⟨b v, c v m⟩ k).2)
  choose x a b c d using this
  have t : Tendsto x (atTop ×ˢ atTop) (𝓝 1) := tendsto_one a b fun v => tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (((eventually_ge_atTop {v}).prod_inl _).mono fun i h => (c i v (h (Finset.mem_singleton_self v))).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)
  obtain ⟨i, h⟩ := (((χ.continuous.tendsto' 1 1 (map_one χ)).comp t).eventually_mem
    (Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial)).exists
  exact d i (by simpa using h)

theorem exists_radius (v : Place K) : ∃ r > 0, ∀ u : (v.adicCompletion K)ˣ, ‖u.1 - 1‖ < r → χ (atFin v u) = 1 ∧ ‖u.1‖ = 1 := by
  obtain ⟨S, r, pos, h⟩ := exists_level χ
  refine ⟨min r 1, by positivity, fun u lt => ?_⟩
  rw [lt_min_iff] at lt
  have one : ‖u.1‖ = 1 := by
    simpa [lt.2.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u.1 - 1) (y := 1) (by simpa using lt.2.ne)
  refine ⟨h _ (by simp) (fun v' => ?_) fun v' _ => ?_, one⟩ <;> rcases eq_or_ne v' v with rfl | n <;> simp [fin_ne, *]

theorem continuous_component (v : Place K) : Continuous fun u => χ (atFin v u) := by
  obtain ⟨r, pos, h⟩ := exists_radius χ v
  exact continuous_of_continuousAt_one (χ.toMonoidHom.comp (atFin v))
    (EventuallyEq.continuousAt (y := 1) (mem_of_superset (near _ pos).mem_nhds_one fun u m => (h u m.2).1))

theorem eq_prod (x : Idele K) : χ x = (∏ w, χ (atInf w (inf w x))) * ∏ᶠ v, χ (atFin v (fin v x)) := by
  classical
  obtain ⟨S, r, pos, h⟩ := exists_level χ
  obtain ⟨T, sub, unit⟩ : ∃ T, S ⊆ T ∧ ∀ v ∉ T, ‖(fin v x).1‖ = 1 :=
    ⟨S ∪ (eventually_cofinite.1 (eventually_unit x)).toFinset, Finset.subset_union_left, by simp +contextual⟩
  rw [finprod_eq_prod_of_mulSupport_subset (s := T), ← map_prod, ← map_prod, ← map_mul, ← div_eq_one, ← map_div]
  · have e (v) : fin v (∏ v ∈ T, atFin v (fin v x)) = if v ∈ T then fin v x else 1 := by
      rw [map_prod, ← Finset.prod_ite_eq T v fun _ => fin v x]
      refine Finset.prod_congr rfl fun v' _ => ?_
      rcases eq_or_ne v v' with rfl | n <;> simp [fin_ne, *]
    refine h _ (fun w => ?_) (fun v => ?_) fun v m => ?_ <;> rw [map_div, map_mul]
    · rw [map_prod, Finset.prod_eq_single w fun _ _ n => inf_ne n.symm _] <;> simp
    · rw [e]; split <;> simp [*]
    · rw [e]; simpa [sub m]
  · refine mulSupport_subset_iff'.2 fun v n => h _ (by simp) (fun v' => ?_) fun v' m => ?_
    · rcases eq_or_ne v' v with rfl | k
      exacts [by simp [unit _ n], by simp [fin_ne k]]
    · simpa [fin_ne (ne_of_mem_of_not_mem (sub m) n)]

theorem eq_one (triv : ∀ a, χ (diag a) = 1) (T : Finset (Place K)) (h : ∀ v ∉ T, ∀ u, χ (atFin v u) = 1) (x) : χ x = 1 := by
  have e (x) : χ x = (∏ w, χ (atInf w (inf w x))) * ∏ v ∈ T, χ (atFin v (fin v x)) := by
    rw [eq_prod χ x, finprod_eq_prod_of_mulSupport_subset _ (mulSupport_subset_iff'.2 fun v n => h v n _)]
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  have (n : ℕ) : ∃ a, (∀ w, dist (inf w x).1 (inf w (diag a)).1 < 1 / (n + 1)) ∧
      ∀ v ∈ T, dist (fin v x).1 (fin v (diag a)).1 < 1 / (n + 1) := by
    obtain ⟨a, p, q⟩ := exists_near T x (lt_min (n.one_div_pos_of_nat (α := ℝ)) (inf w₀ x).norm_pos)
    simp only [lt_min_iff] at p q
    exact ⟨.mk0 a fun z => (p w₀).2.ne (by rw [z, map_zero, dist_zero_right]), fun w => (p w).1, fun v m => (q v m).1⟩
  choose a p q using this
  have lim {F : Type} [NormedField F] {u : ℕ → Fˣ} {y : Fˣ} (h : ∀ n, dist y.1 (u n).1 < 1 / (n + 1)) : Tendsto u atTop (𝓝 y) :=
    Units.isEmbedding_val₀.tendsto_nhds_iff.2 (tendsto_const_nhds.congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (h n).le) tendsto_one_div_add_atTop_nhds_zero_nat))
  have : Tendsto (fun n => χ (diag (a n))) atTop (𝓝 (χ x)) := by
    rw [funext fun n => e (diag (a n)), e x]
    exact (tendsto_finsetProd _ fun w _ => ((χ.continuous.comp (continuous_atInf w)).tendsto _).comp (lim (p · w))).mul
      (tendsto_finsetProd _ fun v m => ((continuous_component χ v).tendsto _).comp (lim (q · v m)))
  simpa [triv, eq_comm] using this

end GaussianFoundations.Ideles
