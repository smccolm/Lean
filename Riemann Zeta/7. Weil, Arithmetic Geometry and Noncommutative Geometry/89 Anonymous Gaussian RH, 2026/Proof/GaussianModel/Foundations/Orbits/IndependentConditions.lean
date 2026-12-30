-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Orbits.Staircase
import GaussianModel.Foundations.Orbits.ClosedOrbits

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Places MeasureTheory Filter Topology Finset Orbits
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {c : Curve L Z} [MovingDivisors c] [Graphs c]
  {Ω : Set Z} {τ ε : ℝ} {v : L.Place}

theorem eventually_land {Y : L.Sub Unit} (e : c.Expr Y) (o : On c.σ.sitesᶜ Y) (τ₀ : 0 < τ) (pos : 0 < ε) :
    ∀ᶠ u in Filter.comap Z.pos atTop, ∀ᶠ P in Orbits.fine Ω, ∀ k i, exc ((c.σ.Γ k (Sheaf.sheaf (c.tr u Y))).reindex (.prodPUnit _))
      (c.K k (bar τ (P.set i)) ⊔ (c.tr (u * P.pt i) Y).pow _) ≤ ε * P.vol i := by
  obtain ⟨r, δ, δ₀, h⟩ := c.high_translates e o τ₀ pos
  filter_upwards [tendsto_comap.eventually_ge_atTop r] with u l
  filter_upwards [eventually_fine δ₀] with P f k i
  have m := compact_slide (P.pt i)⁻¹ (P.compact i)
  have a := c.alg_tr u (c.alg_of_expr e)
  have b := c.alg_K k (bar τ (slide (P.pt i)⁻¹ (P.set i)))
  specialize h u l _ m.measurableSet (fun σ m => by rw [Metric.mem_ball, ← dist_mul_right _ _ (P.pt i)]; simpa using f.2 i m) k
  rw [← bar, ← (c.tr (P.pt i)).exc_apply_apply (c.alg_of_const (c.σ.const_Γ ..)) (by in_class), c.tr_const (c.σ.const_Γ ..),
    PHom.map_sup _ (c.Alg.left b) (c.Alg.right a), PHom.map_left _ b, PHom.map_right _ a, ← c.K_shift (isProfile_bar τ₀.le m), ← bar_slide,
    volume_slide, ← excess_reindex _ _ (.prodPUnit _), reindex_sup, ← pow_eq_right, c.tr_tr] at h
  convert h using 3
  ext; simp [slide, Set.preimage_preimage]

variable [Fibres c]

omit [RegularDivisors L] in
theorem tendsto_packing (inj : ∀ s ∈ Ω, ∀ s' ∈ Ω, s⁻¹ * s' ∈ c.stab v → s = s') (τ₀ : 0 ≤ τ) (P : Packing Ω) :
    Tendsto (fun k => exc ⊤ (inter fun i => val v (c.K k (bar τ (P.set i))))) atTop (𝓝 (τ * ∑ i, P.vol i)) := by
  have p i := isProfile_bar τ₀ (P.compact i)
  simpa only [Fibres.corank_eq_excess_top, c.mass_graph (p _), integral_bar (P.compact _).measurableSet, mul_sum, K] using
    c.tendsto_corank_val v P.compact (fun i => c.pureOn_graph (p i) Set.support_indicator_subset)
      fun i j n s m s' m' h => (P.disjoint n).ne_of_mem m m' (inj _ (P.subset i m) _ (P.subset j m') h)

omit [Fibres c] in
theorem eventually_exc_top_val_eq_mul_volume (m : MeasurableSet Ω) (b : Bornology.IsBounded Ω) (τ₀ : 0 ≤ τ) (v : L.Place) :
    ∀ᶠ k in atTop, exc ⊤ (val v (c.K k (bar τ Ω))) = τ * volume.real Ω := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ σ, bar τ Ω σ)] with k l
  rw [← integral_bar m, ← c.exc_top_K_eq_integral (φ := bar τ Ω) (.const m b τ₀) l]; simp [Orbits.excess_top₂]

theorem Family.abs_sub_le (𝒴 : c.Family) (m : MeasurableSet Ω) (b : Bornology.IsBounded Ω) (inj : ∀ s ∈ Ω, ∀ s' ∈ Ω, s⁻¹ * s' ∈ c.stab v → s = s')
    (τ₀ : 0 < τ) (pos : 0 < ε) : ∀ᶠ u in Filter.comap Z.pos atTop, ∀ᶠ k in atTop,
      |exc (val v (𝒴.sections u k)) (val v (c.K k (bar τ Ω))) - τ * ∫ z in Ω, 𝒴.share v (u * z)| ≤ ε := by
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt pos (#(univ : Finset 𝒴.ι) * (volume.real Ω + 2 + τ * volume.real Ω) + 2 * τ + 1)
  filter_upwards [eventually_all.2 fun j => eventually_land (Ω := Ω) (𝒴.expr j) (𝒴.off j) τ₀ η₀] with u land
  have := fine_neBot m b
  obtain ⟨P, land, ⟨gap, _⟩, sum⟩ := ((eventually_all.2 land).and ((eventually_fine η₀).and
    (Metric.tendsto_nhds.1 (tendsto_sum b (f := fun z => 𝒴.share v (u * z)) (by fun_prop)) η η₀))).exists
  have e j := c.expr_tr u (𝒴.expr j)
  filter_upwards [eventually_all.2 fun j => c.enough_sections (c.reg_of_alg (c.alg_of_expr (e j))) (c.isBundle_of_expr (e j)) (c.on_tr u (𝒴.off j)) η₀,
    (tendsto_packing inj τ₀.le P).eventually_const_lt (sub_lt_self _ η₀), c.eventually_exc_top_val_eq_mul_volume m b τ₀.le v,
    eventually_all.2 fun i => c.eventually_exc_top_val_eq_mul_volume (P.compact i).measurableSet (P.compact i).isBounded τ₀.le v] with k fill onto whole part
  have on φ := on_val v (c.on_K k φ)
  set N := val v (c.K k (bar τ Ω))
  set M := inter fun i => val v (c.K k (bar τ (P.set i)))
  have le : N ≤ M := le_inter_iff.2 fun i => (val v).mono <| c.K_anti (isProfile_bar τ₀.le (P.compact i)) (.const m b τ₀.le)
    (Set.indicator_le_indicator_of_subset (P.subset i) fun _ => τ₀.le) k
  have rest : exc M N = exc ⊤ N - exc ⊤ M := by simp [excess_of_ge₂ le, Orbits.excess_top₂]
  let G j := (c.σ.Γ k (Sheaf.sheaf (c.tr u (𝒴.Y j)))).reindex (.prodPUnit _)
  have key := abs_excess_sub_sum_le univ (K := fun i => val v (c.K k (bar τ (P.set i)))) (G := fun j => val v (G j))
    (Q := fun j i => val v (c.tr (u * P.pt i) (𝒴.Y j))) (e := η * volume.real Ω) (d := η * (2 + τ * volume.real Ω)) (by positivity) (fun _ => on _)
    (fun j _ _ => on_val v (c.on_tr _ (𝒴.off j))) (fun j _ => ?_) fun j _ => ?_
  · have s : val v (𝒴.sections u k) = univ.sup fun j => val v (G j) :=
      (c.place v).const.map_finsetSup fun _ _ => c.C.toClass.reindex (c.σ.const_Γ ..)
    simp only [part, mul_assoc, ← mul_sum, ← s] at key
    change |exc _ M - τ * P.sum fun z => 𝒴.share v (u * z)| ≤ _ at key
    rw [Real.dist_eq, abs_lt] at sum
    rw [abs_le] at key ⊢
    constructor
    · linarith [key.1, mul_lt_mul_of_pos_left sum.1 τ₀, excess_mono₃ (le_refl (val v (𝒴.sections u k))) le, mul_pos τ₀ η₀]
    · linarith [key.2, mul_lt_mul_of_pos_left sum.2 τ₀, excess_triangle₄ (val v (𝒴.sections u k)) M N, mul_lt_mul_of_pos_left gap τ₀]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.sum_vol_le b) η₀.le)
    rw [mul_sum]
    refine sum_le_sum fun i _ => le_trans ?_ (((val v).excess_spec_le ..).trans (land j k i))
    rw [val_sup_pow v (On.indep_compl (c.on_K _ _) (c.on_tr _ (𝒴.off j)))]
  · have h := fill j v _ M (c.on_tr u (𝒴.off j)) ((On _).inter fun _ => on _)
    rw [← excess_reindex _ _ (.prodPUnit (Fin k)), ← Lax.map_reindex, show (M.left Unit).reindex (.prodPUnit (Fin k)) = M by ext; simp, Fibres.corank_eq_excess_top, c.rk_tr] at h
    simp only [part, Spec.rk_eq, c.rk_tr, ← sum_mul, ← mul_sum]
    refine le_trans ?_ h
    nlinarith [mul_le_mul_of_nonneg_left onto.le (rk_nonneg (𝒴.Y j)), rk_le_one (𝒴.Y j), exc_nonneg M N]

namespace Periodic

theorem exc_sections_mem_Icc (v : c.Periodic) {𝒴 : c.Family} {a b : ℝ} (h : ∀ z, 𝒴.share v.place z ∈ Set.Icc a b) (τ₀ : 0 < τ) (pos : 0 < ε) :
    ∀ᶠ u in Filter.comap Z.pos atTop, ∀ᶠ k in atTop, exc (val v.place (𝒴.sections u k)) (val v.place (c.K k (bar τ (domain v.period)))) ∈
      Set.Icc (τ * (Z.pos v.period * a) - ε) (τ * (Z.pos v.period * b) + ε) := by
  refine (𝒴.abs_sub_le measurableSet_domain isBounded_domain (fun _ m _ => v.eq_of_mem m) τ₀ pos).mono fun u e => e.mono fun k e => ?_
  have i {f : Z → ℝ} (c : Continuous f) : IntegrableOn f (domain v.period) :=
    (c.continuousOn.integrableOn_compact isBounded_domain.isCompact_closure).mono_set subset_closure
  have j := i (f := fun z => 𝒴.share v.place (u * z)) (by fun_prop)
  have p := mul_le_mul_of_nonneg_left (integral_mono (i continuous_const) j fun _ => (h _).1) τ₀.le
  have q := mul_le_mul_of_nonneg_left (integral_mono j (i continuous_const) fun _ => (h _).2) τ₀.le
  rw [setIntegral_const, volume_domain v.pos, smul_eq_mul] at p q
  constructor <;> linarith [abs_le.1 e]

theorem chain (τ₀ : 0 < τ) (I : Finset c.Periodic) (diff : ∀ v ∈ I, ∀ v' ∈ I, v ≈ v' → v = v') (𝒴 : c.Family) (a : ℝ)
    (big : ∀ v ∈ I, ∀ z, 1 - a ≤ 𝒴.share v.place z) (pos : 0 < ε) : ∀ᶠ u in Filter.comap Z.pos atTop, ∀ᶠ k in atTop,
      ∀ (κ : Type) [Finite κ] (E : L.Sub (Fin k × κ)), Neutral E → ∑ v ∈ I, c.conditions (c.place v.place) E τ (domain v.period) ≤
        exc ((𝒴.sections u k).left κ) E + Nat.card κ * (a * τ * ∑ v ∈ I, Z.pos v.period + ε) := by
  classical
  induction I using Finset.strongInduction generalizing 𝒴 a ε with | H I ih
  obtain rfl | ne := I.eq_empty_or_nonempty
  · exact .of_forall fun _ => .of_forall fun _ κ _ _ _ => add_nonneg (exc_nonneg ..) (by simp; positivity)
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt pos (τ * ∑ v ∈ I, Z.pos v.period + 3)
  obtain ⟨v, m, sep⟩ := shares.exists_first ne fun v m v' m' θ e => diff v m v' m' ⟨θ, e⟩
  obtain ⟨𝒲, low, high⟩ := sep η η₀
  obtain ⟨𝒴', mul, le⟩ := 𝒴.exists_mul 𝒲
  have mem (𝒴 : c.Family) v z : 𝒴.share v z ∈ Set.Icc 0 1 := ⟨rk_nonneg _, rk_le_one _⟩
  filter_upwards [v.exc_sections_mem_Icc (fun z => ⟨big v m z, (mem ..).2⟩) τ₀ η₀,
    v.exc_sections_mem_Icc (fun z => ⟨(mem 𝒴' ..).1, (mul ..).trans_le ((mul_le_of_le_one_left (mem ..).1 (mem ..).2).trans (low z).le)⟩) τ₀ η₀,
    ih _ (erase_ssubset m) (fun v m v' m' => diff v (mem_of_mem_erase m) v' (mem_of_mem_erase m')) 𝒴' (a + η) (fun w m z => by
      obtain ⟨n, m⟩ := mem_erase.1 m
      rw [mul]; nlinarith [big w m z, high w m n z, (mem 𝒴 w.place z).2, (mem 𝒲 w.place z).2]) η₀] with u one two ih
  filter_upwards [one, two, ih] with k ⟨one, _⟩ ⟨_, two⟩ ih κ _ E n
  specialize ih κ E n
  have step := exc_top_sup_le_chain_step (val v.place E) ((val v.place (c.K k (bar τ (domain v.period)))).left κ)
    ((val v.place (𝒴.sections u k)).left κ) ((val v.place (𝒴'.sections u k)).left κ)
  have drop := (val v.place).excess_spec_le ((𝒴.sections u k).left κ) (E ⊔ (𝒴'.sections u k).left κ)
  rw [val_sup _ n (Neutral.left (c.C.neutral (𝒴'.const_sections u k))), Lax.map_left, Lax.map_left] at drop
  have add : exc ((𝒴.sections u k).left κ) E = exc ((𝒴.sections u k).left κ) (E ⊔ (𝒴'.sections u k).left κ) + exc ((𝒴'.sections u k).left κ) E := by
    simp only [exc, sup_comm E, ← sup_assoc, sup_eq_left.2 (left_mono (κ := κ) (le u k))]; ring
  have whole : exc ⊤ (val v.place (c.K k (bar τ (domain v.period)))) ≤ τ * Z.pos v.period := by
    rw [Orbits.excess_top₂, Spec.rk_eq, c.rk_K (φ := bar _ _) (.const measurableSet_domain isBounded_domain τ₀.le), integral_bar measurableSet_domain,
      volume_domain v.pos, sub_le_comm, Nat.card_fin]
    exact le_max_left ..
  have top := excess_left₂ (κ := κ) ⊤ (val v.place (c.K k (bar τ (domain v.period))))
  rw [left_top] at top
  rw [top, excess_left₂, excess_left₂] at step
  simp only [← add_sum_erase _ _ m] at small ⊢
  rw [conditions, place_apply, place_apply]
  have t {x y : ℝ} (l : x ≤ y) := mul_le_mul_of_nonneg_left l (Nat.card κ).cast_nonneg
  linarith [t one, t two, t whole, t small.le]

theorem sum_conditions_le {α : Type*} (I : Finset α) (v : α → c.Periodic) (diff : ∀ i ∈ I, ∀ j ∈ I, v i ≈ v j → i = j) (τ₀ : 0 < τ)
    (P : ∀ i, Packing (domain (v i).period)) (pos : 0 < ε) : ∀ᶠ k in atTop, ∀ (κ : Type) [Finite κ] (E : L.Sub (Fin k × κ)), Neutral E →
      ∑ i ∈ I, ∑ j, c.conditions (c.place (v i).place) E τ ((P i).set j) ≤ exc ⊤ E + Nat.card κ * ε := by
  classical
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt pos (#I + 1)
  obtain ⟨𝒴, e⟩ := Family.exists_one (c := c)
  obtain ⟨u, h⟩ := (tendsto_real.eventually <| chain τ₀ (I.image v)
    (forall_mem_image.2 fun i m => forall_mem_image.2 fun j n e => congrArg v (diff i m j n e)) 𝒴 0 (by simp [e]) η₀).exists
  filter_upwards [h, I.eventually_all.2 fun i _ => (tendsto_packing (fun _ m _ => (v i).eq_of_mem m) τ₀.le (P i)).eventually_const_lt (sub_lt_self _ η₀),
    I.eventually_all.2 fun i _ => eventually_all.2 fun j => c.eventually_exc_top_val_eq_mul_volume ((P i).compact j).measurableSet ((P i).compact j).isBounded τ₀.le (v i).place]
    with k h onto part κ _ E n
  specialize h κ E n
  rw [sum_image (g := v) fun i m j n e => diff i m j n (e ▸ Setoid.refl _)] at h
  have t {x y : ℝ} (l : x ≤ y) := mul_le_mul_of_nonneg_left l (Nat.card κ).cast_nonneg
  refine (sum_le_sum (g := fun i => c.conditions (c.place (v i).place) E τ (domain (v i).period) + Nat.card κ * η) fun i m => ?_).trans ?_
  · refine (sum_jetCorank_le _ fun j => (Places.val (v i).place).mono <| c.K_anti (isProfile_bar τ₀.le ((P i).compact j)) (.const measurableSet_domain isBounded_domain τ₀.le)
      (Set.indicator_le_indicator_of_subset ((P i).subset j) fun _ => τ₀.le) k).trans (add_le_add le_rfl (t ?_))
    simp only [part i m, ← mul_sum]; linarith [onto i m]
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith [t small.le, excess_mono₃ (le_top (a := (𝒴.sections (Z.real u) k).left κ)) (le_refl E)]

end Periodic
end GaussianFoundations.Curve
