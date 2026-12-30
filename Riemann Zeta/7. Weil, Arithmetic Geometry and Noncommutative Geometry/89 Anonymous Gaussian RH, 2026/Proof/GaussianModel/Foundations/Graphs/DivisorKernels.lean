-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Defs
import GaussianModel.Foundations.MovingDivisors.Basic
import GaussianModel.Foundations.Curve.PurePlaces

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {φ ψ : Z → ℝ} {X Y : L.Sub ι}

namespace Point
variable [Graphs.Normalised c] (y : c.Point) {v v' : L.Place}

theorem unit_eq_zero (h : v ∉ y.Ω univ) : y.unit v = 0 := (y.unit_nonneg v).eq_of_not_lt' fun l => h ⟨_, trivial, pure_of_unit l⟩
theorem graph_nonneg (h : IsProfile φ) (v) : 0 ≤ y.graph φ v := mul_nonneg (y.unit_nonneg v) (h.nonneg _)
theorem ae_graph_nonneg (h : IsProfile φ) : 0 ≤ᵐ[volume] y.graph φ := .of_forall (y.graph_nonneg h)
theorem graph_mono (h : φ ≤ ψ) : y.graph φ ≤ y.graph ψ := fun v => mul_le_mul_of_nonneg_left (h _) (y.unit_nonneg v)
@[simp] theorem graph_zero : y.graph 0 = 0 := funext fun _ => mul_zero _
theorem graph_add : y.graph (φ + ψ) = y.graph φ + y.graph ψ := funext fun _ => mul_add ..
theorem graph_sub : y.graph (φ - ψ) = y.graph φ - y.graph ψ := funext fun _ => mul_sub ..
theorem graph_smul (h : ℝ) : y.graph (h • φ) = h • y.graph φ := funext fun _ => mul_left_comm ..
theorem graph_sup : y.graph (φ ⊔ ψ) = y.graph φ ⊔ y.graph ψ := funext fun v => mul_max_of_nonneg _ _ (y.unit_nonneg v)
theorem graph_inf : y.graph (φ ⊓ ψ) = y.graph φ ⊓ y.graph ψ := funext fun v => mul_min_of_nonneg _ _ (y.unit_nonneg v)

namespace Normal
variable {y} (n : y.Normal)
include n

theorem lintegral_eq {f : Z → ℝ≥0∞} (m : Measurable f) : ∫⁻ v, .ofReal (y.unit v) * f (y.offset v) = ∫⁻ σ, f σ := by
  rw [← n.preserving.lintegral_comp m, lintegral_withDensity_eq_lintegral_mul _ y.measurable_unit.ennreal_ofReal (by fun_prop)]; rfl

theorem integral_graph (m : AEStronglyMeasurable φ) : ∫ v, y.graph φ v = ∫ σ, φ σ := by
  rw [← n.preserving.map_eq] at m ⊢
  rw [integral_map (by fun_prop) m, integral_withDensity_eq_integral_toReal_smul y.measurable_unit.ennreal_ofReal (by simp)]
  simp [graph, y.unit_nonneg]

theorem integrable_graph (i : Integrable φ) : Integrable (y.graph φ) := by
  have := n.preserving.integrable_comp_of_integrable i
  rw [integrable_withDensity_iff_integrable_smul' y.measurable_unit.ennreal_ofReal (by simp)] at this
  unfold graph; simpa [y.unit_nonneg] using this

theorem ae_offset {p : Z → Prop} (h : ∀ᵐ σ, p σ) : ∀ᵐ v, 0 < y.unit v → p (y.offset v) := by
  simpa [ae_withDensity_iff y.measurable_unit.ennreal_ofReal] using n.preserving.quasiMeasurePreserving.ae h

theorem frequently {S : Set Z} (m : MeasurableSet S) (h : volume S ≠ 0) : ∃ᵐ v, 0 < y.unit v ∧ y.offset v ∈ S := fun k => h <| by
  rw [← n.preserving.measure_preimage m.nullMeasurableSet, measure_eq_zero_iff_ae_notMem, ae_withDensity_iff y.measurable_unit.ennreal_ofReal]
  simpa using k

theorem exists_place {p : L.Place → Prop} (h : ∀ᵐ v, p v) : ∃ v, 0 < y.unit v ∧ p v :=
  ((n.frequently .univ (NeZero.ne _)).and_eventually h).exists.imp fun _ h => ⟨h.1.1, h.2⟩

theorem integral_abs_graph (h : IsProfile φ) (h' : IsProfile ψ) : ∫ v, |y.graph φ v - y.graph ψ v| = Z.dist₁ φ ψ := by
  rw [Flow.dist₁, ← n.integral_graph (φ := fun σ => |φ σ - ψ σ|) (h.integrable.sub h'.integrable).abs.1]
  simp only [graph, ← mul_sub, abs_mul, abs_of_nonneg (y.unit_nonneg _)]

theorem graph_shift (u : Z) (φ) : (u • y).graph φ =ᵐ[volume] y.graph (Z.shift u φ) := (n.unit_smul u).mono fun v e => by
  by_cases m : v ∈ y.Ω univ
  · simp [graph, e, offset_smul m, Flow.shift]
  · simp [graph, e, y.unit_eq_zero m]

theorem excAt_tr (p : 0 < y.unit v) (p' : 0 < y.unit v') {u u' : Z} (e : u * y.offset v = u' * y.offset v') (h : c.Alg X) (h' : c.Alg Y) (a) :
    excessAtDepth (c.tr u X) (c.tr u Y) v (y.unit v * (Z.exp u * a)) = excessAtDepth (c.tr u' X) (c.tr u' Y) v' (y.unit v' * (Z.exp u' * a)) := by
  have := n.tailOf_tr p p' (u := u⁻¹ * u') (by rw [mul_assoc, ← e]; simp) (.fst + .snd) (c.alg_tr u (c.Alg.prod h h')) (Z.exp u * a)
  rw [tr_tr, mul_inv_cancel_left, PHom.map_prod _ h h', PHom.map_prod _ h h',
    show Z.exp (u⁻¹ * u') * (Z.exp u * a) = Z.exp u' * a by have := Z.exp_pos u; simp; field_simp] at this
  simp only [excessAtDepth, this, rk_tr]

theorem exists_local (h : c.Alg X) (h' : c.Alg Y) : ∃ G : Z × ℝ → ℝ, Continuous G ∧ (∀ σ, ∀ a ≤ 0, G (σ, a) = 0) ∧
    ∀ v u a, excessUpToDepth (c.tr u X) (c.tr u Y) v (y.unit v * (Z.exp u * a)) = y.unit v * (Z.exp u * G (u * y.offset v, a)) := by
  obtain ⟨w, p, -⟩ := n.exists_place (.of_forall fun _ => trivial)
  obtain ⟨s, cs, hs⟩ : ∃ s : Z → Z, Continuous s ∧ ∀ σ, s σ * y.offset w = σ := ⟨(· * (y.offset w)⁻¹), by fun_prop, by simp⟩
  have k σ := mul_pos p (Z.exp_pos (s σ))
  refine ⟨fun x => excessUpToDepth (c.tr (s x.1) X) (c.tr (s x.1) Y) w (y.unit w * Z.exp (s x.1) * x.2) / (y.unit w * Z.exp (s x.1)),
    .div₀ (continuous_excessUpToDepth ((c.continuous_tr X).comp cs.fst') ((c.continuous_tr Y).comp cs.fst') (by fun_prop) w) (by fun_prop) fun x => (k _).ne',
    fun σ a l => by simp only [excessUpToDepth_of_nonpos _ _ _ (mul_nonpos_of_nonneg_of_nonpos (k σ).le l), zero_div], fun v u a => ?_⟩
  obtain e | q := (y.unit_nonneg v).eq_or_lt
  · simp [← e]
  dsimp only
  rw [excessUpToDepth_mul _ _ _ (k _), mul_div_cancel_left₀ _ (k _).ne', ← mul_assoc, excessUpToDepth_mul _ _ _ (mul_pos q (Z.exp_pos u))]
  simp only [mul_assoc, n.excAt_tr q p (u := u) (u' := s (u * y.offset v)) (hs _).symm h h']

theorem excMod_pullback (h : c.Alg X) (h' : c.Alg Y) (p : IsProfile φ) (u : Z) :
    excMod (y.graph (Z.pullback u φ)) (c.tr u X) (c.tr u Y) = Z.exp u * excMod (y.graph φ) X Y := by
  obtain ⟨G, k, -, e⟩ := n.exists_local h h'
  have m : AEStronglyMeasurable fun σ => G (σ, φ σ) := k.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk p.integrable.1)
  have key u : excMod (y.graph (Z.pullback u φ)) (c.tr u X) (c.tr u Y) = Z.exp u * ∫ σ, G (σ, φ σ) := by
    rw [← Flow.integral_pullback, ← n.integral_graph (φ := Z.pullback u fun σ => G (σ, φ σ))
      ((m.comp_measurePreserving (measurePreserving_mul_left volume u)).const_mul _)]
    exact integral_congr_ae (.of_forall fun v => e v u _)
  have := key 1
  rw [show Z.pullback 1 φ = φ by ext; simp [Flow.pullback]] at this
  rw [key]; simp_all

end Normal
end Point

variable (c) [RegularDivisors L] [MovingDivisors c] [Graphs.Core c]

omit [RegularDivisors L] in
theorem coe_graph (h : IsProfile φ) : ∀ᶠ y in c.generic, c.graph φ y =ᵐ[volume] y.graph φ := Div.coe_of (c.movingDiv_graph h)

omit [RegularDivisors L] in
theorem mass_graph (h : IsProfile φ) : (c.graph φ).mass = ∫ σ, φ σ := by
  obtain ⟨y, n, e, m⟩ := (c.normal.and ((c.coe_graph h).and (c.graph φ).mass_eq)).exists
  rw [← m, integral_congr_ae e, n.integral_graph h.integrable.1]

omit [RegularDivisors L] in
theorem dist_graph (h : IsProfile φ) (h' : IsProfile ψ) : dist (c.graph φ) (c.graph ψ) = Z.dist₁ φ ψ := by
  obtain ⟨y, n, e, e', m⟩ := (c.normal.and ((c.coe_graph h).and ((c.coe_graph h').and ((c.graph φ).dist_eq (c.graph ψ))))).exists
  rw [m, ← n.integral_abs_graph h h']; exact integral_congr_ae ((e.sub e').fun_comp abs)

omit [RegularDivisors L] in
@[simp] theorem graph_zero : c.graph 0 = 0 := Div.of_eq (by simpa using Div.coe_zero)

omit [RegularDivisors L] in
theorem graph_add (h : IsProfile φ) (h' : IsProfile ψ) : c.graph (φ + ψ) = c.graph φ + c.graph ψ := Div.of_eq <| by
  filter_upwards [c.coe_graph h, c.coe_graph h', (c.graph φ).coe_add (c.graph ψ)] with y e e' k using y.graph_add ▸ k.trans (e.add e')

omit [RegularDivisors L] in
theorem graph_sup (h : IsProfile φ) (h' : IsProfile ψ) : c.graph (φ ⊔ ψ) = c.graph φ ⊔ c.graph ψ := Div.of_eq <| by
  filter_upwards [c.coe_graph h, c.coe_graph h', (c.graph φ).coe_sup (c.graph ψ)] with y e e' k using y.graph_sup ▸ k.trans (e.sup e')

omit [RegularDivisors L] in
theorem graph_inf (h : IsProfile φ) (h' : IsProfile ψ) : c.graph (φ ⊓ ψ) = c.graph φ ⊓ c.graph ψ := Div.of_eq <| by
  filter_upwards [c.coe_graph h, c.coe_graph h', (c.graph φ).coe_inf (c.graph ψ)] with y e e' k using y.graph_inf ▸ k.trans (e.inf e')

omit [RegularDivisors L] in
theorem graph_mono (h : IsProfile φ) (h' : IsProfile ψ) (l : φ ≤ ψ) : c.graph φ ≤ c.graph ψ := by
  rw [← sup_eq_right, ← c.graph_sup h h', sup_eq_right.2 l]

omit [RegularDivisors L] in
theorem graph_shift (h : IsProfile φ) (u) : c.graph (Z.shift u φ) = (c.graph φ).tr u := Div.of_eq <| by
  filter_upwards [c.eventually_smul (c.coe_graph h), c.normal] with y e n
  rw [Div.coe_tr]; exact (e u).trans (n.graph_shift u φ)

omit [RegularDivisors L] in
theorem pureOn_graph (h : IsProfile φ) {S : Set Z} (s : φ.support ⊆ S) : (c.graph φ).PureOn S := by
  filter_upwards [c.coe_graph h, Div.coe_zero] with y e z
  filter_upwards [e, z] with v e z m
  rw [e, z]
  by_contra n
  exact m ⟨_, s (right_ne_zero_of_mul n), Point.pure_of_unit ((y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul n))⟩

theorem eventually_graph : ∀ᶠ y in c.generic, ∀ φ, IsProfile φ → (c.graph φ).Good y ∧ c.graph φ y =ᵐ[volume] y.graph φ := by
  obtain ⟨T, f, p, s⟩ : ∃ (T : Type) (f : T → Z → ℝ), (∀ t, IsProfile (f t)) ∧ ∀ φ, IsProfile φ → ∃ t, f t = φ :=
    ⟨{φ // IsProfile φ}, (·.1), (·.2), by simp⟩
  let _ : PseudoMetricSpace T := .induced (fun t => (p t).integrable.toL1 _) inferInstance
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : SecondCountableTopology T := TopologicalSpace.secondCountableTopology_induced _ _ _
  have d (t t' : T) : dist t t' = Z.dist₁ (f t) (f t') := by
    change dist (Integrable.toL1 _ _) (Integrable.toL1 _ _) = _
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl
  have k : Continuous fun t => c.graph (f t) := (Isometry.of_dist_eq fun t t' => by rw [d, c.dist_graph (p t) (p t')]).continuous
  obtain ⟨S, cS, dS⟩ := TopologicalSpace.exists_countable_dense T
  filter_upwards [eventually_separable (TopologicalSpace.isSeparable_range k) (.of_forall Div.isClosed_good) fun D _ => D.good, c.normal,
    (eventually_countable_ball cS).2 fun t _ => c.coe_graph (p t)] with y g n e φ h
  obtain ⟨t, rfl⟩ := s φ h
  rw [forall_mem_range] at g
  have iso {J : T → L.Place → ℝ} (i : ∀ t, Integrable (J t)) (h : ∀ t t', ∫ v, |J t v - J t' v| = Z.dist₁ (f t) (f t')) :
      Continuous fun t => (i t).toL1 _ := (Isometry.of_dist_eq fun t t' => by
    rw [d, ← h, dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl).continuous
  have := (iso (fun t => (c.graph (f t)).integrable y) fun t t' => by rw [← (g t).dist_eq (g t'), c.dist_graph (p t) (p t')]).ext_on dS
    (iso (fun t => n.integrable_graph (p t).integrable) fun t t' => n.integral_abs_graph (p t) (p t'))
    fun t m => (Integrable.toL1_eq_toL1_iff ..).2 (e t m)
  exact ⟨g t, (Integrable.toL1_eq_toL1_iff ..).1 (congrFun this t)⟩

omit [RegularDivisors L] in
@[simp] theorem alg_K (k φ) : c.Alg (c.K k φ) := Div.alg_K _ _
@[simp] theorem on_K (k φ) : On c.σ.sites (c.K k φ) := Div.on_K _ _
@[simp] theorem K_zero (k) : c.K k 0 = ⊤ := by simp [K]
theorem rk_K (h : IsProfile φ) (k : ℕ) : rk (c.K k φ) = max (k - ∫ σ, φ σ) 0 := by rw [K, Div.rk_K, c.mass_graph h]

theorem rk_K_inf_T (h : IsProfile φ) {k : ℕ} {w : ℝ} (l : w ≤ k) : rk (c.K k φ ⊓ c.σ.T k w) = max (w - ∫ σ, φ σ) 0 := by
  rw [K, Div.rk_K_inf_T _ l, c.mass_graph h]

theorem comap_widen_K {j k} (h : j ≤ k) (φ) : (c.K k φ).comap (.widen h) = c.K j φ := Div.comap_widen _ h
theorem K_sup (h : IsProfile φ) (h' : IsProfile ψ) (k) : c.K k (φ ⊔ ψ) = c.K k φ ⊓ c.K k ψ := by simp [K, c.graph_sup h h']
theorem K_anti (h : IsProfile φ) (h' : IsProfile ψ) (l : φ ≤ ψ) (k) : c.K k ψ ≤ c.K k φ := Div.K_anti (c.graph_mono h h' l) k
omit [RegularDivisors L] in
theorem K_shift (h : IsProfile φ) (k u) : c.K k (Z.shift u φ) = c.tr u (c.K k φ) := by rw [K, c.graph_shift h, Div.K_tr, K]
theorem dist_K_le (h : IsProfile φ) (h' : IsProfile ψ) (k) : dist (c.K k φ) (c.K k ψ) ≤ Z.dist₁ φ ψ := c.dist_graph h h' ▸ Div.dist_K_le ..

end GaussianFoundations.Curve
