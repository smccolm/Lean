-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Basic
import GaussianModel.Foundations.Sheaves.Reduction.Length
import GaussianModel.Foundations.Sheaves.Reduction.TorsionSheaves

noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {F G : L.Sheaf ι} {X X' : L.Sub ι} {Y : L.Sub κ}
  {Q : L.Sub Unit} {S : Set Site} (v : L.Place) (f : Mat ι κ) {V : L.Div}

theorem on_val (h : On S X) : On S (val v X) := h.imp fun _ h => ⟨h.1, h.2.1, fun g hg => by rw [← val_perm, h.2.2 g hg]⟩
theorem on_image (h : Lies S F) : On S (image v F) := h.imp fun _ h => ⟨h.1, h.2.1, fun g hg => by rw [← image_move, h.2.2 g hg]⟩
theorem indep_val (h : Indep X Y) : Indep (val v X) (val v Y) := h.imp fun _ h => ⟨on_val v h.1, on_val v h.2⟩
theorem indep_image {G : L.Sheaf κ} (h : Sheaf.Apart F G) : Indep (image v F) (image v G) := h.imp fun _ h => ⟨on_image v h.1, on_image v h.2⟩
theorem dist_val_perm (g) (X X' : L.Sub ι) : dist (val v (perm g X)) (val v (perm g X')) = dist (val v X) (val v X') := by simp [val_perm]

@[simp] theorem image_sup (F G : L.Sheaf ι) : image v (F ⊔ G) = image v F ⊔ image v G := by simp [Lin.Sub.sup_eq_map]
theorem image_le_val (F : L.Sheaf ι) : image v F ≤ val v (sat F) := by simpa using (image v).mono (le_sheaf_sat F)

theorem image_smul {I : L.Sheaf Unit} (h : Sheaf.Apart I F) : image v (I • F) = image v F ⊓ (image v I).pow ι := by
  rw [smul_def, Lax.map_reindex, image_product v h]; ext; simp [and_comm]

theorem image_mul {I I' : L.Sheaf Unit} (h : Sheaf.Apart I I') : image v (I * I') = image v I ⊓ image v I' := by
  rw [mul_def, image_smul v h, pow_unit, inf_comm]

theorem image_words {I : ℕ → L.Sheaf Unit} {m} (h : Separate I m) (k) : image v (words I m k) = sorted (fun i => image v (I i)) m k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih => cases k <;> simp [words_succ, sorted_succ, image_mul v (apart_words h.last _), ih h.init]

theorem val_tens (h : Indep X Y) : val v (X.tens Y) = (val v X).tens (val v Y) :=
  eq_of_le_of_rk_le (by simpa [tens] using (val v).inf_le (X.left κ) (Y.right ι)) (by simp [rk_tens h, rk_tens (indep_val v h)])

theorem val_inf_pow (h : Indep X Q) : val v (X ⊓ Q.pow ι) = val v X ⊓ (val v Q).pow ι :=
  eq_of_le_of_rk_le (by simpa using (val v).inf_le X (Q.pow ι)) (by simp [rk_inf_pow h, rk_inf_pow (indep_val v h)])

theorem val_sup_iff : val v (X ⊔ X') = val v X ⊔ val v X' ↔ val v (X ⊓ X') = val v X ⊓ val v X' := by
  have := rk_sup_add_inf (val v X) (val v X')
  have := rk_sup_add_inf X X'
  refine ⟨fun h => eq_of_le_of_rk_le ((val v).inf_le ..) ?_, fun h => (eq_of_le_of_rk_le ((val v).sup_le ..) ?_).symm⟩ <;>
    simp only [← h, Spec.rk_eq] at * <;> linarith

theorem val_sup_pow (h : Indep X Q) : val v (X ⊔ Q.pow ι) = val v X ⊔ (val v Q).pow ι := by
  rw [(val_sup_iff v).2 (by simpa using val_inf_pow v h), Lax.map_pow]

theorem val_left_sup_right (h : Indep X Y) : val v (X.left κ ⊔ Y.right ι) = (val v X).left κ ⊔ (val v Y).right ι := by
  rw [(val_sup_iff v).2 (by simpa [tens] using val_tens v h)]; simp

theorem val_map (h : Neutral X) : val v (X.map f) = (val v X).map f := by
  rw [← image_sheaf v (Bdl.map h.1), sheaf_map f h, image_map, image_sheaf v h.1]

theorem val_sup (h : Neutral X) (h' : Neutral X') : val v (X ⊔ X') = val v X ⊔ val v X' := by
  simp [Lin.Sub.sup_eq_map, val_map v _ (Neutral.prod h h')]

theorem val_inf (h : Neutral X) (h' : Neutral X') : val v (X ⊓ X') = val v X ⊓ val v X' := (val_sup_iff v).1 (val_sup v h h')

theorem val_comap (h : Neutral Y) : val v (Y.comap f) = (val v Y).comap f := by
  refine eq_of_le_of_rk_le ((val v).comap_le ..) ?_
  rw [Spec.rk_eq, rk_comap, rk_comap, ← (val v).map_top, ← val_map v f Neutral.top, exc, exc, ← val_sup v (Neutral.map Neutral.top) h]; simp

theorem share_nonneg (F : L.Sheaf ι) (v) : 0 ≤ share F v := sub_nonneg.2 (rk_le_card _)
theorem share_le_card (F : L.Sheaf ι) (v) : share F v ≤ Nat.card ι := by simp [share]
theorem share_anti (h : F ≤ G) (v) : share G v ≤ share F v := sub_le_sub_left (rk_mono ((image v).mono h)) _
@[simp] theorem share_move (g) (F : L.Sheaf ι) : share (move g F) = share F := by ext; simp [share, image_move]
theorem cork_le_share_apply (F : L.Sheaf ι) (v) : sheafCorank F ≤ share F v := sub_le_sub_left (by simpa using rk_mono (image_le_val v F)) _
theorem share_map (h : Bdl X) : share ((sheaf X).map f) v = Nat.card κ - rk ((val v X).map f) := by simp [share, h]

theorem share_sup (h : Bdl X) (h' : Bdl X') : share (sheaf X ⊔ sheaf X') v = Nat.card ι - (rk X + rk X' + dist (val v X) (val v X')) / 2 := by
  simp [share, h, h', dist_eq_two_mul_excess, exc]; ring

theorem lowerSemicontinuous_tail (F : L.Sheaf ι) (a) : LowerSemicontinuous (tail F · a) := by
  intro v t h
  obtain ⟨b, hb, h⟩ := exists_lt_tail (F := F) (v := v) (t := t) (a := max a 0) (by simpa [tail] using h)
  obtain ⟨g, g0, g1, k⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := ENNReal.ofReal a)) (isClosed_Ici (a := .ofReal b))
    (Iic_disjoint_Ici.2 (ENNReal.ofReal_lt_ofReal_iff'.2 (max_lt_iff.1 hb)).not_ge)
  have i (w : L.Place) : Integrable g (law F w) := g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have l : tail F v b ≤ ∫ e, g e ∂law F v := by
    rw [tail, ← integral_indicator_one measurableSet_Ioi]
    exact integral_mono ((integrable_const _).indicator measurableSet_Ioi) (i v)
      (indicator_le' (fun e he => (g1 (mem_Ici.2 he.le)).ge) fun e _ => (k e).1)
  filter_upwards [((continuous_law F g.continuous).tendsto v).eventually_const_lt (h.trans_le l)] with w hw
  refine hw.trans_le ?_
  rw [tail, ← integral_indicator_one measurableSet_Ioi]
  exact integral_mono (i w) ((integrable_const _).indicator measurableSet_Ioi)
    (le_indicator (fun e _ => (k e).2) fun e he => (g0 (mem_Iic.2 (not_lt.1 he))).le)

theorem tail_le_share (F : L.Sheaf ι) (v a) : tail F v a ≤ share F v := by
  have o := ((lowerSemicontinuous_tail F 0).add (continuous_share F).neg.lowerSemicontinuous).isOpen_preimage 0
  have e := o.eq_empty_of_measure_zero (μ := volume) (measure_eq_zero_iff_ae_notMem.2 ((ae_tail_zero F).mono fun v h => by simp [h]))
  exact le_trans (show _ ≤ tail F v 0 from measureReal_mono (Ioi_subset_Ioi (by simp))) (by simpa using eq_empty_iff_forall_notMem.1 e v)

theorem continuous_of_continuous_on_subbundles {u : L.Sub ι → L.Place → ℝ} (l : ∀ X X' v, |u X v - u X' v| ≤ dist X X') (h : ∀ X, Bdl X → Continuous (u X)) (X) :
    Continuous (u X) := continuous_of_uniform_approx_of_continuous fun s hs => by
  obtain ⟨ε, p, k⟩ := Metric.mem_uniformity_dist.1 hs
  obtain ⟨X', b, d⟩ := Degrees.dense.exists_dist_lt X p
  exact ⟨u X', h X' b, fun v => k ((l X X' v).trans_lt d)⟩

@[fun_prop] theorem continuous_rk_val_map (X : L.Sub ι) : Continuous fun v : L.Place => rk ((val v X).map f) :=
  continuous_of_continuous_on_subbundles (u := fun X v => rk ((val v X).map f))
    (fun X X' v => (abs_rk_sub_le ..).trans ((dist_map_le ..).trans ((val v).dist_le ..)))
    (fun X h => ((continuous_const (y := (Nat.card κ : ℝ))).sub (continuous_share ((sheaf X).map f))).congr fun v => by simp [share_map v f h]) X

@[fun_prop] theorem continuous_exc_val_val (X X' : L.Sub ι) : Continuous fun v : L.Place => exc (val v X) (val v X') :=
  ((continuous_rk_val_map (.fst + .snd) (X.prod X')).sub (continuous_const (y := rk X'))).congr fun v => by simp [exc, Lin.Sub.sup_eq_map]

@[fun_prop] theorem continuous_dist_val (X X' : L.Sub ι) : Continuous fun v : L.Place => dist (val v X) (val v X') :=
  (continuous_exc_val_val X X').add (continuous_exc_val_val X' X)

/-- Construction for values used in `Places.tailOf_eq`, `Places.tailOf_le`. -/
def tailOf (X : L.Sub ι) (v : L.Place) (a : ℝ) : ℝ := ⨅ B : {B : L.Sub ι // Bdl B}, tail ((sheaf B.1).map f) v a + exc B.1 X

instance : Nonempty {B : L.Sub ι // Bdl B} := ⟨⟨⊤, Bdl.top⟩⟩

theorem tailOf_le_tail (h : Bdl X') (X v a) : tailOf f X v a ≤ tail ((sheaf X').map f) v a + exc X' X :=
  ciInf_le_of_le ⟨0, forall_mem_range.2 fun _ => add_nonneg (by simp) (by simp)⟩ ⟨X', h⟩ le_rfl

theorem tailOf_eq (h : Bdl X) : tailOf f X = tail ((sheaf X).map f) := by
  ext v a; exact le_antisymm (by simpa using tailOf_le_tail f h X v a) (le_ciInf fun B => tail_map_le f h B.2 v a)

theorem tailOf_le (X X' : L.Sub ι) (v a) : tailOf f X v a ≤ tailOf f X' v a + exc X' X :=
  sub_le_iff_le_add.1 (le_ciInf fun B => by linarith [tailOf_le_tail f B.2 X v a, excess_triangle₄ B.1 X' X])

theorem abs_tailOf_sub_le (X X' : L.Sub ι) (v a) : |tailOf f X v a - tailOf f X' v a| ≤ dist X X' := by
  rw [abs_le, dist_eq_excess_add_excess]; constructor <;> linarith [tailOf_le f X X' v a, tailOf_le f X' X v a, exc_nonneg X X', exc_nonneg X' X]

@[fun_prop] theorem continuous_tailOf (v a) : Continuous fun X : L.Sub ι => tailOf f X v a :=
  (LipschitzWith.mk_one fun X X' => abs_tailOf_sub_le f X X' v a).continuous

omit [Sheaves L] [Places L] in
theorem exists_subbundle_seq_tendsto (X : L.Sub ι) : ∃ B : ℕ → L.Sub ι, (∀ n, Bdl (B n)) ∧ Tendsto B atTop (𝓝 X) :=
  mem_closure_iff_seq_limit.1 (Degrees.dense X)

@[fun_prop] theorem _root_.Measurable.tailOf {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v)
    (ha : Measurable a) : Measurable fun x => tailOf f X (v x) (a x) := by
  obtain ⟨B, b, t⟩ := exists_subbundle_seq_tendsto X
  exact measurable_of_tendsto_metrizable (f := fun n x => Places.tailOf f (B n) (v x) (a x)) (fun n => by simp only [tailOf_eq f (b n)]; fun_prop)
    (tendsto_pi_nhds.2 fun x => ((continuous_tailOf f _ _).tendsto X).comp t)

theorem antitone_tailOf (X : L.Sub ι) (v) : Antitone (tailOf f X v) := fun a b h =>
  Degrees.dense.induction (P := fun X => tailOf f X v b ≤ tailOf f X v a) (fun X b => by rw [tailOf_eq f b]; exact antitone_tail _ v h)
    (isClosed_le (by fun_prop) (by fun_prop)) X

theorem le_tailOf (X : L.Sub ι) (v a) : Nat.card κ - rk (X.map f) ≤ tailOf f X v a :=
  Degrees.dense.induction (P := fun X => Nat.card κ - rk (X.map f) ≤ tailOf f X v a)
    (fun X (b : Bdl X) => by simpa [tailOf_eq f b, sheafCorank, b] using corank_le_tail ((sheaf X).map f) v a) (isClosed_le (by fun_prop) (by fun_prop)) X

theorem tailOf_le_val (X : L.Sub ι) (v a) : tailOf f X v a ≤ Nat.card κ - rk ((val v X).map f) :=
  Degrees.dense.induction (P := fun X => tailOf f X v a ≤ Nat.card κ - rk ((val v X).map f))
    (fun X b => by rw [tailOf_eq f b, ← share_map v f b]; exact tail_le_share ..) (isClosed_le (by fun_prop) (by fun_prop)) X

theorem tailOf_nonneg (X : L.Sub ι) (v a) : 0 ≤ tailOf f X v a := (sub_nonneg.2 (rk_le_card _)).trans (le_tailOf f X v a)
theorem tailOf_le_card (X : L.Sub ι) (v a) : tailOf f X v a ≤ Nat.card κ := (tailOf_le_val f X v a).trans (by simp)

theorem ae_tailOf_zero (X : L.Sub ι) : ∀ᵐ v : L.Place, tailOf f X v 0 = Nat.card κ - rk ((val v X).map f) := by
  obtain ⟨B, b, t⟩ := exists_subbundle_seq_tendsto X
  filter_upwards [ae_all_iff.2 fun n => ae_tail_zero ((sheaf (B n)).map f)] with v h
  exact (isClosed_eq (f := (tailOf f · v 0)) (g := fun X => Nat.card κ - rk ((val v X).map f)) (by fun_prop) (by fun_prop)).mem_of_tendsto t
    (.of_forall fun n => by simp [tailOf_eq f (b n), h, share_map v f (b n)])

theorem continuousWithinAt_tailOf (X : L.Sub ι) (v a) : ContinuousWithinAt (tailOf f X v) (Ici a) a :=
  continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt self_mem_Ici fun s hs => by
    obtain ⟨ε, p, k⟩ := Metric.mem_uniformity_dist.1 hs
    obtain ⟨X', b, d⟩ := Degrees.dense.exists_dist_lt X p
    exact ⟨_, univ_mem, tailOf f X' v, tailOf_eq f b ▸ continuousWithinAt_tail _ v a, fun a _ => k ((abs_tailOf_sub_le f X X' v a).trans_lt d)⟩

omit [Sheaves L] [Places L] in
theorem smul_div_nonneg {t : ℝ} (p : 0 ≤ t) (h : 0 ≤ V) : 0 ≤ t • V := fun i => mul_nonneg p (h i)

theorem lenAt_eq_lenMod (h : 0 ≤ V) (b : Bdl X) : lenAt V f X = lenMod (order V) ((sheaf X).map f) := by
  rw [lenMod_order h, lenAt_eq_len h f b]

theorem abs_lenAt_sub_le (X X' : L.Sub ι) (h : 0 ≤ V) : |lenAt V f X - lenAt V f X'| ≤ ddeg V * dist X X' := by
  have (X X' : L.Sub ι) : lenAt V f X ≤ lenAt V f X' + dist X X' * ddeg V := by
    refine Degrees.dense.induction (fun X (b : Bdl X) => ?_) (isClosed_le (by fun_prop) (by fun_prop)) X
    refine Degrees.dense.induction (fun X' (b' : Bdl X') => ?_) (isClosed_le (by fun_prop) (by fun_prop)) X'
    rw [lenAt_eq_lenMod f h b, lenAt_eq_lenMod f h b', ← integral_order h]
    refine (lenMod_map_sheaf_le (integrable_order V) (.of_forall (order_nonneg V)) f b b').trans ?_
    gcongr; exacts [integral_nonneg (order_nonneg V), excess_le_dist₂ ..]
  rw [abs_le]; constructor <;> linarith [this X X', dist_comm X X' ▸ this X' X]

theorem mul_distAt_eq (h : 0 ≤ V) (b : Bdl X) (b' : Bdl X') :
    ddeg V * distAt V X X' = 2 * lenMod (order V) (sheaf X ⊔ sheaf X') - ddeg V * (rk X + rk X') := by
  rw [mul_distAt _ _ h, lenAt_eq_lenMod _ h (Bdl.prod b b'), sheaf_prod b b', Lin.Sub.sup_eq_map]

theorem integrable_mul_rk {J : L.Place → ℝ} (h : Integrable J) (X : L.Sub ι) : Integrable fun v => J v * rk ((val v X).map f) :=
  h.mul_bdd (c := Nat.card κ) (continuous_rk_val_map f X).aestronglyMeasurable (.of_forall fun v => by simpa [abs_of_nonneg] using rk_le_card _)

theorem continuous_integral_rk {J : L.Place → ℝ} (h : Integrable J) : Continuous fun X : L.Sub ι => ∫ v, J v * rk ((val v X).map f) :=
  continuous_of_dominated (fun X => (integrable_mul_rk f h X).1) (fun X => .of_forall fun v => by
    rw [norm_mul]; gcongr; simpa [abs_of_nonneg] using rk_le_card _) (h.norm.mul_const (Nat.card κ)) (.of_forall fun v => by fun_prop)

theorem integral_rk_le_lenAt (h : 0 ≤ V) (X : L.Sub ι) : ∫ v, order V v * rk ((val v X).map f) ≤ lenAt V f X := by
  refine Degrees.dense.induction (fun X (b : Bdl X) => ?_) (isClosed_le (continuous_integral_rk f (integrable_order V)) (continuous_lenAt f V)) X
  rw [lenAt_eq_lenMod f h b]
  refine integral_mono_ae (integrable_mul_rk f (integrable_order V) X) (integrable_lenTo _ (integrable_order V)) ?_
  filter_upwards [ae_tail_zero ((sheaf X).map f)] with v e
  simpa [e, share_map v f b] using le_lenTo ((sheaf X).map f) v (order_nonneg V v)

theorem tendsto_lenMod_div {J : L.Place → ℝ} (h : Integrable J) (h0 : 0 ≤ᵐ[volume] J) (F : L.Sheaf ι) :
    Tendsto (fun t : ℝ => lenMod (fun v => t * J v) F / t) (𝓝[>] 0) (𝓝 (∫ v, J v * rk (image v F))) := by
  simp only [lenMod, ← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun t => ((integrable_lenTo F (h.const_mul t)).div_const t).1)
    (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => h0.mono fun v (l : 0 ≤ J v) => ?_) (h.const_mul (rk (sat F))) ?_
  · rw [Real.norm_of_nonneg (div_nonneg (by simp) p.le), div_le_iff₀ p]; linarith [lenTo_le_rk F v (mul_nonneg p.le l)]
  filter_upwards [h0, ae_tail_zero F] with v (l : 0 ≤ J v) e
  have d := (hasDerivWithinAt_lenTo F v le_rfl).comp_of_eq 0 (hasDerivAt_mul_const (J v)).hasDerivWithinAt (s := Ioi 0)
    (fun t p => mul_nonneg p.le l) (by simp)
  simpa [slope_fun_def_field, e, share, mul_comm] using (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 d

theorem tendsto_lenAt_div (h : 0 ≤ V) (X : L.Sub ι) :
    Tendsto (fun t : ℝ => lenAt (t • V) f X / t) (𝓝[>] 0) (𝓝 (∫ v, order V v * rk ((val v X).map f))) := by
  obtain ⟨B, b, l⟩ := exists_subbundle_seq_tendsto X
  refine TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto (F := fun n (t : ℝ) => lenAt (t • V) f (B n) / t) ?_ (.of_forall fun n => ?_)
    (((continuous_integral_rk f (integrable_order V)).tendsto X).comp l)
  · refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε p => ?_
    filter_upwards [(((tendsto_iff_dist_tendsto_zero.1 l).const_mul (ddeg V)).eventually_lt_const (by simpa using p)).prod_mk
      self_mem_nhdsWithin] with ⟨n, t⟩ ⟨k, (q : 0 < t)⟩
    refine lt_of_le_of_lt ?_ k
    rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos q, div_le_iff₀' q]
    simpa [mul_assoc] using abs_lenAt_sub_le f (B n) X (smul_div_nonneg q.le h)
  · have := tendsto_lenMod_div (integrable_order V) (.of_forall (order_nonneg V)) ((sheaf (B n)).map f)
    simp only [image_map, image_sheaf _ (b n)] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => ?_)
    simp only [lenAt_eq_lenMod f (smul_div_nonneg p.le h) (b n), lenMod_congr (order_smul h p.le)]

theorem integral_dist_val (h : 0 ≤ V) (X X' : L.Sub ι) : ∫ v, order V v * dist (val v X) (val v X') =
    2 * (∫ v, order V v * rk ((val v (X.prod X')).map (.fst + .snd))) - ddeg V * (rk X + rk X') := by
  rw [← integral_order h, ← integral_const_mul, ← integral_mul_const,
    ← integral_sub ((integrable_mul_rk _ (integrable_order V) _).const_mul _) ((integrable_order V).mul_const _)]
  congr; ext v; simp [dist_eq_two_mul_excess, exc, Lin.Sub.sup_eq_map]; ring

theorem integral_dist_le (h : 0 ≤ V) (X X' : L.Sub ι) : ∫ v, order V v * dist (val v X) (val v X') ≤ ddeg V * distAt V X X' := by
  rw [integral_dist_val h, mul_distAt _ _ h]; gcongr; exact integral_rk_le_lenAt _ h _

theorem tendsto_distAt (h : 0 ≤ V) (X X' : L.Sub ι) :
    Tendsto (fun t : ℝ => ddeg V * distAt (t • V) X X') (𝓝[>] 0) (𝓝 (∫ v, order V v * dist (val v X) (val v X'))) := by
  rw [integral_dist_val h]
  refine (((tendsto_lenAt_div _ h _).const_mul 2).sub_const _).congr' (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => ?_)
  have := mul_distAt X X' (smul_div_nonneg p.le h)
  simp only [map_smul, smul_eq_mul] at this
  field_simp; linarith

end GaussianFoundations.Places
