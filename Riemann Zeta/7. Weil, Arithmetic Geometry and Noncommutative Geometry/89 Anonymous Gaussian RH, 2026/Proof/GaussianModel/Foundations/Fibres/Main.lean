-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Fibres.BoundedWidth
import GaussianModel.Foundations.Fibres.Overlap

noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ε r : ℝ} {ι : Type} [Finite ι]

theorem dist_offset {s s' : Z} (z z' : Z) (h : s ∈ Metric.ball 1 (r / 2)) (h' : s' ∈ Metric.ball 1 (r / 2)) :
    dist ((s * z)⁻¹ * (s' * z')) (z⁻¹ * z') < r := by
  rw [show z⁻¹ * z' = (s * z)⁻¹ * (s * z') by group, dist_mul_left, dist_mul_right]
  linarith [dist_triangle_right s' s 1, Metric.mem_ball.1 h, Metric.mem_ball.1 h']

variable (c) in
/-- Predicate for fibres used in `Fibres.separates_K`, `Fibres.Separates.mono`. -/
def Separates (K : L.Sub ι) (δ r : ℝ) : Prop :=
  (∀ (v : L.Place) (z z'), dist (val v (c.tr z K)) (val v (c.tr z' K)) ≤ δ → ∃ u ∈ c.stab v, dist u (z⁻¹ * z') < r) ∧
    ∀ᶠ y : c.Point in c.generic, ∀ v z z', dist (val v (c.tr z K)) (val v (y (c.tr z' K))) ≤ δ → ∃ s, y.Pure v s ∧ dist s (z⁻¹ * z') < r

theorem Separates.mono {κ : Type} [Finite κ] {K : L.Sub ι} {K' : L.Sub κ} {δ δ'} (h : Separates c K δ r)
    (H : ∀ᶠ y in c.generic, ∀ (v : L.Place) (x : c.Valued (Fib v)) (x' : PPoint (y.Dom ⊓ c.C.toClass) y.Dom (Fib v)), Agree x x' →
      dist (x K') (x' K') ≤ δ' → dist (x K) (x' K) ≤ δ) : Separates c K' δ' r := by
  obtain ⟨y, e⟩ := H.exists
  refine ⟨fun v z z' l => h.1 v z z' (e v (shift z (c.place v)) ((shift z' (c.place v)).restrict inf_le_left inf_le_right fun _ _ _ => y.alg)
    (fun _ _ _ h => by simp [h]) l), ?_⟩
  filter_upwards [h.2, H] with y h e v z z' l
  exact h v z z' (e v (shift z (c.place v)) (genericAt (z' • y) v) (fun _ _ X h => show _ = val v (y (c.tr z' X)) by simp [h]) l)

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c]

theorem remainders {β : Type} [Fintype β] {D : β → c.Div} {S : β → Set Z} (k : ∀ i, IsCompact (S i)) (p : ∀ i, (D i).PureOn (S i)) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (v : L.Place) (z : β → Z), (Pairwise fun i j => ∀ s ∈ S i, ∀ s' ∈ S j, (s * z i)⁻¹ * (s' * z j) ∉ c.stab v) →
      corank (inter fun i => val v (c.tr (z i) ((D i).K k))) ∈ Set.Icc (∑ i, (D i).mass - ε) (∑ i, (D i).mass) := by
  obtain ⟨k₀, e⟩ := width (D := univ.sup D) β Empty (isCompact_iUnion k) (sup_induction (p := (Curve.Div.PureOn · _)) .rfl
    (fun _ h _ h' => by simpa using h.sup h') fun i _ => (p i).mono (Set.subset_iUnion S i)) hε
  obtain ⟨y, e⟩ := e.exists
  filter_upwards [eventually_ge_atTop k₀] with w big v z h
  have t := corank_points (x := fun i => shift (z i) (c.place v)) (fun _ _ _ _ _ h => by simp [h]) k p
    (fun i j n s m s' m' e => h n s m s' m' (c.meet_self.1 fun _ _ B a => by simpa using e B a)) univ
  rw [inter_eq_inf]
  refine ⟨sub_le_iff_le_add'.2 (le_of_tendsto t ((eventually_ge_atTop w).mono fun k l => ?_)), (corank_finsetInf_le ..).trans <|
    sum_le_sum fun i _ => (corank_K (shift (z i) (c.place v)) ((D i).alg_K w)).trans_le (min_le_left ..)⟩
  refine (corank_widen c l ?_).trans (add_le_add (le_trans (corank_anti (sup_le_sup ?_ ?_)) (e z nofun v k)) le_rfl)
  · rw [comap_finsetInf]
    exact inf_mono_fun fun i _ => (shift (z i) (c.place v)).le_comap (by simp) (by simp) ((D i).comap_widen l).ge
  · exact (val v).mono (c.σ.T_mono k (mod_cast big))
  · exact Finset.le_inf fun i m => (val v).mono <| inf_le_of_left_le <| (inter_le _ i).trans <|
      (c.tr (z i)).mono (by simp) (by simp) (Curve.Div.K_anti (le_sup m) k)

theorem separates_K {D : c.Div} {S : Set Z} (m : 0 < D.mass) (k : IsCompact S) (near : S ⊆ Metric.ball 1 (r / 2)) (p : D.PureOn S) :
    ∀ᶠ w in atTop, Separates c (D.K w) (D.mass / 2) r := by
  have key {v} {C P C' P'} (x : PPoint C P (Fib v)) (x' : PPoint C' P' (Fib v)) (d : ∀ k, P (D.K k)) (d' : ∀ k, P' (D.K k)) {w k₀ : ℕ} (l : k₀ ≤ w)
      (h : dist (x (D.K w)) (x' (D.K w)) ≤ D.mass / 2) (e : ∀ k, corank (val v (c.σ.T k k₀) ⊔ x (D.K k) ⊓ x' (D.K k)) ≤ D.mass / 4) :
      ¬Tendsto (fun k => overlap ⊤ (x (D.K k)) ⊤ (x' (D.K k))) atTop (𝓝 0) := fun t => by
    obtain ⟨k, small, lk, big⟩ := ((t.eventually_lt_const (half_pos m)).and <|
      (eventually_ge_atTop w).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop D.mass)).exists
    have a := corank_widen c lk (N' := x (D.K k) ⊓ x' (D.K k))
      (inf_le_inf (x.le_comap (d w) (d k) (D.comap_widen lk).ge) (x'.le_comap (d' w) (d' k) (D.comap_widen lk).ge))
    grw [← c.σ.T_mono k (Nat.cast_le.2 l), e k] at a
    have b := corank_sup_add_inf (x (D.K k)) (x' (D.K k))
    rw [corank_K x (d k), corank_K x' (d' k), min_eq_left big] at b
    have u := (corank_K x (d w)).trans_le (min_le_left ..)
    have u' := (corank_K x' (d' w)).trans_le (min_le_left ..)
    rw [overlap_top, rk_top] at small
    unfold corank at a b u u'
    linarith [rk_inf_eq_dist (x (D.K w)) (x' (D.K w))]
  obtain ⟨k₁, e₁⟩ := width Bool Empty k p (ε := D.mass / 4) (by positivity)
  obtain ⟨k₂, e₂⟩ := width Unit Unit k p (ε := D.mass / 4) (by positivity)
  obtain ⟨_, e₁⟩ := e₁.exists
  filter_upwards [eventually_ge_atTop k₁, eventually_ge_atTop k₂] with w l₁ l₂
  refine ⟨fun v z z' h => by_contra fun n => key (shift z (c.place v)) (shift z' (c.place v)) D.alg_K D.alg_K l₁ h (fun k => ?_) ?_, ?_⟩
  · refine le_trans (corank_anti (sup_le_sup_left (le_trans ((val v).mono ?_) ((val v).inf_le ..)) _)) (e₁ (cond · z z') nofun v k)
    exact inf_le_of_left_le (le_inf (inter_le _ true) (inter_le _ false))
  · refine (overlap_points (x := shift z (c.place v)) (x' := shift z' (c.place v)) (fun _ _ _ h => by simp [h]) D.zero_le D.zero_le k k p p
      (fun s m s' m' e => n ⟨_, c.meet_self.1 fun _ _ B a => ?_, dist_offset z z' (near m) (near m')⟩) (isFlat_top _)).congr (by simp)
    simpa using e B a
  filter_upwards [e₂, overlap_generic D.zero_le D.zero_le k k p p, eventually_countable_forall.2 fun k => c.eventually_dom (D.alg_K k)]
    with y e t d v z z' h
  refine by_contra fun n => key (shift z (c.place v)) (genericAt (z' • y) v) D.alg_K d l₂ h (fun k => ?_)
    ((t v z z' fun s m s' m' e => n ⟨_, e, dist_offset z z' (near m) (near m')⟩).congr (by simp))
  refine le_trans (corank_anti (sup_le_sup_left (le_trans ((val v).mono ?_) ((val v).inf_le ..)) _)) (e (fun _ => z) (fun _ => z') v k)
  exact inf_le_inf (inter_le _ ()) (inter_le _ ())

variable (c)

theorem exists_separates (r0 : 0 < r) : ∃ (K : L.Sub Unit) (δ : ℝ), c.Expr K ∧ On c.σ.sitesᶜ K ∧ 0 < δ ∧ Separates c K δ r := by
  obtain ⟨D, S, m, k, near, p⟩ := c.exists_pure (Metric.ball_mem_nhds 1 (half_pos r0))
  obtain ⟨w, s, w0⟩ := ((separates_K m k near p).and (eventually_gt_atTop 0)).exists
  obtain ⟨K, e, close⟩ := Class.closure_iff.1 (D.alg_K w) (D.mass / 8) (by positivity)
  obtain ⟨T, cT, o⟩ := exists_on K
  have := Fin.pos_iff_nonempty.1 w0
  obtain ⟨Φ, pk, cΦ, oΦ⟩ := c.C.ample.exists_packing (Fin w) cT
  obtain ⟨g, off⟩ := exists_on_compl c.σ.countable (pack Φ K)
  have a := c.alg_of_expr e
  have i := On.indep_compl o oΦ
  have e' := c.Expr.pack (c.C.expr_const cΦ) e
  refine ⟨_, D.mass / 4 / w, c.C.expr_perm g e', off, by positivity, s.mono ?_⟩
  filter_upwards [c.eventually_dom (D.alg_K w), c.eventually_dom a, c.eventually_dom (c.alg_of_const cΦ)] with y d dK dΦ v x x' ag h
  rw [x.map_perm g (c.alg_of_expr e'), x'.map_perm g (y.Dom.pack dΦ dK), Emb.dist_eq, x.map_pack cΦ pk a i, x'.map_pack ⟨dΦ, cΦ⟩ pk dK i,
    ← ag _ cΦ, (x.isPacking cΦ pk).dist_pack (x.indep a (x.le cΦ) i) (ag _ cΦ ▸ x'.indep dK dΦ i), Nat.card_fin,
    div_le_div_iff_of_pos_right (by positivity)] at h
  linarith [dist_triangle4_right (x (D.K w)) (x' (D.K w)) (x K) (x' K), x.dist_le (D.alg_K w) a, x'.dist_le d dK]

instance inst : Fibres c where
  enough_sections r b o hε := (enough (σ := c.σ) ⟨r, b, o⟩ hε).mono fun _ h v => h (c.place v)
  tendsto_overlap a l l' k k' e e' h := by simpa using overlap_points a l l' k k' e e' h (isFlat_top _)
  tendsto_corank a k p h := by simpa only [inter_eq_inf] using corank_points a k p h univ
  bounded_width := width
  chinese_remainders := remainders
  exists_near_recurrence := exists_separates c
  isolation r0 := by
    classical
    obtain ⟨K, δ, e, -, δ0, -, h⟩ := exists_separates c r0
    obtain ⟨U, η, η0, H⟩ := c.close_near (c.alg_of_expr e) δ0
    refine ⟨insert 1 U, η, by simp, η0, ?_⟩
    filter_upwards [h, H] with y h H v z z' l using h v z z' (H v z z' fun u m => l u (by simp [m]))

end GaussianFoundations.Fibres
