-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Fibres.Defs
import GaussianModel.Foundations.Curve.PurePlaces
import GaussianModel.Foundations.Places.Basic
import GaussianModel.Foundations.RiemannRoch.Regular
import GaussianModel.Foundations.Graphs.Excess

noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Curve
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z}

theorem exists_ht_tr_le {X : L.Sub ι} (h : c.Expr X) : ∃ C, ∀ z, ht (c.tr z X) ≤ C * Z.exp z := by
  have b {ι : Type} [Finite ι] {X : L.Sub ι} (h : c.Expr X) z := c.isBundle_of_expr (c.expr_tr z h)
  refine Class.adjoin_induction (p := fun X => ∃ C, ∀ z, ht (c.tr z X) ≤ C * Z.exp z) h (fun X h => ⟨0, fun z => ?_⟩) (fun p => ?_)
    (fun X Y h h' ⟨C, l⟩ ⟨C', l'⟩ => ⟨C + C', fun z => ?_⟩) (fun f X h ⟨C, l⟩ => ⟨C, fun z => ?_⟩) fun f X h ⟨C, l⟩ => ⟨C, fun z => ?_⟩
  · rw [c.tr_const h, c.C.ht_eq h, zero_mul]
  · obtain ⟨C, l⟩ := c.ht_le
    exact ⟨C * Z.exp p.2, fun z => by simpa [Invariant.ht_perm, mul_assoc] using l (p.2 * z)⟩
  · rw [PHom.map_inf _ (c.alg_of_expr h) (c.alg_of_expr h')]; linarith [ht_inf_le (b h z) (b h' z), l z, l' z]
  · rw [PHom.map_map _ f (c.alg_of_expr h)]; exact (ht_map_le f (b h z)).trans (l z)
  · rw [PHom.map_comap _ f (c.alg_of_expr h)]; exact (ht_comap_le f (b h z)).trans (l z)

theorem excessAtDepth_perm (g) {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) (v a) : excessAtDepth (perm g X) (perm g Y) v a = excessAtDepth X Y v a := by
  rw [excAt_eq h h', excAt_eq (Invariant.bdl_perm g h) (Invariant.bdl_perm g h'), ← move_sheaf, ← move_sheaf, ← Hom.map_sup, tail_move, Emb.rk_eq]

section
variable {S : Set Site} {X Y X' Y' : L.Sub Unit}

theorem excessAtDepth_inf_le (o : On S X) (p : On S Y) (o' : On Sᶜ X') (p' : On Sᶜ Y') (b : Bdl X) (d : Bdl Y) (b' : Bdl X') (d' : Bdl Y') (v a) :
    excessAtDepth (X ⊓ X') (Y ⊓ Y') v a ≤ excessAtDepth X Y v a + excessAtDepth X' Y' v a := by
  have h := tail_anti (show sheaf X ⊓ sheaf X' ⊔ sheaf Y ⊓ sheaf Y' ≤ (sheaf X ⊔ sheaf Y) ⊓ (sheaf X' ⊔ sheaf Y') by order) v a
  rw [tail_inf ⟨S, (Lies _).sup (lies_sheaf o) (lies_sheaf p), (Lies _).sup (lies_sheaf o') (lies_sheaf p')⟩] at h
  have e := mul_nonneg (excAt_nonneg X Y v a) (tail_nonneg (sheaf X' ⊔ sheaf Y') v a)
  have e' := mul_nonneg (excAt_nonneg X' Y' v a) (sub_nonneg.2 (rk_le_one Y))
  simp only [excAt_eq b d, excAt_eq b' d', excAt_eq (Bdl.inf b b') (Bdl.inf d d'), sheaf_inf b b', sheaf_inf d d',
    Indep.rk_inf ⟨S, p, p'⟩, Nat.card_unique, Nat.cast_one] at e e' ⊢
  linarith

theorem excess_mul_rk_le_excess_inf {L : Lin} [Tensor L] {X Y X' Y' : L.Sub Unit} (o : On S X) (p : On S Y) (o' : On Sᶜ X') :
    exc X Y * rk X' ≤ exc (X ⊓ X') (Y ⊓ Y') := by
  refine le_trans ?_ (excess_mono₃ le_rfl inf_le_left)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, Indep.rk_inf ⟨S, o, o'⟩, Indep.rk_inf ⟨S, (On _).inf o p, o'⟩, sub_mul]

end

variable (c) in
theorem exists_product (U : Finset Z) : ∃ B : L.Sub Unit, c.Expr B ∧ On c.σ.sitesᶜ B ∧ 0 < rk B ∧ ∃ k > 0, ∀ᶠ y : c.Point in c.generic,
    (∀ v z z', ∀ u ∈ U, k * exc (val v (c.A (u * z))) (val v (y (c.A (u * z')))) ≤ exc (val v (c.tr z B)) (val v (y (c.tr z' B)))) ∧
    ∀ v z a, excessAtDepth B (y (c.tr z B)) v a ≤ ∑ u ∈ U, excessAtDepth (c.A u) (y (c.A (u * z))) v a := by
  induction U using Finset.cons_induction with
  | empty => exact ⟨⊤, by simp, by simp, by simp, 1, one_pos, .of_forall fun y => ⟨by simp, fun _ _ _ => (excessAt_le_excess ..).trans (by simp)⟩⟩
  | cons u U _ ih =>
    obtain ⟨B, e, o, r, k, k0, h⟩ := ih
    obtain ⟨S, n, s⟩ := exists_on B
    obtain ⟨g, s'⟩ := exists_on_compl (n.union c.σ.countable) (c.A u)
    have r0 : 0 < rk (c.A u) := c.gap_pos.trans_le (c.gap_le_rk u)
    have e' := c.expr_copy g u
    have o' : On Sᶜ (perm g (c.A u)) := On.mono s' (by simp)
    have a := c.alg_of_expr e
    have a' := c.alg_of_expr e'
    refine ⟨B ⊓ perm g (c.A u), c.Expr.inf e e', (On _).inf o (On.mono s' (by simp)), by rw [Indep.rk_inf ⟨S, s, o'⟩, Emb.rk_eq]; positivity,
      min (rk B) (k * rk (c.A u)), by positivity, ?_⟩
    filter_upwards [h, c.eventually_dom a, c.eventually_dom a'] with y h d d'
    simp only [(c.tr _).map_inf a a', y.emb.map_inf (y.dom_tr _ d) (y.dom_tr _ d'), Finset.forall_mem_cons, Finset.sum_cons]
    refine ⟨fun v z z' => ⟨?_, fun w m => ?_⟩, fun v z x => ?_⟩
    rotate_left 2
    · refine (excessAtDepth_inf_le s (y.on (c.on_tr z s)) o' (y.on (c.on_tr z o')) (c.isBundle_of_expr e) (y.isBundle_point_apply _) (c.isBundle_of_expr e') (y.isBundle_point_apply _) v x).trans ?_
      rw [tr_perm, y.map_perm, excessAtDepth_perm _ (c.bdl u) (y.isBundle_point_apply _), tr_code]; linarith [h.2 v z x]
    all_goals
      have i {X Y : L.Sub Unit} (h : On S X) (h' : On Sᶜ Y) : val v (X ⊓ Y) = val v X ⊓ val v Y := by simpa using val_inf_pow v ⟨S, h, h'⟩
      rw [i (c.on_tr z s) (c.on_tr z o'), i (y.on (c.on_tr z' s)) (y.on (c.on_tr z' o'))]
    · rw [inf_comm (val v _), inf_comm (val v (y _))]
      refine le_trans ?_ (excess_mul_rk_le_excess_inf (on_val v (c.on_tr z o')) (on_val v (y.on (c.on_tr z' o'))) (by rw [compl_compl]; exact on_val v (c.on_tr z s)))
      simp only [tr_perm, y.map_perm, val_perm, Emb.excess_hom_eq, tr_code, Spec.rk_eq, rk_tr]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_left ..) (by simp)
    · refine le_trans ?_ (excess_mul_rk_le_excess_inf (on_val v (c.on_tr z s)) (on_val v (y.on (c.on_tr z' s))) (on_val v (c.on_tr z o')))
      refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by simp)).trans ?_
      rw [mul_right_comm, Spec.rk_eq, rk_tr, Emb.rk_eq]; exact mul_le_mul_of_nonneg_right (h.1 v z z' w m) r0.le

/-- Structure for isolated code with fields including `B`, `t₁`, `C₀`, `expr`. See `Graphs.Isolated.alg`. -/
structure Isolated (c : Curve L Z) where
  /-- Field of `Isolated` used by `Graphs.Isolated.isBundle_translate`, `Graphs.Isolated.alg`. -/
  B : L.Sub Unit
  /-- Field of `Isolated` used by `Graphs.Isolated.lt_level`, `Graphs.Isolated.exists_sound`. -/
  t₁ : ℝ
  /-- Field of `Isolated` used by `Graphs.Isolated.height_meet`, `Graphs.Isolated.agreement`. -/
  C₀ : ℝ
  expr : c.Expr B
  off : On c.σ.sitesᶜ B
  t₁_pos : 0 < t₁
  t₁_lt : t₁ < 1 - rk B
  C₀_pos : 0 < C₀
  ht_le (z) : ht (c.tr z B) ≤ C₀ * Z.exp z
  faithful {σ} : c.tr σ B = B → σ = 1
  cork_le (z) {Q} : c.C Q → rk Q = rk B → sheafCorank (sheaf (c.tr z B) ⊔ sheaf Q) ≤ t₁
  pure : ∀ᶠ y : c.Point in c.generic, ∀ v z z', t₁ < share (sheaf (c.tr z B) ⊔ sheaf (y (c.tr z' B))) v → ∃ s, y.Pure v s ∧ dist s (z⁻¹ * z') < 1
  excAt_le : ∃ U : Finset Z, ∀ᶠ y : c.Point in c.generic, ∀ v z a, excessAtDepth B (y (c.tr z B)) v a ≤ ∑ u ∈ U, excessAtDepth (c.A u) (y (c.A (u * z))) v a

instance [MovingDivisors c] [Fibres c] : Nonempty (Isolated c) := by
  obtain ⟨U, δ, one, hδ, iso⟩ := c.isolation one_pos
  obtain ⟨B, e, o, -, k, k0, h⟩ := exists_product c U
  have a := c.alg_of_expr e
  have b z := c.isBundle_of_expr (c.expr_tr z e)
  have key : ∀ᶠ y : c.Point in c.generic, ∀ v z z', ∀ u ∈ U,
      k * dist (val v (c.A (u * z))) (val v (y (c.A (u * z')))) ≤ dist (val v (c.tr z B)) (val v (y (c.tr z' B))) := by
    filter_upwards [h, c.eventually_dom a] with y h d v z z' u m
    simp only [dist_eq_two_mul_excess, Spec.rk_eq, y.emb.rk_eq (y.dom_code _), y.emb.rk_eq (y.dom_tr _ d), rk_tr, c.rk_code (u * _)]
    linarith [h.1 v z z' u m]
  have faithful {σ} (f : c.tr σ B = B) : σ = 1 := by
    obtain ⟨y, n, key, d⟩ := (c.frequently_pure.and_eventually (key.and (c.eventually_dom a))).exists
    obtain ⟨v, s, -, p⟩ := nonempty_of_measure_ne_zero n
    have := key v s⁻¹ σ 1 one
    rw [p.dist_code, p.val_tr _ d, f] at this
    exact (c.injective (by simpa using nonpos_of_mul_nonpos_right (this.trans (by simp)) k0)).symm
  have gap : 0 < dist (c.tr (Z.real 1) B) B := dist_pos.2 fun f => by simpa using congrArg Z.pos (faithful f)
  have γ0 : 0 < 1 - rk B := by
    simp only [dist_eq_two_mul_excess, rk_tr, exc] at gap; linarith [rk_le_one (c.tr (Z.real 1) B ⊔ B)]
  obtain ⟨t, l, t0, t1, t2⟩ := ((lt_mem_nhds γ0).and ((lt_mem_nhds (sub_lt_self (1 - rk B) (half_pos (half_pos gap)))).and
    (lt_mem_nhds (sub_lt_self (1 - rk B) (half_pos (mul_pos k0 hδ)))))).exists_lt
  obtain ⟨C, hC⟩ := exists_ht_tr_le e
  refine ⟨B, t, max C 1, e, o, t0, l, by simp, fun z => (hC z).trans (by have := Z.exp_pos z; gcongr; simp), faithful, fun z Q q r => ?_, ?_,
    U, h.mono fun _ h => h.2⟩
  · have := dist_triangle_right (c.tr (Z.real 1) B) B Q
    rw [c.dist_tr_const _ _ q, ← c.dist_tr_const z _ q, dist_eq_two_mul_excess _ Q, exc, rk_tr] at this
    rw [sheafCorank_unit, Hom.map_sup, sat_sheaf (b z), sat_sheaf (c.finiteHeight_of_const q)]; linarith
  · filter_upwards [iso, key, c.eventually_dom a] with y iso key d v z z' s
    rw [share_sup v (b z) (y.isBundle_point_apply _), y.emb.rk_eq (y.dom_tr _ d), rk_tr, rk_tr, Nat.card_unique, Nat.cast_one] at s
    exact iso v z z' fun u m => le_of_mul_le_mul_left (by linarith [key v z z' u m]) k0

end GaussianFoundations.Graphs
