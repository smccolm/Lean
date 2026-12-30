-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.MovingDivisors.Basic
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Convergence

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {F : L.Sheaf ι} {X Y : L.Sub ι} {P : Class L}

theorem Places.tail_zero_le {v : L.Place} {a} (p : 0 < a) (h : rk (sat F) * a ≤ lenTo F v a) : tail F v 0 ≤ sheafCorank F := by
  by_contra! l
  obtain ⟨b, q, l⟩ := exists_lt_tail l
  have m := lt_min p q
  replace l := l.trans_le (antitone_tail F v (min_le_right a b))
  unfold sheafCorank at l; nlinarith [lenTo_le F v m.le, lenTo_sub_le_rk F v (min_le_left a b)]

theorem Places.exists_pEmb (v : L.Place) (h : ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, P X → P Y → dist (val v X) (val v Y) = dist X Y) :
    ∃ φ : PartialRankEmbedding P (Fib v), ∀ {ι : Type} [Finite ι] (X : L.Sub ι), φ X = val v X := by
  have inf {ι : Type} [Finite ι] {X Y : L.Sub ι} (x : P X) (y : P Y) : rk (val v X ⊓ val v Y) = rk (X ⊓ Y) := by
    simp [rk_inf_eq_dist, h x y]
  refine ⟨⟨⟨fun X => val v X, fun x y => eq_of_le_of_rk_le (Lax.inf_le _ _ _) (by simp [inf x y]), fun f X x => ?_, fun f X x => ?_⟩,
    fun _ => Spec.rk_eq _ _⟩, fun _ => rfl⟩
  · have := inf x (P.comap (f := f) P.bot)
    rw [val_comap v f Neutral.bot, Lax.map_bot] at this
    refine (eq_of_le_of_rk_le (Lax.map_le _ _ _) ?_).symm
    linarith [rk_exact f X, rk_exact f (val v X), (val v).rk_eq X, (val v).rk_eq (X.map f)]
  · have := inf (P.map (f := f) P.top) x
    have e : map f ⊤ = val v (map f ⊤) := by rw [val_map v f Neutral.top, Lax.map_top]
    exact eq_of_le_of_rk_le (Lax.comap_le _ _ _) (by simp [rk_comap, excess_eq_rank_sub_rank_inf₂, e, this])

namespace Curve
variable (c : Curve L Z)

theorem eventually_close {ε} (h : c.Alg X) (p : 0 < ε) : ∃ (s : Finset Z) (δ : ℝ), 0 < δ ∧ ∀ᶠ y : c.Point in c.generic, ∀ v z z',
    (∀ u ∈ s, dist (val v (c.A (u * z))) (val v (y (c.A (u * z')))) ≤ δ) → dist (val v (c.tr z X)) (val v (y (c.tr z' X))) ≤ ε := by
  classical
  let d {ι : Type} [Finite ι] (X : L.Sub ι) (y : c.Point) (v : L.Place) z := dist (val v (c.tr z X)) (val v (y X))
  have two {ι : Type} [Finite ι] {X : L.Sub ι} {y : c.Point} (h : y.Dom X) v z :
      d X y v z = 2 * exc (val v (c.tr z X)) (val v (y X)) ∧ d X y v z = 2 * exc (val v (y X)) (val v (c.tr z X)) :=
    ⟨by simp [d, dist_eq_two_mul_excess, h], (dist_comm _ _).trans (by simp [dist_eq_two_mul_excess, h])⟩
  obtain ⟨Y, e, near⟩ := Class.closure_iff.1 h (ε / 3) (by positivity)
  obtain ⟨l, bound⟩ : ∃ l : List Z, ∀ᶠ y in c.generic, y.Dom Y ∧ ∀ v z, d Y y v z ≤ (l.map fun u => d (c.A u) y v z).sum := by
    refine Class.adjoin_induction e
      (p := fun Y => ∃ l : List Z, ∀ᶠ y in c.generic, y.Dom Y ∧ ∀ v z, d Y y v z ≤ (l.map fun u => d (c.A u) y v z).sum)
      (fun X k => ⟨[], (c.eventually_dom (c.alg_of_const k)).mono fun y m => by simp [d, k, m]⟩)
      (fun g => ⟨[g.2], (c.eventually_dom (c.alg_of_expr (c.expr_copy g.1 g.2))).mono fun y m => by simp [d, m, dist_val_perm]⟩)
      (fun X Y x y ⟨l, h⟩ ⟨l', h'⟩ => ⟨l ++ l', (h.and h').mono fun p ⟨⟨m, h⟩, m', h'⟩ => ⟨p.Dom.inf m m', fun v z => ?_⟩⟩)
      (fun f X x ⟨l, h⟩ => ⟨l, h.mono fun p ⟨m, h⟩ => ⟨p.Dom.map m, fun v z => le_trans ?_ (h v z)⟩⟩)
      fun f X x ⟨l, h⟩ => ⟨l, h.mono fun p ⟨m, h⟩ => ⟨p.Dom.comap m, fun v z => le_trans ?_ (h v z)⟩⟩
    · rw [List.map_append, List.sum_append]; refine le_trans ?_ (add_le_add (h v z) (h' v z))
      rw [(two m v z).1, (two m' v z).1, (two (p.Dom.inf m m') v z).1, p.emb.map_inf m m', val_inf v (p.neutral _) (p.neutral _),
        (c.tr z).map_inf (c.alg_of_expr x) (c.alg_of_expr y), ← mul_add]
      grw [Lax.inf_le, excess_inf_inf]
    · rw [(two m v z).2, (two (p.Dom.map m) v z).2, p.emb.map_map f m, val_map v f (p.neutral _), (c.tr z).map_map f (c.alg_of_expr x)]
      grw [← Lax.map_le, excess_map_le₃]
    · rw [(two m v z).1, (two (p.Dom.comap m) v z).1, p.emb.map_comap f m, val_comap v f (p.neutral _), (c.tr z).map_comap f (c.alg_of_expr x)]
      grw [Lax.comap_le, excess_comap_le₄]
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (by positivity : 0 < ε / 3) l.length
  refine ⟨l.toFinset, δ, q, (c.eventually_smul (bound.and (c.eventually_dom h))).mono fun y g v z z' hyp => ?_⟩
  obtain ⟨⟨m, b⟩, m'⟩ := g z'
  replace b := (b v z).trans (List.sum_le_length_nsmul _ δ (by simpa [d] using hyp))
  rw [List.length_map, nsmul_eq_mul] at b
  have a := ((val v).dist_le _ _).trans ((c.tr z).dist_eq h (c.alg_of_expr e)).le
  have a' := (Point.dist_val v m m').trans (dist_comm _ _)
  refine (dist_triangle4 _ (val v (c.tr z Y)) (val v ((z' • y) Y)) (val v ((z' • y) X))).trans (by linarith)

variable [RegularDivisors L] [MovingDivisors c]

omit [RegularDivisors L] in
theorem eventually_ae_share (h : c.CurveSheaves F) (z z') : ∀ᶠ y : c.Point in c.generic, ∀ᵐ v,
    dist (val v (c.A z)) (val v (y (c.A z'))) < c.gap / 2 → share F v = sheafCorank F := by
  have pos := c.N_pos (half_lt_self c.gap_pos) z z'
  generalize c.N (c.gap / 2) z z' = D at pos
  let U (y : c.Point) := {v : L.Place | dist (val v (c.A z)) (val v (y (c.A z'))) < c.gap / 2}
  have mU y : MeasurableSet (U y) := (isOpen_lt (continuous_dist_val _ _) continuous_const).measurableSet
  let f y v := rk (sat F) * D y v - lenTo F v (D y v)
  have i y : Integrable (f y) := ((D.integrable y).const_mul _).sub (integrable_lenTo F (D.integrable y))
  obtain ⟨m, e⟩ : ∃ m, ∀ᶠ y in c.generic, ∫ v, f y v = m := by
    obtain ⟨r, e⟩ := (MovingIn.const h).exists_lenMod D
    exact ⟨rk (sat F) * D.mass - r, (e.and D.mass_eq).mono fun y h => by
      rw [integral_sub ((D.integrable y).const_mul _) (integrable_lenTo F (D.integrable y)), integral_const_mul, h.2, ← h.1]; rfl⟩
  have le : ∀ᶠ y in c.generic, m ≤ ∫ v in U y, locLen F v := by
    filter_upwards [e, pos] with y e pos
    rw [← e, ← integral_indicator (mU y)]
    refine integral_mono_ae (i y) ((integrable_locLen F).indicator (mU y)) ?_
    filter_upwards [pos, ae_rk_mul_le F] with v pos l
    by_cases u : v ∈ U y
    · simpa [u, f, add_comm] using l (D y v)
    · simp [u, f, (not_lt.1 (mt pos.1 u)).antisymm (D.nonneg y v)]
  have apart x : ∀ᶠ y in c.generic, Disjoint (U x) (U y) := (c.eventually_dom (c.alg_of_const (x.const (c.A z')))).mono fun y d =>
    Set.disjoint_left.2 fun v a b => by
      simp only [U, Set.mem_ofPred] at a b
      have := Point.dist_val v (y.dom_code z') d
      rw [y.map_const (x.const _)] at this
      linarith [c.gap_le z' (x.const (c.A z')), dist_triangle_left (val v (y (c.A z'))) (val v (x (c.A z'))) (val v (c.A z))]
  have many (n : ℕ) : ∃ E, n * m ≤ ∫ v in E, locLen F v ∧ ∀ᶠ y in c.generic, Disjoint E (U y) := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨E, l, d⟩ := ih
      obtain ⟨y, d', l'⟩ := (d.and le).exists
      refine ⟨E ∪ U y, ?_, by simpa only [Set.disjoint_union_left] using d.and (apart y)⟩
      rw [setIntegral_union d' (mU y) (integrable_locLen F).integrableOn (integrable_locLen F).integrableOn]; push_cast; linarith
  have zero : m ≤ 0 := le_of_not_gt fun p => by
    obtain ⟨n, l⟩ := exists_lt_nsmul p (∫ v, locLen F v)
    obtain ⟨E, l', -⟩ := many n
    exact l.not_ge (by simpa using l'.trans (setIntegral_le_integral (integrable_locLen F) (.of_forall (locLen_nonneg F))))
  filter_upwards [e, pos] with y e pos
  have p : 0 ≤ f y := fun v => sub_nonneg.2 (lenTo_le_rk F v (D.nonneg y v))
  filter_upwards [(integral_eq_zero_iff_of_nonneg p (i y)).1 ((e ▸ zero).antisymm (integral_nonneg p)), pos, ae_tail_zero F] with v e pos t u
  exact t ▸ (tail_zero_le (pos.2 u) (sub_eq_zero.1 e).le).antisymm (corank_le_tail F v 0)

omit [RegularDivisors L] in
theorem eventually_share (h : c.CurveSheaves F) : ∀ᶠ y in c.generic, ∀ v, y.Near v → share F v = sheafCorank F := by
  refine (eventually_closed (p := fun (y : c.Point) (z : Z × Z) => ∀ v, dist (val v (c.A z.1)) (val v (y (c.A z.2))) < c.gap / 2 → share F v = sheafCorank F)
    (.of_forall fun y => ?_) fun z => (c.eventually_ae_share h z.1 z.2).mono fun y h => ?_).mono fun y h v ⟨z, z', l⟩ => h (z, z') v l
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_imp
      (isOpen_lt (continuous_dist_val₂ continuous_const c.continuous.fst' y.continuous_code.snd') continuous_const) isClosed_const
  · have o := isOpen_lt (continuous_dist_val (c.A z.1) (y (c.A z.2))) (continuous_const (y := c.gap / 2))
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' o.measurableSet).2 h) o (continuous_share F).continuousOn continuousOn_const

omit [RegularDivisors L] in
theorem eventually_regular {J} (h : c.Regular J) : ∀ᶠ y in c.generic, ∀ᵐ v, y.Near v → J v = 0 := by
  obtain ⟨I, s, t⟩ := h
  filter_upwards [eventually_countable_forall.2 fun n => c.eventually_share (s n)] with y h
  have m := y.isOpen_near.measurableSet
  have l n : rk (sat (I n)) * ∫ v in {v | y.Near v}, J v ≤ lenMod J (I n) := by
    have i := integrable_lenTo (I n) t.integrable
    rw [← integral_const_mul]
    refine (setIntegral_mono_on_ae (t.integrable.const_mul _).integrableOn i.integrableOn m (t.nonneg.mono fun v (p : 0 ≤ J v) u => ?_)).trans
      (setIntegral_le_integral i (.of_forall fun _ => lenTo_nonneg _ _ _))
    have := (tail_le_share (I n) v 0).trans (h n v u).le
    unfold sheafCorank at this; nlinarith [le_lenTo (I n) v p]
  exact (ae_restrict_iff' m).1 ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae t.nonneg) t.integrable.integrableOn).1
    (le_antisymm (by simpa using le_of_tendsto_of_tendsto' (t.rk.mul_const _) t.lenMod l) (setIntegral_nonneg_of_ae t.nonneg)))

omit [RegularDivisors L] in
theorem eventually_dist_val (h : c.Reg X) (h' : c.Reg Y) : ∀ᶠ y in c.generic, ∀ v, y.Near v → dist (val v X) (val v Y) = dist X Y := by
  have seq {X : L.Sub ι} (h : c.Reg X) := (Class.closure_iff_seq (P := c.Reg ⊓ Bdl)).1 (Class.closure_iff.2 fun _ => c.C.exists_regular_subbundle_near c.bdl h)
  obtain ⟨A, a, s⟩ := seq h
  obtain ⟨B, b, t⟩ := seq h'
  filter_upwards [eventually_countable_forall.2 fun n => c.eventually_share (c.CurveSheaves.sup (c.C.sheaves_sheaf (a n).1) (c.C.sheaves_sheaf (b n).1))]
    with y h v u
  refine tendsto_nhds_unique (((((val v).continuous.tendsto _).comp s).dist (((val v).continuous.tendsto _).comp t)).congr fun n => ?_) (s.dist t)
  have := h n v u
  rw [share_sup v (a n).2 (b n).2, sheafCorank, Hom.map_sup, sat_sheaf (a n).2, sat_sheaf (b n).2, rk_sup_eq_dist] at this
  simp only [Function.comp]; linarith

omit [RegularDivisors L] in
theorem eventually_exact (l : P ≤ c.Reg) (n : P.IsCountable) : ∀ᶠ y in c.generic, ∀ v, y.Near v →
    ∃ φ : PartialRankEmbedding P.closure (Fib v), ∀ {ι : Type} [Finite ι] (X : L.Sub ι), φ X = val v X := by
  filter_upwards [eventually_countable_forall.2 fun k => (eventually_countable_ball (n (Fin k))).2 fun X x =>
    (eventually_countable_ball (n (Fin k))).2 fun Y y => c.eventually_dist_val (l x) (l y)] with y h v u
  refine exists_pEmb v fun {ι} _ X Y x y => eqOn_closure₂ (f := fun X Y => dist (val v X) (val v Y)) (fun X x Y y => ?_)
    (continuous_dist_val₂ continuous_const continuous_fst continuous_snd) continuous_dist X x Y y
  simpa using h _ _ (P.reindex (e := Finite.equivFin ι) x) _ (P.reindex (e := Finite.equivFin ι) y) v u

end Curve
end GaussianFoundations
