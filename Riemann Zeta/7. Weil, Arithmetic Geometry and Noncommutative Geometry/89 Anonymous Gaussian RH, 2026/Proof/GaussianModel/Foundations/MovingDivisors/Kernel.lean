-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.MovingDivisors.Vanishing
import GaussianModel.Foundations.MovingDivisors.Sheaf
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.RankOneReduction
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Convergence

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z} {P : Class L}
  [i : c.IsSubfield P] {F : c.Point → L.Sheaf ι} {X Y : c.Point → L.Sub ι} {J J' : c.Point → L.Place → ℝ}

theorem exists_of_tendsto {f : ℕ → c.Point → ℝ} {g : c.Point → ℝ} (h : ∀ n, ∃ r, ∀ᶠ y in c.generic, f n y = r)
    (t : ∀ᶠ y in c.generic, Tendsto (f · y) atTop (𝓝 (g y))) : ∃ r, ∀ᶠ y in c.generic, g y = r := by
  choose r e using h
  exact ⟨limUnder atTop r, ((eventually_countable_forall.2 e).and t).mono fun y h => (h.2.congr h.1).limUnder_eq.symm⟩

variable (c P) in
/-- `∃ K, P K ∧ ∀ᶠ y : c.Point in c.generic, y K = X y`, as used in `Curve.IsValue.comap`, `Curve.MovingIn.isValue`. -/
def IsValue (X : c.Point → L.Sub ι) : Prop := ∃ K, P K ∧ ∀ᶠ y : c.Point in c.generic, y K = X y

namespace IsValue

theorem comap : c.IsValue P X → ∀ f : Mat κ ι, c.IsValue P fun y => (X y).comap f := fun ⟨K, p, e⟩ f =>
  ⟨K.comap f, P.comap p, (e.and (c.eventually_dom (i.alg p))).mono fun y h => by simp [h]⟩

theorem exists_eventually_exc_eq : c.IsValue P X → c.IsValue P Y → ∃ r, ∀ᶠ y in c.generic, exc (X y) (Y y) = r := fun ⟨K, p, e⟩ ⟨K', p', e'⟩ =>
  ⟨exc K K', by filter_upwards [e, e', c.eventually_dom (i.alg p), c.eventually_dom (i.alg p')] with y e e' d d'; simp [← e, ← e', d, d']⟩

theorem exists_rk : c.IsValue P X → ∃ r, ∀ᶠ y in c.generic, rk (X y) = r := fun h => by simpa using h.exists_eventually_exc_eq (Y := fun _ => ⊥) ⟨⊥, by simp⟩

theorem of_tendsto {Y : ℕ → c.Point → L.Sub ι} (h : ∀ n, c.IsValue P (Y n)) (t : ∀ᶠ y in c.generic, Tendsto (Y · y) atTop (𝓝 (X y))) :
    c.IsValue P X := by
  choose K p e using h
  have d := eventually_countable_forall.2 fun n => c.eventually_dom (i.alg (p n))
  replace t := ((eventually_countable_forall.2 e).and t).mono fun y h => h.2.congr fun n => (h.1 n).symm
  obtain ⟨K', l⟩ := cauchySeq_tendsto_of_complete (u := K) <| by
    obtain ⟨y, d, t⟩ := (d.and t).exists
    simpa only [Metric.cauchySeq_iff, y.emb.dist_eq (d _) (d _)] using t.cauchySeq
  have p' := i.copious.closed.of_tendsto l (.of_forall p)
  refine ⟨K', p', ?_⟩
  filter_upwards [d, t, c.eventually_dom (i.alg p')] with y d t d' using tendsto_nhds_unique ((y.emb.tendsto_iff (.of_forall d) d').2 l) t

end IsValue

namespace MovingIn

theorem isValue (h : c.MovingIn P F) (σ : Sections c.C c.A) (l : ∀ᶠ y in c.generic, Lies σ.sitesᶜ (F y)) (k) :
    c.IsValue P fun y => σ.Γ k (F y) := by
  obtain ⟨μ, _, f, Y, B, r, b, p, o, u, e⟩ := h.exists_off σ.countable l
  refine .of_tendsto (Y := fun n y => ((σ.Γ (n + k) (sheaf (Y ⊓ y B))).map (f.right _)).comap ((Mat.widen (k.le_add_left n)).left ι))
    (fun n => ?_) (e.mono fun y e => ?_)
  · have g := σ.const_Γ (n + k) (sheaf Y)
    refine ⟨((σ.Γ (n + k) (sheaf Y) ⊓ B.right _).map (f.right _)).comap ((Mat.widen (k.le_add_left n)).left ι),
      P.comap (P.map (P.inf (i.const g) (P.right p))), ?_⟩
    filter_upwards [c.eventually_dom (i.alg p), c.eventually_dom (c.alg_of_const g)] with y d d'
    rw [sheaf_inf b (y.isBundle_point_apply B), σ.Γ_inf_const (σ.dom_sheaf r o) (y.const B) (y.on u)]
    simp (disch := in_class) only [PHom.map_comap, PHom.map_map, PHom.map_inf, PHom.map_right, y.map_const g]
  · have d := σ.dom_sheaf (c.Reg.inf r (c.C.regular_const (y.const B))) ((On _).inf o (y.on u))
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      ((σ.tendsto_excess_sections_map f d).comp (tendsto_add_atTop_nat k)))
    rw [← σ.comap_widen (k.le_add_left n), e]
    exact (dist_comap_le ..).trans (by simp [dist_eq_excess_add_excess, excess_eq_zero₂.2 (σ.map_Γ_le f d)])

omit i in
theorem exists_sections (h : c.MovingIn P F) : ∃ σ : Sections c.C c.A, ∀ᶠ y in c.generic, σ.Dom (F y) := by
  obtain ⟨S, n, l⟩ := h.exists_lies
  obtain ⟨g, d⟩ := c.σ.exists_copy n
  exact ⟨c.σ.copy g, (h.auxiliaryTransform.and l).mono fun y h => Sections.dom_of_lies _ h.1 h.2 d⟩

theorem exists_rk_height (h : c.MovingIn P F) :
    (∃ r, ∀ᶠ y in c.generic, rk (sat (F y)) = r) ∧ ∃ r, ∀ᶠ y in c.generic, height (F y) = r := by
  obtain ⟨σ, d⟩ := h.exists_sections
  choose a e using fun k => (h.isValue σ (d.mono fun _ => And.right) k).exists_rk
  replace e k := ((e k).and d).mono fun y h => (σ.rk_Γ_eq h.2).symm.trans h.1
  have t y := (tendsto_H1 (bot_le (a := F y))).comp tendsto_natCast_atTop_atTop
  obtain ⟨r, h⟩ : ∃ r, ∀ᶠ y in c.generic, rk (sat (F y)) = r :=
    exists_of_tendsto (f := fun k y => rk (sat (F y)) + (H1 ⊥ (F y) (k + 1 : ℕ) - H1 ⊥ (F y) k))
      (fun k => ⟨a (k + 1) - a k, ((e k).and (e (k + 1))).mono fun y h => by push_cast at *; linarith⟩)
      (.of_forall fun y => by simpa using (((t y).comp (tendsto_add_atTop_nat 1)).sub (t y)).const_add (rk (sat (F y))))
  exact ⟨⟨r, h⟩, exists_of_tendsto (f := fun k y => height (F y) - H1 ⊥ (F y) k)
    (fun k => ⟨k * r - a k, ((e k).and h).mono fun y h => by grind⟩) (.of_forall fun y => by simpa using (t y).const_sub (height (F y)))⟩

theorem tr : c.MovingIn P F → ∀ u : Z, c.MovingIn c.Alg fun y => F (u • y) := fun ⟨κ, _, f, Y, _, r, b, p, e⟩ u =>
  ⟨κ, _, f, Y, _, r, b, c.alg_tr u (i.alg p), (c.tendsto_smul u).eventually e⟩

theorem movingDiv_quantile [RegularDivisors L] {t} (h : c.MovingIn P F) (l : ∀ᶠ y in c.generic, sheafCorank (F y) < t) :
    c.MovingDivIn P fun y => Places.quantile (F y) t := by
  have unit {I : c.Point → L.Sheaf Unit} {t} (h : c.MovingIn P I) (l : ∀ᶠ y in c.generic, sheafCorank (I y) < t) :
      c.MovingDivIn P fun y => Places.quantile (I y) t := by
    obtain ⟨S, n, o⟩ := h.exists_lies
    obtain ⟨g, d, -⟩ := exists_copies ℕ Set.countable_empty n n (Set.empty_disjoint S)
    obtain ⟨k, e⟩ := RegularDivisors.sorted (L := L) t
    exact ⟨_, fun m => .sorted (fun a => h.move (g a)) m (k m), (l.and o).mono fun y h =>
      e _ g h.1 fun m => ⟨(g · '' S), fun a _ => Lies.image h.2 _, fun _ _ _ l => d.pairwise l.ne⟩⟩
  cases isEmpty_or_nonempty ι
  · refine (MovingDivIn.const c.C.regularLaws.zero).congr (l.mono fun y l => .of_forall fun v => ?_)
    exact (quantile_le le_rfl ((tail_le_card ..).trans (by simpa using (sheafCorank_nonneg _).trans l.le))).antisymm (quantile_nonneg ..)
  obtain ⟨S, n, o⟩ := h.exists_lies
  obtain ⟨Φ, p, k, u⟩ := c.C.ample.exists_packing ι n
  have a := o.mono fun y o => Lies.apart_compl o (lies_sheaf u)
  have m : c.MovingIn P fun _ => sheaf Φ := .const (c.C.sheaves_const k)
  refine (unit (I := fun y => pack (sheaf Φ) (F y)) (t := t / Nat.card ι) ?_ ((a.and l).mono fun y h => ?_)).congr
    (a.mono fun y a => by rw [p.quantile_pack (c.C.neutral k) a])
  · exact (m.inf (h.comap _)).map _
  · rw [p.corank_pack_sheaf (c.C.neutral k) h.1]; exact div_lt_div_of_pos_right h.2 (Nat.cast_pos.2 Nat.card_pos)

end MovingIn

namespace MovingDivIn

theorem tr : c.MovingDivIn P J → ∀ u : Z, c.MovingDivIn c.Alg fun y => J (u • y) := fun ⟨_, m, t⟩ u =>
  ⟨_, fun n => (m n).tr u, (c.tendsto_smul u).eventually t⟩

variable [RegularDivisors L]

theorem isValue (h : c.MovingDivIn P J) (σ : Sections c.C c.A) (k) : c.IsValue P fun y => σ.van k (J y) := by
  obtain ⟨I, m, t⟩ := h
  obtain ⟨S, s, l⟩ := MovingIn.exists_lies_family m
  obtain ⟨g, d⟩ := Site.exists_disjoint s σ.countable
  replace l := l.mono fun _ l n => Lies.compl (Lies.image (l n) g) d
  suffices c.IsValue P fun y => (σ.van k (J y)).left Unit by convert this.comap (.pull Prod.fst); ext; simp
  refine .of_tendsto (fun n => ((m n).move g).isValue σ (l.mono fun _ l => l n) k) ?_
  filter_upwards [t, l, eventually_countable_forall.2 fun n => ((m n).move g).auxiliaryTransform] with y t l s
  exact σ.vanLaws.tendsto (fun n => ⟨s n, l n⟩) (t.copy g) k

theorem exists_dist (h : c.MovingDivIn P J) (h' : c.MovingDivIn P J') : ∃ r, ∀ᶠ y in c.generic, ∫ v, |J y v - J' y v| = r := by
  refine exists_of_tendsto (f := fun k y => dist (c.σ.van k (J y)) (c.σ.van k (J' y))) (fun k => ?_)
    ((h.regular.and h'.regular).mono fun y h => tendsto_nhds_of_eventually_eq (c.σ.eventually_dist_van h.1 h.2))
  obtain ⟨a, e⟩ := (h.isValue c.σ k).exists_eventually_exc_eq (h'.isValue c.σ k)
  obtain ⟨b, e'⟩ := (h'.isValue c.σ k).exists_eventually_exc_eq (h.isValue c.σ k)
  exact ⟨a + b, EventuallyEq.add e e'⟩

theorem exists_integral (h : c.MovingDivIn P J) : ∃ r, ∀ᶠ y in c.generic, ∫ v, J y v = r :=
  (h.exists_dist (.const c.C.regularLaws.zero)).imp fun r e => (e.and h.regular).mono fun y h =>
    .trans (integral_congr_ae (h.2.nonneg.mono fun v (h : 0 ≤ J y v) => by simp [abs_of_nonneg h])) h.1

theorem exists_lenMod (h : c.MovingDivIn P J) (m : c.MovingIn P F) : ∃ r, ∀ᶠ y in c.generic, lenMod (J y) (F y) = r := by
  obtain ⟨σ, d⟩ := m.exists_sections
  refine exists_of_tendsto (f := fun k y => exc (σ.Γ k (F y)) ((σ.van k (J y)).left ι)) (fun k => ?_) ((d.and h.regular).mono fun y ⟨d, r⟩ => ?_)
  · obtain ⟨K, p, e⟩ := h.isValue σ k
    exact (m.isValue σ (d.mono fun _ => And.right) k).exists_eventually_exc_eq
      ⟨K.left ι, P.left p, (e.and (c.eventually_dom (i.alg p))).mono fun y h => by simp [h]⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun k => sub_le_iff_le_add.2 (σ.vanLaws.lenMod_le d r k))
      (σ.vanLaws.excess_le_lenMod d r)
    simpa [sub_eq_add_neg] using ((tendsto_H1 (bot_le (a := F y))).comp
      (tendsto_atTop_add_const_right _ (-∫ v, J y v) tendsto_natCast_atTop_atTop)).const_sub (lenMod (J y) (F y))

theorem of_tendsto {D : ℕ → c.Point → L.Place → ℝ} (h : ∀ n, c.MovingDivIn P (D n))
    (t : ∀ᶠ y in c.generic, c.Regular (J y) ∧ Tendsto (fun n => ∫ v, |D n y v - J y v|) atTop (𝓝 0)) : c.MovingDivIn P J := by
  have near (n : ℕ) : ∃ I, c.MovingIn P I ∧ ∀ᶠ y in c.generic, Integrable (D n y) ∧ err (D n y) (I y) ≤ 1 / (n + 1) := by
    have ⟨I, m, t⟩ := h n
    have steady k : ∃ r, ∀ᶠ y in c.generic, err (D n y) (I k y) = r := by
      obtain ⟨⟨a, ea⟩, b, eb⟩ := (m k).exists_rk_height
      obtain ⟨l, el⟩ := (h n).exists_lenMod (m k)
      obtain ⟨d, ed⟩ := (h n).exists_integral
      exact ⟨1 - a + l + |b - d|, by filter_upwards [ea, eb, el, ed] with y ea eb el ed; rw [err, sheafCorank_unit, ea, eb, el, ed]⟩
    choose r e using steady
    obtain ⟨y, t', e'⟩ := (t.and (eventually_countable_forall.2 e)).exists
    obtain ⟨k, l⟩ := (t'.err.eventually_le_const (Nat.one_div_pos_of_nat (n := n))).exists
    exact ⟨I k, m k, (t.and (e k)).mono fun y h => ⟨h.1.1, by rwa [h.2, ← e']⟩⟩
  choose I m e using near
  refine ⟨I, m, (t.and (eventually_countable_forall.2 e)).mono fun y ⟨⟨r, t⟩, e⟩ => tendsTo_iff_err.2 ⟨r.integrable, r.nonneg, ?_⟩⟩
  refine squeeze_zero (by simp) (fun n => (err_le r.integrable (e n).1 _).trans (add_le_add (e n).2 le_rfl)) ?_
  simpa [abs_sub_comm] using tendsto_one_div_add_atTop_nhds_zero_nat.add (t.const_mul 2)

end MovingDivIn
end GaussianFoundations.Curve
