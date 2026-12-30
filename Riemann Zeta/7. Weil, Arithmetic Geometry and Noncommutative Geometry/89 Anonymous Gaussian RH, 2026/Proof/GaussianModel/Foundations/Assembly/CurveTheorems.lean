-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Statement.Curves
import GaussianModel.Foundations.Orbits.Main
import GaussianModel.Foundations.CodesAndCurves.CodesAnyClasses
import GaussianModel.Foundations.RiemannRoch.Main
import GaussianModel.Foundations.Limit.Main
import GaussianModel.Foundations.Places.Main
import GaussianModel.Foundations.Sheaves.Main

namespace GaussianFoundations
open Filter Probe RiemannRochFamily Statement
variable {Z : Flow} {π : Primes Z} {L : Lin} [World L]

theorem RiemannRochFamily.Family.Derived.after {F G H : Family Z} (h : F.Derived G) (d : G.Derived H) : F.Derived H := by
  induction d with
  | refl => exact h
  | limit G H ξ Λ _ t ih => exact .limit G H ξ Λ ih t
  | extension G H φ _ c e ih => exact .extension G H φ ih c e

/-- Construction for curve theorems in terms of `Flow`, `Lin`. -/
def RiemannRochFamily.Family.Solution.ofCopies {L' : Lin} [World L'] {𝒰} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') {A : Z → L.Sub Unit} {A'}
    (t : ∀ z, Λ.To (fun _ => A z) (A' z)) (G : Family.Solution ⟨L', A'⟩) : Family.Solution ⟨L, A⟩ :=
  { G with derived_term := fun n => .after (.copies Λ t) (G.derived_term n), swaps := fun h => G.swaps (Λ.hasSwaps_neutral fun _ => h) }

theorem Code.exists_solution (c : Code L π) : ∃ (G : Family.Solution ⟨L, c.A⟩) (c' : Code G.L π), c'.A = G.A ∧ (c.A.Injective →
    ∃ X : Curve G.L Z, X.C = G.Λ.constants ∧ X.A = G.A ∧ (c.Lipschitz → c'.Lipschitz ∧ X.Lipschitz)) := by
  obtain ⟨b, f, lip, ⟨W⟩⟩ := c.exists_windows
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => by simp
  obtain ⟨A, t, f₁⟩ := b.exists_limit Λ (A := fun _ => c.A) (C := fun _ => b.height) (by simpa) tendsto_const_nhds
  let F : Family Z := ⟨L₁, A⟩
  have rich : Rich b Neutral F.A := W.rich f Λ t
  have heir : c.InheritsDistanceBounds c.A F.A := .derived (F := ⟨L, c.A⟩) .self (.copies Λ t)
  obtain ⟨G⟩ := RiemannRoch.out F <| rich.linear <| have ⟨c₁, e, _⟩ := heir.exists_code f f₁; e ▸ c₁.le_ht
  have rich := rich.solution G
  obtain ⟨c', e, lip', -⟩ := (heir.derived G.derived).exists_code f rich.1
  refine ⟨G.ofCopies Λ t, c', e, fun inj => ?_⟩
  obtain ⟨X, eC, eX, l⟩ := rich.exists_curve (f.injective rich.1 inj) G.sections.some fun u n g z K h =>
    e ▸ c'.rk_translate g z (G.Λ.constants.neutral h) u
  exact ⟨X, eC, eX, fun h => ⟨lip' h, l (lip h)⟩⟩

theorem Sections.rest [Sheaves L] {C : Constants L} {A : Z → L.Sub Unit} (σ : Sections C A) : RiemannRochSectionProperties σ :=
  ⟨fun _ _ _ => σ.Γ_tens, fun f _ _ _ _ => σ.generation_le f, fun f _ _ _ => σ.exc_weightedSections_map_le_H1 f⟩

theorem Join.theoremA : RiemannRochForLimitCode := fun Z _ L _ c => by
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨φ, -, -, t⟩ := Λ.exists_ext
  have G := (RiemannRoch.out _ (c.linear Λ fun _ => t _)).some.ofCopies Λ fun _ => t _
  obtain ⟨c', e⟩ := c.derived G.derived
  exact ⟨G, c', _, G.sections.some, e, Sections.rest _⟩

namespace Curve
open Sheaf Places MeasureTheory
variable [Sheaves L] [Places L] [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c]

theorem areGraphs : AreGraphs c c.K (·.unit) where
  generic := inferInstance
  unit_nonneg y := y.unit_nonneg
  normal := c.normal.mono fun y n => ⟨n.ae_unit_pos.mono fun v h => ⟨fun p => ⟨_, y.pure_of_unit p⟩, fun ⟨s, p⟩ => h ⟨s, trivial, p⟩⟩, n.preserving⟩
  orders := c.normal.mono fun y n v v' u p p' e ι _ f Y x a => by
    simpa [tailOf_eq, c.isBundle_of_expr x, c.isBundle_of_expr (c.expr_tr u x)] using n.tailOf_tr p p' e f (c.alg_of_expr x) a
  sections p := by
    obtain ⟨I, m, t⟩ := c.movingDiv_graph p
    obtain ⟨S, s, l⟩ := MovingIn.exists_lies_family m
    obtain ⟨g, d⟩ := Site.exists_disjoint s c.σ.countable
    refine ⟨fun n y => move g (I n y), fun n => (m n).move g, ?_⟩
    filter_upwards [t, l, c.fine, eventually_countable_forall.2 fun n => ((m n).move g).auxiliaryTransform] with y t l f auxiliaryTransform
    have dom n : c.σ.Dom (move g (I n y)) := ⟨auxiliaryTransform n, Lies.mono (Lies.image (l n) g) d.subset_compl_left⟩
    exact ⟨dom, t.copy g, fun k => ⟨f.dom_K p k, f.apply_K p k ▸ c.σ.vanLaws.tendsto dom (t.copy g) k⟩⟩

omit [RegularDivisors L] in
theorem isBump_bump [GraphBoxes c] [GraphHeights c] {t} (l : c.S.t₁ < t) (l' : t < c.S.γ) : c.IsBump (c.S.bump t) := by
  refine ⟨c.S.isProfile_bump l, c.S.continuous_bump l, c.S.integral_bump_pos l l', ?_, 450 * c.S.C₀ ^ 2,
    fun h p z k => by simpa using GraphHeights.out (c := c) (k := k) z l l' p k.cast_nonneg le_rfl⟩
  conv_lhs => rw [← GraphBoxes.adj_bump l]
  simp [Flow.adj, (Z.exp_pos _).ne', integral_inv_eq_self]

end Curve

theorem Join.theoremB [CurvesHaveGraphs] : TheoremB := fun Z _ π L _ code lie ind lip f => by
  obtain ⟨G, code', e, h⟩ := code.exists_solution
  obtain ⟨c, eC, eA, h⟩ := h f.injective
  obtain ⟨_, _, _, _, _, _⟩ := CurvesHaveGraphs.out c
  have good {t} (l : c.S.t₁ < t) (l' : t < c.S.γ) : GoodBump π c.σ c.K c.S.C₀ (c.S.bump t) :=
    ⟨c.S.isProfile_bump l, c.S.continuous_bump l, c.S.bump_one_pos l l',
      fun z => (inv_mul_eq_iff_eq_mul₀ (Z.exp_pos z).ne').1 (congrFun (GraphBoxes.adj_bump l) z), fun h p z k w i => GraphHeights.out z l l' p i.1 i.2,
      (c.isBump_bump l l').weil (h lip).2 (eA ▸ e ▸ (h lip).1.family) lie ind⟩
  refine ⟨G, code', _, _, c, e, (h lip).1, fun u _ k => c.injective (by simpa [eA, e] using k 1), eA, eC, c.σ.rest, c.K, _, ?_, c.areGraphs,
    c.B, c.S.C₀, c.S.t₁, c.S.s, c.expr_B, c.ht_B, c.fine.mono fun y f v p h => by simpa [Curve.Point.meet] using f.tail_meet p 1 1 h, ?_⟩
  · refine ⟨fun _ _ => by simp, fun h _ => c.comap_widen_K h _, fun p _ => c.rk_K_inf_T p, fun k p q => c.K_sup p q k,
      fun u => ⟨c.tr u, by simp +contextual, by simp, fun k _ p => (c.K_shift p k u).symm⟩, fun V v => ?_⟩
    obtain ⟨t, l, l', s⟩ := c.S.exists_bump v
    have b := c.isBump_bump l l'
    exact ⟨_, b.1, b.2, s, b.3, b.4, ⟨_, (good l l').ht_le⟩, (good l l').weil⟩
  · rw [c.rk_B, sub_sub_cancel]
    exact ⟨fun t m => good m.1 m.2, fun V v => (c.S.exists_bump v).imp fun _ => and_assoc.2⟩

end GaussianFoundations
