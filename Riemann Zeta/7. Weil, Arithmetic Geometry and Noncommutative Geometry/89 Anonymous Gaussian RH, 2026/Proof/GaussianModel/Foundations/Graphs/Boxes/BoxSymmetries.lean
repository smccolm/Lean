-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.ChineseRemainder
import GaussianModel.Foundations.Graphs.Boxes.FactorExchange
import GaussianModel.Foundations.Graphs.Boxes.LimitFormula
import GaussianModel.Foundations.Graphs.SubspaceDrift

noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology Function
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {y : c.Point}
  {ψ χ φ' φ : Z → ℝ}

theorem sup_eq_add (p : IsProfile φ) (q : IsProfile χ) (d : Disjoint (support φ) (support χ)) : φ ⊔ χ = φ + χ := by
  ext σ
  by_cases z : φ σ = 0
  exacts [by simp [z, q.1], by simp [notMem_support.1 (Set.disjoint_left.1 d z), p.1]]

omit [RegularDivisors L] in
theorem pure_of_graph {v} (z : y.graph φ v ≠ 0) : y.Pure v (y.offset v) :=
  Curve.Point.pure_of_unit ((y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul z))

omit [RegularDivisors L] in
theorem isPure_graph (y : c.Point) (φ) : IsPure y (y.graph φ) := .of_forall fun _ z => ⟨_, pure_of_graph z⟩

section
variable (f : y.Fine)
include f

omit [RegularDivisors L] in
theorem deg_graph (p : IsProfile φ) : ∫ v, y.graph φ v = ∫ σ, φ σ := f.integral_graph p.2.1

omit [RegularDivisors L] in
theorem deg_sup (p : IsProfile φ) (q : IsProfile χ) (d : Disjoint (support φ) (support χ)) :
    ∫ v, (y.graph φ ⊔ y.graph χ) v = (∫ v, y.graph φ v) + ∫ σ, χ σ := by
  rw [← y.graph_sup, deg_graph f (p.sup q), deg_graph f p, sup_eq_add p q d, integral_add' p.2 q.2]

omit [RegularDivisors L] in
theorem Λ_eq_boxLen (p : IsProfile φ) : y.Λ ψ φ' φ = boxLen (c.graph ψ) (y.graph φ') (y.graph φ) := by
  simp only [Curve.Point.Λ, f.apply_K p]; rfl

theorem le_Λ (p' : IsProfile φ') (p : IsProfile φ) (ψ k) : excMod (y.graph φ') (c.K k ψ) (y (c.K k φ)) ≤ y.Λ ψ φ' φ := by
  rw [Λ_eq_boxLen f p, f.apply_K p]; exact le_boxLen (f.regular p') (f.regular p) _ k

theorem tendsto_Λ (p' : IsProfile φ') (p : IsProfile φ) (ψ) :
    Tendsto (fun k => excMod (y.graph φ') (c.K k ψ) (y (c.K k φ))) atTop (𝓝 (y.Λ ψ φ' φ)) := by
  simp only [Λ_eq_boxLen f p, f.apply_K p]; exact tendsto_boxLen _ (f.regular p') (f.regular p)

theorem bounds : Bounds y.Λ where
  zero {φ' φ} p' p := tendsto_nhds_unique (tendsto_Λ f p' p 0) <| tendsto_nhds_of_eventually_eq <| by
    have r := f.regular p'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ σ, φ σ)] with k l
    rw [c.K_zero, excMod_eq r.integrable r.nonneg Bdl.top (y.isBundle_point_apply _), sheaf_top, top_sup_eq, lenMod_top r.nonneg, y.emb.rk_eq (f.dom_K p k),
      c.rk_K p, deg_graph f p', max_eq_left (sub_nonneg.2 l), Nat.card_fin]; ring
  lipschitz {ψ χ φ' φ} h h' p' p := ciSup_le fun k => by
    have r := f.regular p'
    have := p'.integral_nonneg
    grw [excMod_le r.integrable r.nonneg _ _ (c.K k χ) (y (c.K k φ)), le_Λ f p' p, excess_self₃, deg_graph f p', excess_le_dist₂, c.dist_K_le h h']; linarith
  mono {ψ φ' φ χ' χ} _ p' p q' q l' l := by
    have r := f.regular p'
    have r' := f.regular q'
    have le k := y.emb.mono (f.dom_K q k) (f.dom_K p k) (c.K_anti p q l k)
    refine ⟨ciSup_le fun k => (excMod_mono_left r'.integrable (.of_forall (y.graph_mono l')) ..).trans
      ((excMod_mono r'.integrable r'.nonneg le_rfl (le k)).trans (le_Λ f q' q ψ k)), le_sub_comm.1 (ciSup_le fun k => ?_)⟩
    have a := excMod_le r'.integrable r'.nonneg (c.K k ψ) (y (c.K k χ)) (c.K k ψ) (y (c.K k φ))
    have b := excMod_sub_le r.integrable r.nonneg r'.integrable (y.graph_mono l') (c.K k ψ) (y (c.K k φ))
    have e := f.apply_K p k ▸ exc_van_le_integral (f.regular p) (c.K k ψ)
    have := q'.integral_nonneg
    have := sub_nonneg.2 (integral_mono p'.2 q'.2 l')
    grw [excess_self₃, deg_graph f q', y.emb.exc_apply_apply (f.dom_K p k) (f.dom_K q k), excess_le_dist₂, c.dist_K_le p q, Flow.dist₁_eq p.2 q.2,
      sup_eq_right.2 l, inf_eq_left.2 l] at a
    grw [deg_graph f q', deg_graph f p', e, deg_graph f p] at b
    linarith [le_Λ f p' p ψ k]

end

/-- Conditions for box symmetries with fields `fine`, `eq`. See `Boxes.Settled.rules`. -/
structure Settled (y : c.Point) : Prop where
  fine : y.Fine
  eq : ∀ᶠ y' in c.generic, ∀ ψ φ' φ, IsProfile ψ → IsProfile φ' → IsProfile φ → y'.Λ ψ φ' φ = y.Λ ψ φ' φ

variable (c) in
theorem eventually_generic_settled : ∀ᶠ y in c.generic, Settled y := by
  obtain ⟨s, m, h⟩ := Bounds.eventually (c.fine.mono fun _ => bounds) fun ψ φ' φ _ p' _ => by
    choose r h using fun k => c.exists_excMod (c.alg_K k ψ) (c.alg_K k φ) p'
    exact ⟨⨆ k, r k, (eventually_countable_forall.2 h).mono fun _ => iSup_congr⟩
  filter_upwards [m, c.fine] with y k f using ⟨f, eventually_of_mem m (h y k)⟩

theorem Λ_le_sup (h : IsProfile ψ) (q : IsProfile χ) (p' : IsProfile φ') (p : IsProfile φ) (d : ∀ θ ∈ support φ', ∀ ρ ∈ support φ, χ (ρ * θ⁻¹) = 0) :
    ∀ᶠ y in c.generic, y.Λ ψ φ' φ ≤ y.Λ (ψ ⊔ χ) φ' φ := by
  filter_upwards [split (c.graph ψ), c.fine] with y s f
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, l⟩ := (s (c.K · χ) (∫ σ, χ σ) _ _ (fun k => c.fine.mono fun y f => ⟨f.dom_K q k, _, f.regular q, deg_graph f q, f.apply_K q k⟩)
    (f.regular p') (f.regular p) (.of_forall fun v z => ⟨_, _, pure_of_graph z, f.regular (q.shift (y.offset v)),
      by rw [deg_sup f p (q.shift _) (Set.disjoint_left.2 fun ρ m => not_not.2 (d _ (right_ne_zero_of_mul z) ρ m)), Flow.integral_shift],
      fun k => by rw [(pure_of_graph z).val_eq (f.dom_K q k), ← c.K_shift q, f.apply_K (q.shift _)]⟩) ε hε).exists
  grw [Λ_eq_boxLen (ψ := ψ) f p, l, ← le_Λ f p' p _ k, c.K_sup h q, f.apply_K p]; rfl

theorem Settled.rules (s : Settled y) : Rules y.Λ where
  toBounds := bounds s.1
  add {ψ φ χ φ'} h p q p' d := by
    have f := s.1
    constructor
    · refine tendsto_nhds_unique (tendsto_Λ f (p.add q) p' ψ) (((tendsto_Λ f p p' ψ).add (tendsto_Λ f q p' ψ)).congr fun k => ?_)
      rw [y.graph_add, excMod_add (f.regular p).integrable (f.regular q).integrable fun v => or_iff_not_and_not.2 fun z =>
        Set.disjoint_left.1 d (right_ne_zero_of_mul z.1) (right_ne_zero_of_mul z.2)]
    obtain ⟨y', e, f, a⟩ := (s.2.and (c.fine.and (boxLen_sup (c.graph ψ)))).exists
    rw [← e _ _ _ h p' p, ← e _ _ _ h p' q, ← e _ _ _ h p' (p.add q), Λ_eq_boxLen f p, Λ_eq_boxLen f q, Λ_eq_boxLen f (p.add q), ← sup_eq_add p q d, y'.graph_sup]
    exact a _ _ _ (f.regular p') (f.regular p) (f.regular q) (isPure_graph ..) (by rw [deg_sup f p q d, deg_graph f q])
  shift {ψ φ' φ} u h p' p := by
    obtain ⟨y', e, f, e'⟩ := (s.2.and (c.fine.and (c.eventually_smul s.2))).exists
    rw [← e _ _ _ h (p'.shift u) (p.shift u), ← e' u _ _ _ h p' p]
    exact iSup_congr fun k => by rw [excMod_congr (f.graph_shift u φ'), c.K_shift p]; rfl
  pullback {ψ φ' φ} u h p' p := by
    refine tendsto_nhds_unique (tendsto_Λ s.1 (p'.pullback u) p _) (((tendsto_Λ s.1 p' p ψ).const_mul _).congr fun k => ?_)
    rw [← s.1.excMod_pullback (c.alg_K k ψ) (c.alg_of_const (y.const _)) p', c.K_shift h, c.tr_const (y.const _)]
  anti {ψ χ φ' φ S} h q p' p k m l := by
    have E := h.indicator k.measurableSet.compl
    obtain ⟨y', e, a⟩ := (s.2.and (Λ_le_sup q E p' p fun θ a ρ b => by simp [m θ a ρ b])).exists
    rw [e _ _ _ q p' p, e _ _ _ (q.sup E) p' p] at a
    have r := s.1.regular p'
    exact a.trans (ciSup_le fun k => (excMod_mono r.integrable r.nonneg
      (c.K_anti h (q.sup E) (fun σ => by by_cases z : σ ∈ S <;> simp [z, l]) k) le_rfl).trans (le_Λ s.1 p' p ψ k))

end GaussianFoundations.Boxes
