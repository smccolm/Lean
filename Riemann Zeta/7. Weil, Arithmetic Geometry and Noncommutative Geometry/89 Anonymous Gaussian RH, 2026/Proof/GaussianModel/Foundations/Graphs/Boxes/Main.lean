import GaussianModel.Foundations.Graphs.Boxes.QuantileSheaves
import GaussianModel.Foundations.Graphs.Boxes.Castelnuovo

noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology Set
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {y : c.Point}
  {ψ φ' φ : Z → ℝ}

theorem Settled.exc_sections_copy_le (s : Settled y) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) {g : Equiv.Perm Site} {k} (k') {Y : L.Sub (Fin k)}
    (d : Disjoint (g '' c.σ.sites) c.σ.sites) (reg : c.Reg Y) (o : On (g '' c.σ.sites)ᶜ Y) (l : Y ≤ c.K k ψ) :
    exc ((c.σ.copy g).Γ k' (sheaf Y)) ((perm g (c.K k' φ')).left (Fin k) ⊔ (c.K k φ).right (Fin k')) ≤ y.Λ ψ φ' φ := by
  by_cases b : Bdl Y
  swap
  · simpa [sheaf_of_not_isBundle b, exc] using (s.rules.bounds h p' p).1
  have C := c.σ.const_Γ k' (sheaf (perm g⁻¹ Y))
  obtain ⟨y', e, f, dΓ, dK⟩ := (s.2.and (c.fine.and ((c.eventually_dom (c.alg_of_const C)).and
    (c.eventually_dom ((c.alg_perm (g := g⁻¹)).2 (c.alg_K k φ)))))).exists
  have O {X : L.Sub (Fin k)} (o : On (g '' c.σ.sites)ᶜ X) : On c.σ.sitesᶜ (perm g⁻¹ X) :=
    (on_image_perm (g := g)).1 (by simpa [Set.image_compl_eq g.bijective] using o)
  have r := f.regular p'
  have d' := f.dom_K p' k'
  rw [← (perm g⁻¹).excess_hom_eq, c.σ.copy_Γ, Hom.map_sup, Lax.map_left, Lax.map_right, perm_inv_perm, perm_inv_perm, move_sheaf,
    ← y'.emb.exc_apply_apply dΓ (y'.Dom.sup (y'.Dom.left d') (y'.Dom.right dK)), y'.emb.map_sup (y'.Dom.left d') (y'.Dom.right dK), y'.emb.map_left d',
    y'.emb.map_right dK, y'.map_const C, f.apply_K p', y'.map_perm]
  grw [exc_sections_le_excMod r (Constants.regular_perm _ reg) (Invariant.bdl_perm _ b) (O o) (c.C.perm _ (y'.const _)) (O (y'.on (On.compl (c.on_K k φ) d))),
    excMod_perm r b (y'.isBundle_point_apply _), excMod_mono r.integrable r.nonneg l le_rfl, le_Λ f p' p, e _ _ _ h p' p]

theorem Settled.smul (s : Settled y) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) {a : ℝ} (ha : 0 < a) :
    y.Λ (a • ψ) (a • φ') (a • φ) = a ^ 2 * y.Λ ψ φ' φ := by
  rw [s.rules.formula h p' p, s.rules.formula (h.smul ha.le) (p'.smul ha.le) (p.smul ha.le), ← integral_const_mul]
  congr with x
  simp only [integrand, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm _ a, s.isEven.smul ha (h.1 _) (mul_nonneg (inv_pos.2 (Z.exp_pos _)).le (p'.1 _)) (p.1 _), mul_left_comm]

theorem Settled.adj (s : Settled y) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) : y.Λ (Z.adj ψ) φ φ' = y.Λ ψ φ' φ := by
  let e := (Homeomorph.shearMulRight Z).trans ((Homeomorph.inv Z).prodCongr (.refl Z))
  have m : MeasurePreserving e := ((Measure.measurePreserving_inv _).prod (.id _)).comp (measurePreserving_prod_mul ..)
  rw [s.rules.formula h p' p, s.rules.formula h.adj p p', ← m.integral_comp e.measurableEmbedding]
  congr with ⟨σ, θ⟩
  have := Z.exp_pos σ
  have H := s.isEven.smul this (h.1 σ) (p.1 (σ * θ)) (mul_nonneg (inv_pos.2 this).le (p'.1 θ))
  rw [mul_inv_cancel_left₀ this.ne', s.isEven.symm (ψ σ)] at H
  simp only [show e (σ, θ) = (σ⁻¹, σ * θ) from rfl, integrand, Flow.adj, Flow.exp_inv, inv_inv, inv_mul_cancel_left, H]
  field_simp

variable (c)

theorem exists_boxes : Nonempty (GraphBoxes c) := by
  obtain ⟨y, s, C, hC, T⟩ := ((eventually_generic_settled c).and (thin c)).exists
  have R := s.rules
  have F := s.isEven
  have A := c.alg_of_expr c.expr_B
  have z (x : ℝ) := le_max_right x 0
  exact ⟨{
    ℓ := ell y.Λ, isEven := F, continuous := F.continuous, symm := F.symm, zero := F.zero
    nonneg m a b := F.clamp m a b ▸ F.nonneg (z _) (z _) (z _)
    mono {m a b m' a' b'} l l' l'' := by
      rw [F.clamp, F.clamp m' a']
      exact (F.anti (z m') (z _) (z _) (by gcongr)).trans (F.mono (z _) (z _) (z _) (by gcongr) (by gcongr))
    smul m a b p := by rw [F.clamp, F.clamp m, ← F.smul p (z _) (z _) (z _)]; simp only [mul_max_of_nonneg _ _ p.le, mul_zero]
    Λ_eq h p' p := s.2.mono fun y e => (e _ _ _ h p' p).trans (R.formula h p' p)
    thin := ⟨C, hC, fun _ _ _ => F.thin T⟩
    thin_lipschitz lip := F.thin_lipschitz hC T ((c.drift_le_mul lip).imp fun C H h p => (c.modulus_mem A 1 p).2.trans (by simpa using H h p))
    exc_le k' _ h p' p d r o l := (s.exc_sections_copy_le h p' p k' d r o l).trans_eq (R.formula h p' p)
    adj_bump := R.adj_bump (fun _ m => s.symmetric m.1) hC T (by simpa using c.tendsto_modulus A 1) }⟩

instance : GraphBoxes c := (exists_boxes c).some

theorem eventually_formula [GraphBoxes c] : ∀ᶠ y : c.Point in c.generic, ∀ ψ φ' φ, IsProfile ψ → IsProfile φ' → IsProfile φ →
    y.Λ ψ φ' φ = boxIntegral (GraphBoxes.ℓ c) ψ φ' φ ∧ Tendsto (fun k => excMod (y.graph φ') (c.K k ψ) (y (c.K k φ))) atTop (𝓝 (y.Λ ψ φ' φ)) :=
  (eventually_generic_settled c).mono fun _ s ψ _ _ h p' p =>
    have ⟨_, e, k⟩ := (s.2.and (GraphBoxes.Λ_eq h p' p)).exists
    ⟨(e _ _ _ h p' p).symm.trans k, tendsto_Λ s.1 p' p ψ⟩

theorem integral_le_excess_kernel_apply (f : y.Fine) (h : IsProfile ψ) (p : IsProfile φ) {k : ℕ} {w : ℝ} (l : w ≤ k) (e : ∫ σ, φ σ = w - ∫ σ, ψ σ) :
    ∫ σ, φ σ ≤ exc (c.K k ψ ⊓ c.σ.T k w) (y (c.K k φ)) := by
  obtain ⟨v, pos, -⟩ := f.exists_place (p := fun _ => True) (by simp)
  obtain ⟨r, bound⟩ := ((IsCompact.inv h.3).mul p.3).bddAbove_image Z.continuous_pos.continuousOn
  let u := Z.real (r + 1)
  have d : Disjoint (Z.shift u ψ).support φ.support := Set.disjoint_left.2 fun σ m m' => by
    have := bound (mem_image_of_mem _ (mul_mem_mul (inv_mem_inv.2 (subset_tsupport ψ (a := σ * u⁻¹) m)) (subset_tsupport φ m')))
    norm_num [u] at this
  have dT := c.alg_of_const (c.σ.const_T k w)
  have pure := Curve.Point.pure_of_unit pos
  let X := c.tr (u * (y.offset v)⁻¹) (c.K k ψ)
  have : val v (X ⊓ c.σ.T k w ⊓ y (c.K k φ)) ≤ val v (c.σ.van k (y.graph (Z.shift u ψ ⊔ φ)) ⊓ c.σ.T k w) := by
    rw [y.graph_sup, c.σ.vanLaws.sup (f.regular (h.shift u)) (f.regular p), val_inf v (Neutral.inf (neutral_van ..) (neutral_van ..)) (c.C.neutral (c.σ.const_T ..)),
      val_inf v (neutral_van ..) (neutral_van ..), ← f.apply_K p, ← f.apply_K (h.shift u), inf_right_comm X]
    grw [Lax.inf_le, Lax.inf_le, pure.val_tr _ (f.dom_K h k), inv_mul_cancel_right, c.K_shift h]
  have := rk_mono this
  rw [Spec.rk_eq, Spec.rk_eq, c.σ.vanLaws.rk_inf_T (f.regular ((h.shift u).sup p)) l, deg_graph f ((h.shift u).sup p), sup_eq_add (h.shift u) p d,
    integral_add' (h.shift u).2 p.2, Flow.integral_shift, e, add_sub_cancel, sub_self, max_self] at this
  rw [excess_eq_rank_sub_rank_inf₂, c.rk_K_inf_T h l, ← c.rk_tr (u * (y.offset v)⁻¹), (c.tr _).map_inf (c.Alg.inf (c.alg_K k ψ) dT) (c.alg_of_const (y.const _)),
    (c.tr _).map_inf (c.alg_K k ψ) dT, c.tr_const (y.const _), c.tr_const (c.σ.const_T ..)]
  linarith [le_max_left (w - ∫ σ, ψ σ) 0]

theorem castelnuovo (h : IsProfile ψ) {k : ℕ} {w : ℝ} (lo : ∫ σ, ψ σ ≤ w) (l : w ≤ k) (b : Bdl (c.K k ψ ⊓ c.σ.T k w)) :
    (w - ∫ σ, ψ σ) * ∫ σ, Z.exp σ * ψ σ ≤ ht (c.K k ψ ⊓ c.σ.T k w) := by
  obtain ⟨y, s, C, hC, T⟩ := ((eventually_generic_settled c).and (thin c)).exists
  refine s.rules.castelnuovo s.isEven hC T (by simpa using c.tendsto_modulus (c.alg_of_expr c.expr_B) 1) h (sub_nonneg.2 lo) fun φ' φ p' p e => ?_
  have r := s.1.regular p'
  have comp := mul_le_mul_of_nonneg_left (integral_le_excess_kernel_apply c s.1 h p l e) p'.integral_nonneg
  have le := (excMod_mono r.integrable r.nonneg (inf_le_left (b := c.σ.T k w)) le_rfl).trans (le_Λ s.1 p' p ψ k)
  set K := c.K k ψ ⊓ c.σ.T k w
  have H := (ht_add_le_height r.integrable (sheaf K ⊔ sheaf (y (c.K k φ)))).trans (height_sup_le ..)
  rw [Hom.map_sup, sat_sheaf b, sat_sheaf (y.isBundle_point_apply _), height_sheaf b, height_neutral (y.neutral _), deg_graph s.1 p'] at H
  rw [excMod_eq r.integrable r.nonneg b (y.isBundle_point_apply _), deg_graph s.1 p'] at le
  rw [e, exc] at comp
  linarith [Degrees.ht_nonneg (Bdl.sup b (y.isBundle_point_apply (c.K k φ)))]

end GaussianFoundations.Boxes
