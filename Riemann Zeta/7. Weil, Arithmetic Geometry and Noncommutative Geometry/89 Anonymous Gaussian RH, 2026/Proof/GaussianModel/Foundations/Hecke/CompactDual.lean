-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open MeasureTheory Set InnerProductSpace ComplexConjugate

variable {G : Type} [CommGroup G] [TopologicalSpace G] {a : G}

theorem exists_char_of_commute {A : Type} [CStarAlgebra A] (L : G →* A) (u : ∀ g, star (L g) = L g⁻¹) {T : A} (sa : star T = T)
    (comm : ∀ g, L g * T = T * L g) (c : Continuous (L · * T)) (n : L a * T ≠ T) : ∃ χ : G →ₜ* Circle, χ a ≠ 1 := by
  let S := insert T (range L)
  have st : ∀ x ∈ S, star x ∈ S := by rintro _ (rfl | ⟨g, rfl⟩) <;> simp [S, sa, u]
  let B : StarSubalgebra ℂ A := ⟨Subalgebra.centralizer ℂ S.centralizer, star_mem_centralizer' fun _ => star_mem_centralizer' st⟩
  have : IsClosed (B : Set A) := Set.isClosed_centralizer _
  let _ : CommCStarAlgebra B := { mul_comm x y := Subtype.ext (centralizer_centralizer_comm_of_comm (S := S) (by
    rintro _ (rfl | ⟨g, rfl⟩) _ (rfl | ⟨h, rfl⟩) <;> simp [commute_iff_eq, comm, ← map_mul, mul_comm]) _ x.2 _ y.2) }
  let t : B := ⟨T, subset_centralizer_centralizer (.inl rfl)⟩
  let l : G →* B := L.codRestrict B fun g => subset_centralizer_centralizer (.inr ⟨g, rfl⟩)
  obtain ⟨φ, h⟩ := DFunLike.ne_iff.1 ((gelfandTransform_bijective B).1.ne (show l a * t ≠ t from fun e => n congr($e.1)))
  have h : φ (l a) * φ t ≠ φ t := map_mul φ _ _ ▸ h
  have z : φ t ≠ 0 := fun e => h (by simp [e])
  have one (g) : ‖φ (l g)‖ = 1 := CStarRing.norm_of_mem_unitary <| Unitary.mem_iff_star_mul_self.2 <| by
    rw [← map_star, show star (l g) = l g⁻¹ from Subtype.ext (u g), ← map_mul, ← map_mul]; simp
  have : Continuous fun g => φ (l g * t) / φ t := ((map_continuous φ).comp (c.subtype_mk _)).div_const _
  exact ⟨⟨.mk' (fun g => ⟨φ (l g), mem_sphere_zero_iff_norm.2 (one g)⟩) fun x y => Circle.ext ((congrArg φ (l.map_mul x y)).trans (map_mul ..)),
    .subtype_mk (by simpa [z] using this) _⟩, fun e => h (by rw [show φ (l a) = 1 from congr($e.1), one_mul])⟩

variable [IsTopologicalGroup G]

theorem exists_char_of_rep [CompactSpace G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : G →* H →L[ℂ] H) (u : ∀ g x y, ⟪L g x, L g y⟫_ℂ = ⟪x, y⟫_ℂ) {v : H} (c : Continuous (L · v)) (n : L a v ≠ v) :
    ∃ χ : G →ₜ* Circle, χ a ≠ 1 := by
  borelize G
  let μ : Measure G := .haar
  have mul (g h x) : L g (L h x) = L (g * h) x := by simp
  have adj (g x y) : ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ := by rw [← u g, mul]; simp
  have k : Continuous fun p : G × G => rankOne ℂ (L (p.1 * p.2) v) (L p.2 v) :=
    Continuous.clm_apply (f := fun p : G × G => (ContinuousLinearMap.smulRightL ℂ H H) (innerSL ℂ (L p.2 v)))
      ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp ((innerSL ℂ).continuous.comp (c.comp continuous_snd))) (c.comp continuous_mul)
  let T (h : G) : H →L[ℂ] H := ∫ g, rankOne ℂ (L (h * g) v) (L g v) ∂μ
  have eq (h x y) : ⟪x, T h y⟫_ℂ = ∫ g, ⟪x, L (h * g) v⟫_ℂ * ⟪L g v, y⟫_ℂ ∂μ := by
    have i : Integrable (fun g => rankOne ℂ (L (h * g) v) (L g v)) μ :=
      (k.comp (.prodMk_right h)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [ContinuousLinearMap.integral_apply i, ← integral_inner (i.apply_continuousLinearMap y)]
    simp only [inner_right_rankOne_apply]
  have cT : Continuous T := continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ k.continuousOn (by simp))
  clear_value T
  have left (h) : L h * T 1 = T h := ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => by
    rw [mul_apply_eq_comp, ← adj, eq, eq]; simp only [adj, mul, one_mul]
  refine exists_char_of_commute L (T := T 1) (fun g => ((ContinuousLinearMap.eq_adjoint_iff ..).2 (adj g)).symm)
    ((ContinuousLinearMap.eq_adjoint_iff ..).2 fun x y => ?_).symm
    (fun h => ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_) (by simpa only [left]) fun e => ?_
  · rw [← inner_conj_symm, eq, eq, ← integral_conj]; simp [mul_comm]
  · rw [left, mul_apply_eq_comp, eq, eq, eq_comm, ← integral_mul_left_eq_self _ h]; simp [u]
  let x := L a⁻¹ (L a v - v) - (L a v - v)
  have hx (y) : ⟪x, y⟫_ℂ = ⟪L a v - v, L a y - y⟫_ℂ := by rw [inner_sub_left, adj, ← inner_sub_right]
  have := eq 1 x x
  rw [hx, ← mul_apply_eq_comp, e] at this
  simp only [sub_self, inner_zero_right, one_mul, ← inner_conj_symm _ x, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at this
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (f := fun g => ‖⟪x, L g v⟫_ℂ‖ ^ 2) (x := 1)
    ((continuous_const.inner c).norm.pow 2) (.of_compactSpace _) (fun _ => sq_nonneg _) (by simpa [hx, sub_eq_zero])).ne (mod_cast this)

theorem exists_char [CompactSpace G] [T2Space G] (n : a ≠ 1) : ∃ χ : G →ₜ* Circle, χ a ≠ 1 := by
  borelize G
  let μ : Measure G := .haar
  let l (g : G) := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (measurePreserving_mul_left μ g)
  let L : G →* Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ⟨⟨fun g => (l g).toContinuousLinearMap, ContinuousLinearMap.ext (one_smul Gᵈᵐᵃ)⟩,
    fun g h => ContinuousLinearMap.ext fun f => .trans (by
      change Lp.compMeasurePreserving _ _ f = _; congr 2; ext; simp [mul_assoc, mul_left_comm])
      (Lp.compMeasurePreserving_comp_apply f (measurePreserving_mul_left μ h) (measurePreserving_mul_left μ g))⟩
  obtain ⟨f, c : Continuous f, h⟩ := separatesPoints_continuous_of_t35Space n
  let F : C(G, C(G, ℂ)) := .curry ⟨fun p => f (p.1 * p.2), by fun_prop⟩
  have e (g) : L g ((F 1).toLp 2 μ ℂ) = (F g).toLp 2 μ ℂ :=
    congrArg (ContinuousMap.toLp 2 μ ℂ) (show (F 1).comp (.mulLeft g) = F g by ext; simp [F])
  refine exists_char_of_rep L (v := (F 1).toLp 2 μ ℂ) (fun g => (l g).inner_map_map) (by simp only [e]; fun_prop) fun k => h ?_
  simpa [F] using congr($(ContinuousMap.toLp_injective μ ((e a).symm.trans k)) 1)

omit [IsTopologicalGroup G] in
theorem exists_bounded_trigPolynomial_approx (sep : ∀ a ≠ (1 : G), ∃ χ : G →ₜ* Circle, χ a ≠ 1) {g : G → ℂ} (c : Continuous g) {B ε : ℝ} (pos : 0 < B)
    (le : ∀ u, ‖g u‖ ≤ B) {K : Set G} (k : IsCompact K) (ε₀ : 0 < ε) :
    ∃ P ∈ Submodule.span ℂ (range fun (χ : G →ₜ* Circle) u => (χ u : ℂ)), (∀ u, ‖P u‖ ≤ B + ε) ∧ ∀ u ∈ K, ‖g u - P u‖ ≤ ε := by
  let ι (u : G) (χ : G →ₜ* Circle) : Circle := χ u
  have inj : ι.Injective := fun u v e => by_contra fun n =>
    (sep _ (div_ne_one.2 n)).elim fun χ h => h (by simpa [div_eq_one] using congrFun e χ)
  have := isCompact_iff_compactSpace.1 k
  have := Metric.instTietzeExtensionClosedBall.{0} ℂ (0 : ℂ) pos
  obtain ⟨F, b, e⟩ := ContinuousMap.exists_extension_forall_mem (t := Metric.closedBall 0 B)
    (Continuous.isClosedEmbedding (f := fun u : K => ι u) (by fun_prop) (inj.comp Subtype.val_injective)) ⟨(g ·), by fun_prop⟩ (by simp [le])
  let S : Set C((G →ₜ* Circle) → Circle, ℂ) := range fun χ => ⟨(· χ), by fun_prop⟩
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (StarAlgebra.adjoin ℂ S) fun x y n =>
    have ⟨χ, h⟩ := Function.ne_iff.1 n
    ⟨_, ⟨_, StarAlgebra.subset_adjoin _ _ ⟨χ, rfl⟩, rfl⟩, fun e => h (Circle.ext e)⟩
  obtain ⟨P, m, d⟩ := Metric.mem_closure_iff.1 (top.ge (x := F) trivial) ε ε₀
  have d (u) := (ContinuousMap.dist_apply_le_dist (ι u)).trans d.le
  refine ⟨P ∘ ι, ?_, fun u => (norm_le_of_mem_closedBall (Metric.mem_closedBall'.2 (d u))).trans (by simpa using b _), fun u h => ?_⟩
  swap; rw [← dist_eq_norm, ← show F (ι u) = g u from congr($e ⟨u, h⟩)]; exact d u
  refine Submodule.span_induction (p := fun (P : C((G →ₜ* Circle) → Circle, ℂ)) _ => ⇑P ∘ ι ∈ Submodule.span ℂ _) (fun P m => Submodule.subset_span ?_) (Submodule.zero_mem _)
    (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ => Submodule.smul_mem _ c) ((StarAlgebra.adjoin_eq_span (R := ℂ) S).le m)
  induction m using Submonoid.closure_induction with
  | mem P m =>
    obtain ⟨χ, rfl⟩ | ⟨χ, e⟩ := m
    · exact ⟨χ, rfl⟩
    rw [eq_star_of_eq_star e]
    exact ⟨χ⁻¹, funext fun u => Circle.coe_inv_eq_conj (χ u)⟩
  | one => exact ⟨1, rfl⟩
  | mul P Q _ _ a b => exact a.elim fun χ a => b.elim fun η b => ⟨χ * η, congr($a * $b)⟩

end GaussianFoundations.HeckeCharacters₂
