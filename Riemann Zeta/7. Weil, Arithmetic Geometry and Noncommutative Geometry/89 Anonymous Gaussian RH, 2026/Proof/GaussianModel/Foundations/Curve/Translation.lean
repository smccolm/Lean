-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Curve.Defs

noncomputable section
namespace GaussianFoundations
open Lin.Sub Equiv Filter Topology
variable {L L' : Lin} {Z : Flow} {ι : Type} [Finite ι]

open Classical in
/-- Construction for translation used in `Curve.tr`. -/
def PartialRankEmbedding.orElse [Ranked L] [Ranked L'] {P : Class L} (φ : PartialRankEmbedding P L') (F : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι) : PartialRankEmbedding P L' where
  toFun X := if P X then φ X else F X
  map_inf h h' := by simp [h, h', P.inf h h']
  map_map f _ h := by simp [h, P.map h]
  map_comap f _ h := by simp [h, P.comap h]
  rk_eq h := by simp [h]

namespace Curve
variable [World L] [Sheaves L] [Places L] (c : Curve L Z) {X Y : L.Sub ι} {u u' z : Z}

theorem sameRanks (u : Z) :
    SameRanks (.id c.C.toClass) (fun p : Perm Site × Z => perm p.1 (c.A p.2)) fun p => perm p.1 (c.A (p.2 * u)) :=
  .of_pi fun n _ K h => c.rk_translate u n _ _ K h

/-- Construction for translation used in `Curve.tr_tr`, `Curve.rk_tr`. -/
@[irreducible] def tr (u : Z) : PartialRankEmbedding c.Alg L := PartialRankEmbedding.orElse (P := c.Alg) (c.sameRanks u).extend fun X => X

private theorem tr_eq (h : c.Alg X) : c.tr u X = (c.sameRanks u).extend X := by unfold tr; exact ite_eq_left h
theorem tr_of_not_alg (h : ¬c.Alg X) : c.tr u X = X := by unfold tr; exact ite_eq_right h

@[simp] theorem tr_const (h : c.C X) : c.tr u X = X := by rw [c.tr_eq (c.alg_of_const h), SameRanks.extend_const _ h]; rfl

private theorem tr_copy (g z) : c.tr u (perm g (c.A z)) = perm g (c.A (z * u)) :=
  (c.tr_eq (by simp [alg_code])).trans ((c.sameRanks u).extend_gen (g, z))

@[simp] theorem tr_code (u z) : c.tr u (c.A z) = c.A (z * u) := by simpa using c.tr_copy (u := u) 1 z

theorem alg_tr (u) (h : c.Alg X) : c.Alg (c.tr u X) :=
  (c.alg_le ((c.tr u).closed_preimage c.closed_alg c.closed_alg) (fun _ _ _ h => by simp [h, c.alg_of_const h]) (by simp [tr_copy, alg_code]) h).2

@[simp] theorem alg_tr_iff : c.Alg (c.tr u X) ↔ c.Alg X := ⟨fun h => by_contra fun n => n (c.tr_of_not_alg n ▸ h), c.alg_tr u⟩

theorem expr_tr (u) (h : c.Expr X) : c.Expr (c.tr u X) :=
  (c.expr_le (P := (c.tr u).preimage c.Expr) (fun _ _ _ h => ⟨c.alg_of_const h, by simp only [c.tr_const h]; exact Class.le_adjoin _ _ h⟩)
    (by simp [tr_copy, expr_copy, alg_code]) h).2

theorem alg_ext [Ranked L'] (φ ψ : PartialRankEmbedding c.Alg L') (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), c.C X → φ X = ψ X)
    (code : ∀ g z, φ (perm g (c.A z)) = ψ (perm g (c.A z))) (h : c.Alg X) : φ X = ψ X :=
  PartialRankEmbedding.ext_span (A := fun p : Perm Site × Z => perm p.1 (c.A p.2)) φ ψ const (fun _ => code _ _) h

@[simp] theorem tr_one (X : L.Sub ι) : c.tr 1 X = X := by
  by_cases h : c.Alg X
  · exact c.alg_ext (c.tr 1) (.id _) (by simp +contextual) (by simp [tr_copy]) h
  · exact c.tr_of_not_alg h

@[simp] theorem tr_tr (u u' : Z) (X : L.Sub ι) : c.tr u' (c.tr u X) = c.tr (u * u') X := by
  by_cases h : c.Alg X
  · exact c.alg_ext ((c.tr u').comp (c.tr u) fun _ _ _ => c.alg_tr u) (c.tr _) (by simp +contextual) (by simp [tr_copy, mul_assoc]) h
  · simp only [c.tr_of_not_alg h]

@[simp] theorem tr_perm (u g) (X : L.Sub ι) : c.tr u (perm g X) = perm g (c.tr u X) := by
  by_cases h : c.Alg X
  · exact c.alg_ext ((c.tr u).comp ((perm g).toPartialRankEmbedding _) (by simp)) ((perm g).compPEmb (c.tr u))
      (fun X m => show c.tr u (perm g X) = _ by simp [m, const_perm]) (fun k z => show c.tr u (perm g _) = _ by simp [← perm_mul, tr_copy]) h
  · rw [c.tr_of_not_alg h, c.tr_of_not_alg (by simpa)]

@[simp] theorem rk_tr (u) (X : L.Sub ι) : rk (c.tr u X) = rk X := by by_cases h : c.Alg X <;> simp [h, tr_of_not_alg]
@[simp] theorem tr_inj : c.tr u X = c.tr u Y ↔ X = Y := ⟨fun h => by simpa using congr(c.tr u⁻¹ $h), congrArg _⟩

theorem on_tr {S} (u) : On S X → On S (c.tr u X) := fun ⟨T, s, n, e⟩ => ⟨T, s, n, fun g h => by rw [← tr_perm, e g h]⟩
@[simp] theorem on_tr_iff {S} : On S (c.tr u X) ↔ On S X := ⟨fun h => by simpa using c.on_tr u⁻¹ h, c.on_tr u⟩

@[fun_prop] theorem continuous_tr (X : L.Sub ι) : Continuous fun u => c.tr u X := by
  by_cases h : c.Alg X
  · simp only [c.tr_eq h]
    exact SameRanks.continuous_extend c.sameRanks (fun p => (perm p.1).continuous.comp (by fun_prop)) h
  · simp only [c.tr_of_not_alg h, continuous_const]

theorem dist_tr (u u' : Z) (X : L.Sub ι) : dist (c.tr u X) (c.tr u' X) = dist (c.tr (u * u'⁻¹) X) X := by
  by_cases h : c.Alg X
  · simpa using ((c.tr u'⁻¹).dist_eq (c.alg_tr u h) (c.alg_tr u' h)).symm
  · simp only [c.tr_of_not_alg h]

@[simp] theorem dist_code_mul (z z' u : Z) : dist (c.A (z * u)) (c.A (z' * u)) = dist (c.A z) (c.A z') := by
  rw [← tr_code, ← tr_code, (c.tr u).dist_eq] <;> simp [alg_code]

theorem rk_code (z) : rk (c.A z) = rk (c.A 1) := by rw [← c.rk_tr z (c.A 1), tr_code, one_mul]

theorem uniformContinuous_tr (X : L.Sub ι) : UniformContinuous fun u => c.tr u X :=
  Metric.uniformContinuous_iff.2 fun ε e => (Metric.continuous_iff.1 (c.continuous_tr X) 1 ε e).imp fun _ h =>
    ⟨h.1, fun u u' d => by rw [dist_tr]; simpa using h.2 (u * u'⁻¹) (by rwa [← dist_mul_right _ _ u', inv_mul_cancel_right, one_mul])⟩

theorem uniformContinuous : UniformContinuous c.A := by simpa using c.uniformContinuous_tr (c.A 1)

theorem dist_tr_const (u) (X : L.Sub ι) (h : c.C Y) : dist (c.tr u X) Y = dist X Y := by
  by_cases a : c.Alg X
  · rw [← (c.tr u).dist_eq a (c.alg_of_const h), c.tr_const h]
  · rw [c.tr_of_not_alg a]

/-- `dist (c.A (Z.real 1)) (c.A 1) / 2`, as used in `Curve.gap_le`, `Curve.gap_pos`. -/
def gap : ℝ := dist (c.A (Z.real 1)) (c.A 1) / 2

theorem gap_pos : 0 < c.gap := half_pos (dist_pos.2 (c.injective.ne fun h => by simpa using congrArg Z.pos h))

theorem gap_le (z) {Q : L.Sub Unit} (h : c.C Q) : c.gap ≤ dist (c.A z) Q := by
  have e u : dist (c.A u) Q = dist (c.A 1) Q := by simpa using c.dist_tr_const u (c.A 1) h
  unfold gap; linarith [dist_triangle_right (c.A (Z.real 1)) (c.A 1) Q, e z, e (Z.real 1)]

theorem gap_le_rk (z) : c.gap ≤ rk (c.A z) := by simpa using c.gap_le z c.C.bot
theorem gap_le_one_sub_rk (z) : c.gap ≤ 1 - rk (c.A z) := by simpa [dist_of_le le_top] using c.gap_le z c.C.top

end Curve
end GaussianFoundations
