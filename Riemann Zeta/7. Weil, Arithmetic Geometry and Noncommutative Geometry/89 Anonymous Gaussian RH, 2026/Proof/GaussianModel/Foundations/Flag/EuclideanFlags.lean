-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.Subquotient

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
open scoped RealInnerProductSpace
variable [CompleteSpace α] {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `∀ ξ η, q (ξ + η) = q ξ + q η`, as used in `Flag.Euclid.add`, `Flag.Additive.zero`. -/
def Additive {G : Type*} [Add G] (q : G → Flag α) : Prop := ∀ ξ η, q (ξ + η) = q ξ + q η

namespace Additive
variable {G : Type*} [AddCommGroup G] {q : G → Flag α} (h : Additive q) (ξ η ζ : G)
include h

theorem zero : q 0 = 0 := by
  have := (q 0).norm_add_sq (q 0); rw [← h, add_zero, pair_self] at this
  exact Flag.norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))

theorem add_neg : q ξ + q (-ξ) = 0 := by rw [← h, add_neg_cancel, h.zero]

theorem pair_neg : pair (q ξ) (q (-η)) = -pair (q ξ) (q η) := by
  have N ξ η : ‖q (ξ + η)‖ ^ 2 = ‖q ξ‖ ^ 2 + 2 * pair (q ξ) (q η) + ‖q η‖ ^ 2 := by rw [h, Flag.norm_add_sq]
  have L ξ η : pair (q ξ) (q η) + pair (q ξ) (q (-η)) ≤ 0 := by simpa only [pair_comm (q ξ)] using pair_add_pair_nonpos (h.add_neg η) (q ξ)
  have a := N (ξ + η) (ξ + -η); have b := N (ξ + η) (-(ξ + -η)); have c := N ξ (-η)
  rw [show ξ + η + (ξ + -η) = ξ + ξ by abel] at a; rw [show ξ + η + -(ξ + -η) = η + η by abel] at b
  rw [norm_opposite (h.add_neg _)] at b c
  linarith [N ξ η, N ξ ξ, N η η, L ξ η, L (ξ + η) (ξ + -η), pair_self (q ξ), pair_self (q η)]

theorem pair_add : pair (q ξ) (q (η + ζ)) = pair (q ξ) (q η) + pair (q ξ) (q ζ) := by
  have a := le_pair_add_right (q ξ) (q η) (q ζ); have b := le_pair_add_right (q ξ) (q (-η)) (q (-ζ))
  rw [← h] at a b; simp only [← neg_add, h.pair_neg] at b; linarith

end Additive

/-- Conditions for euclidean flags with fields `opposite`, `le`. See `Flag.Euclid.eq`. -/
structure Euclid (v : ι → E) (y : ι → Flag α) : Prop where
  opposite (i) : ∃ j, v j = -v i ∧ y i + y j = 0
  le (i j) : ⟪v i, v j⟫ ≤ pair (y i) (y j)

/-- Conditions for euclidean flags with fields `norm`, `le`. See `Flag.Euclid.eq`. -/
structure Fits (v : ι → E) (y : ι → Flag α) (ξ : E) (w : Flag α) : Prop where
  norm : ‖w‖ ^ 2 ≤ ‖ξ‖ ^ 2
  le (i) : ⟪ξ, v i⟫ ≤ pair w (y i)

open Classical in
/-- `if h : ∃ w, Fits v y ξ w then h.choose else 0`, as used in `Flag.Euclid.eq`, `Flag.Euclid.add`. -/
def ofVector (v : ι → E) (y : ι → Flag α) (ξ : E) : Flag α := if h : ∃ w, Fits v y ξ w then h.choose else 0

namespace Euclid
variable {v : ι → E} {y : ι → Flag α} (h : Euclid v y) {ξ η : E} {w z : Flag α} {c : ℝ}
include h

theorem pair_single (f : Fits v y ξ w) (i) : pair w (y i) = ⟪ξ, v i⟫ := by
  obtain ⟨j, e, o⟩ := h.opposite i
  have a := le_pair_add_right w (y i) (y j); have b := f.le j
  rw [o, pair_zero_right] at a; rw [e, inner_neg_right] at b; linarith [f.le i]

theorem fits_step (f : Fits v y ξ w) (hc : 0 ≤ c) (i) : Fits v y (ξ + c • v i) (w + c • y i) := by
  constructor
  · obtain ⟨j, e, o⟩ := h.opposite i
    have := h.le i j; rw [e, pair_opposite o, inner_neg_right, real_inner_self_eq_norm_sq] at this
    rw [Flag.norm_add_sq, norm_add_sq_real, pair_smul_right _ _ hc, h.pair_single f, Flag.norm_smul _ hc, norm_smul_of_nonneg hc, inner_smul_right]
    nlinarith [f.norm, sq_nonneg c]
  · refine fun j => le_trans ?_ (le_pair_add_left ..)
    rw [inner_add_left, real_inner_smul_left, pair_smul_left _ _ hc]; gcongr; exacts [f.le j, h.le i j]

omit h in
theorem span_induction {S : Set ι} (symm : ∀ i ∈ S, ∃ j ∈ S, v j = -v i) {p : E → Prop} (zero : p 0)
    (step : ∀ ξ, ∀ c ≥ (0 : ℝ), ∀ i ∈ S, p ξ → p (ξ + c • v i)) (m : ξ ∈ Submodule.span ℝ (v '' S)) : p ξ := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 m
  suffices ∀ s : Finset ι, (∀ i ∈ s, i ∈ S) → p (∑ i ∈ s, l i • v i) from this _ hl
  intro s; induction s using Finset.cons_induction with
  | empty => exact fun _ => zero
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons, Finset.sum_cons, add_comm]; rintro ⟨hi, hs⟩
    obtain c | c := le_total 0 (l i)
    · exact step _ _ c i hi (ih hs)
    obtain ⟨j, hj, e⟩ := symm i hi
    simpa [e] using step _ _ (neg_nonneg.2 c) j hj (ih hs)

variable (span : Submodule.span ℝ (range v) = ⊤)
include span

theorem exists_fits (f : Fits v y ξ w) (η : E) : ∃ w', Fits v y (ξ + η) w' ∧ ∀ ζ z, Fits v y ζ z → pair z w + ⟪ζ, η⟫ ≤ pair z w' := by
  refine span_induction (v := v) (S := univ) (p := fun η => ∃ w', Fits v y (ξ + η) w' ∧ ∀ ζ z, Fits v y ζ z → pair z w + ⟪ζ, η⟫ ≤ pair z w')
    (fun i _ => (h.opposite i).imp fun _ e => ⟨trivial, e.1⟩) ⟨w, by simpa, by simp⟩ ?_ (by simp [span])
  rintro η c hc i - ⟨w', f', l⟩
  refine ⟨_, add_assoc ξ .. ▸ h.fits_step f' hc i, fun ζ z g => le_trans ?_ (le_pair_add_right ..)⟩
  rw [inner_add_right, inner_smul_right, pair_smul_right _ _ hc, h.pair_single g]; linarith [l ζ z g]

theorem pair_fits (f : Fits v y ξ w) (g : Fits v y η z) : pair w z = ⟪ξ, η⟫ := by
  apply le_antisymm
  · obtain ⟨z', g', l⟩ := h.exists_fits span g (-η)
    obtain rfl : z' = 0 := by simpa using g'.norm
    simpa using l _ _ f
  obtain ⟨z', g', l⟩ := h.exists_fits span (ξ := 0) (w := 0) ⟨by simp, by simp⟩ η
  simp only [zero_add, pair_zero_right] at g' l
  obtain rfl : z = z' := eq_of_le_pair (by linarith [g.norm, g'.norm, l _ _ g, real_inner_self_eq_norm_sq η])
  exact l _ _ f

theorem fits (ξ : E) : Fits v y ξ (ofVector v y ξ) := by
  obtain ⟨w, f, -⟩ := h.exists_fits span (ξ := 0) (w := 0) ⟨by simp, by simp⟩ ξ
  have e : ∃ w, Fits v y ξ w := ⟨w, by simpa using f⟩
  simpa [ofVector, e] using e.choose_spec

theorem pair_eq (ξ η : E) : pair (ofVector v y ξ) (ofVector v y η) = ⟪ξ, η⟫ := h.pair_fits span (h.fits span ξ) (h.fits span η)
theorem norm (ξ : E) : ‖ofVector v y ξ‖ = ‖ξ‖ := by simpa using h.pair_eq span ξ ξ
theorem d2_eq (ξ η : E) : d2 (ofVector v y ξ) (ofVector v y η) = ‖ξ - η‖ := by
  simp [Flag.d2_eq, h.norm span, h.pair_eq span, ← norm_sub_sq_real]

theorem eq (f : Fits v y ξ w) : ofVector v y ξ = w :=
  eq_of_le_pair (by rw [h.pair_fits span (h.fits span ξ) f, h.norm span, real_inner_self_eq_norm_sq]; linarith [f.norm])

theorem single (i) : ofVector v y (v i) = y i :=
  h.eq span (by simpa using h.fits_step (ξ := 0) (w := 0) ⟨by simp, by simp⟩ zero_le_one i)

theorem add : Additive (ofVector v y) := fun ξ η => h.eq span
  ⟨by simp only [Flag.norm_add_sq, h.norm span, h.pair_eq span, norm_add_sq_real, le_rfl],
    fun i => le_trans (by simp only [h.pair_single (h.fits span _), inner_add_left, le_rfl]) (le_pair_add_left ..)⟩

theorem smul (hc : 0 ≤ c) (ξ : E) : ofVector v y (c • ξ) = c • ofVector v y ξ := h.eq span
  ⟨by rw [Flag.norm_smul _ hc, h.norm span, norm_smul_of_nonneg hc],
    fun i => by rw [pair_smul_left _ _ hc, h.pair_single (h.fits span _), real_inner_smul_left]⟩

theorem induction {S : Set ι} (symm : ∀ i ∈ S, ∃ j ∈ S, v j = -v i) {p : Flag α → Prop} (zero : p 0)
    (step : ∀ w, ∀ c ≥ (0 : ℝ), ∀ i ∈ S, p w → p (w + c • y i)) (m : ξ ∈ Submodule.span ℝ (v '' S)) : p (ofVector v y ξ) :=
  span_induction (p := fun ξ => p (ofVector v y ξ)) symm ((h.add span).zero ▸ zero)
    (fun ξ c hc i hi l => by rw [h.add span, h.smul span hc, h.single span]; exact step _ c hc i hi l) m

theorem induction' {p : Flag α → Prop} (zero : p 0) (step : ∀ w, ∀ c ≥ (0 : ℝ), ∀ i, p w → p (w + c • y i)) (ξ : E) : p (ofVector v y ξ) :=
  h.induction span (S := univ) (fun i _ => (h.opposite i).imp fun _ e => ⟨trivial, e.1⟩) zero (fun w c hc i _ => step w c hc i) (by simp [span])

theorem mean (m : ∀ i, (y i).mean = 0) (ξ : E) : (ofVector v y ξ).mean = 0 :=
  h.induction' span (p := fun w => w.mean = 0) mean_zero (fun w c hc i e => by simp [e, mean_smul _ hc, m]) ξ

theorem isIn {P : α → Prop} (hP : IsLat P) (cl : IsClosed {a | P a}) (m : ∀ i, (y i).In P) (ξ : E) : (ofVector v y ξ).In P :=
  h.induction' span (p := fun w => w.In P) hP.zero (fun _ c _ i e => e.add ((m i).smul hP c) hP cl) ξ

theorem map_eq_self {f : Map α α} (hf : f.IsEmb) {S : Set ι} (symm : ∀ i ∈ S, ∃ j ∈ S, v j = -v i) (fix : ∀ i ∈ S, (y i).map f = y i)
    (m : ξ ∈ Submodule.span ℝ (v '' S)) : (ofVector v y ξ).map f = ofVector v y ξ :=
  h.induction span (p := fun w => w.map f = w) symm (by simp) (fun w c _ i hi e => by simp [hf.map_add, e, fix i hi]) m

theorem map_eq {f : Map α α} (hf : f.IsEmb) (T : E →ₗ[ℝ] E) (e : ∀ i, (y i).map f = ofVector v y (T (v i))) (ξ : E) :
    (ofVector v y ξ).map f = ofVector v y (T ξ) :=
  span_induction (v := v) (S := univ) (p := fun ξ => (ofVector v y ξ).map f = ofVector v y (T ξ))
    (fun i _ => (h.opposite i).imp fun _ e => ⟨trivial, e.1⟩) (by simp [(h.add span).zero])
    (fun ξ c hc i _ l => by simp [h.add span _ _, h.smul span hc, h.single span, hf.map_add, l, e]) (by simp [span])

end Euclid

end GaussianFoundations.Flag
