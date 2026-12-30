-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.Bubble.Defect
import GaussianModel.Foundations.Theta.Bubble.Multipole

noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub Finset
open Ideles (Place pnorm IsRadius)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} (X : Line 𝓜) (p : Place K) (θ : ℤ)

/-- `X.pts.image (X.bubble p θ)`, as used in `Theta.Bubble.parts`, `Theta.Bubble.sum_card`. -/
def bubbles : Finset (Line 𝓜) := X.pts.image (X.bubble p θ)

section
variable {X p θ} (B : bubbles X p θ) {a : K}

theorem exists_centre : ∃ z ∈ X.pts, X.bubble p θ z = B := Finset.mem_image.1 B.2

theorem mem_bubble : a ∈ B.1.pts ↔ a ∈ X.pts ∧ X.bubble p θ a = B := by
  refine ⟨fun h => ?_, fun h => by simp [← h.2, Line.bubble, h.1]⟩
  obtain ⟨z, -, e⟩ := exists_centre B
  simp only [← e, Line.bubble, Line.restrict_pts, mem_filter] at h ⊢
  refine ⟨h.1, congrArg _ (funext fun b => propext ⟨fun l => ?_, fun l => ?_⟩)⟩
  exacts [by simpa using Valuation.map_add_le _ l h.2, by simpa using Valuation.map_sub_le _ l h.2]

theorem nonempty_bubble : B.1.pts.Nonempty := (exists_centre B).imp fun _ => (mem_bubble B).2

theorem mark_bubble (h : a ∈ B.1.pts) : B.1.mark a = X.mark a := by simp [← ((mem_bubble B).1 h).2, Line.bubble]

theorem mem_indexSet_bubble : a ∈ B.1.unmarkedPoints ↔ a ∈ X.unmarkedPoints ∧ X.bubble p θ a = B := by
  rw [Line.mem_unmarkedPoints, Line.mem_unmarkedPoints, and_right_comm, ← mem_bubble]; exact and_congr_right fun h => by rw [mark_bubble B h]

end

theorem parts : Parts X.pts fun B : bubbles X p θ => B.1.pts :=
  ⟨fun B _ h => ((mem_bubble B).1 h).1, fun _ h => ⟨⟨_, mem_image_of_mem _ h⟩, (mem_bubble _).2 ⟨h, rfl⟩,
    fun B h => Subtype.ext ((mem_bubble B).1 h).2.symm⟩⟩

theorem parts_indexSet : Parts X.unmarkedPoints fun B : bubbles X p θ => B.1.unmarkedPoints :=
  ⟨fun B _ h => ((mem_indexSet_bubble B).1 h).1, fun _ h => ⟨⟨_, mem_image_of_mem _ (X.unmarkedPoints_subset h)⟩, (mem_indexSet_bubble _).2 ⟨h, rfl⟩,
    fun B h => Subtype.ext ((mem_indexSet_bubble B).1 h).2.symm⟩⟩

theorem sum_card : ∑ B : bubbles X p θ, (#B.1.pts : ℝ) = #X.pts := by simpa using ((parts X p θ).sum 1).symm

theorem sum_bubble (f : Line 𝓜 → ℝ) : ∑ a ∈ X.pts, f (X.bubble p θ a) / #(X.bubble p θ a).pts = ∑ B : bubbles X p θ, f B := by
  refine ((parts X p θ).sum _).trans (sum_congr rfl fun B _ => ?_)
  have := nonempty_bubble B
  rw [sum_congr rfl fun a h => by rw [((mem_bubble B).1 h).2], sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

/-- Construction for comparison used in `Theta.Bubble.defects_le`, `Theta.Bubble.abs_defect_sub`. -/
def loss (m α l : ℕ) : ℝ :=
  ∑ B : bubbles X p θ, rk (B.1.sections m (α * #B.1.pts - l * #B.1.unmarkedPoints)) - rk (X.sections m (α * #X.pts - l * #X.unmarkedPoints))

variable [Reductions L] (V : L.Div) (ρ : Kˣ) (m α l : ℕ)

/-- Construction for comparison used in `Theta.Bubble.far_le`, `Theta.Bubble.dist_le_far`. -/
def far : ℝ := dist (solutions V X ρ m α l) ((parts X p θ).glue fun B => solutions V B.1 ρ m α l)

/-- Construction for comparison used in `Theta.Bubble.defects_le`, `Theta.Bubble.defects_nonneg`. -/
def defects : ℝ := defect V X ρ m α l + ∑ B : bubbles X p θ, defect V B.1 ρ m α l

theorem defects_nonneg : 0 ≤ defects X p θ V ρ m α l := add_nonneg (defect_nonneg ..) (sum_nonneg fun _ _ => defect_nonneg ..)

variable {m l} {k : ℕ}

theorem dist_le_far (h : l + k ≤ m) : dist ((solutions V X ρ m α l).map (X.window h))
    ((parts_indexSet X p θ).glue fun B => (solutions V B.1 ρ m α l).map (B.1.window h)) ≤ far X p θ V ρ m α l - far X p θ V ρ m α (l + k) := by
  convert dist_exact (X.window h) _ ((parts X p θ).glue fun B => solutions V B.1 ρ m α l) using 2
  · exact .symm (Parts.map_glue _ _ _ _ _ fun _ _ => rfl)
  · rfl
  · simp only [far, ← solutions_inf_ker h, Parts.glue_inf]; congr 2; ext x
    simpa [Line.window, Parts.glue, funext_iff] using ((parts_indexSet X p θ).mem_glue (fun _ => ⊥) (x := (X.window h).app x)).symm

theorem sum_dist_value [Lines 𝓜] (h : l + k ≤ m) (k0 : 0 < k) (ne : X.pts.Nonempty) (s : ∀ B : bubbles X p θ, l * |B.1.share - X.share| ≤ k) :
    k * ∑ i ∈ range m, ∑ a ∈ X.unmarkedPoints, dist (red V (X.value m a i)) (red V ((X.bubble p θ a).value m a i)) ≤
      ∑ α ∈ range m, (far X p θ V ρ m α l - far X p θ V ρ m α (l + k) + (defects X p θ V ρ m α l + defects X p θ V ρ m α (l + k))) +
        k * (#X.pts * (10 * k)) := by
  obtain ⟨q, f⟩ := exists_fits X l k0
  have fB B := f _ (nonempty_bubble B) (s B)
  specialize f X ne (by simp)
  have P := parts_indexSet X p θ
  have g : ∑ i ∈ range m, ∑ a ∈ X.unmarkedPoints, (gap X m k a i + gap (X.bubble p θ a) m k a i) ≤ #X.pts * (10 * k) := by
    rw [sum_comm]; grw [← X.unmarkedPoints_subset, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun a _ => by grw [sum_add_distrib, sum_gap, sum_gap]; linarith
  grw [← g, ← sum_shift (fun α => add_nonneg (dist_nonneg.trans (dist_le_far X p θ V ρ α h))
    (add_nonneg (defects_nonneg X p θ V ρ m α l) (defects_nonneg X p θ V ρ m α (l + k)))) m q]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs with t; swap
  · rw [zero_add]; gcongr with a r
    let B : bubbles X p θ := ⟨_, mem_image_of_mem _ (X.unmarkedPoints_subset r)⟩
    rw [f.gap_eq h (not_lt.1 t) r, (fB B).gap_eq h (not_lt.1 t) ((mem_indexSet_bubble B).2 ⟨r, rfl⟩)]
    exact ((red V).dist_le ..).trans (dist_triangle_right ..)
  have d := dist_layer (V := V) (ρ := ρ) f h t.le
  have d' := (P.dist_glue _ _).trans_le (sum_le_sum fun B _ => dist_layer (V := V) (ρ := ρ) (fB B) h t.le)
  rw [dist_comm] at d
  rw [P.glue_pi (fun B a => (red V (B.1.value m a i)).pow (Fin k)) (fun a => (red V ((X.bubble p θ a).value m a i)).pow (Fin k))
    fun B a h => by rw [((mem_indexSet_bubble B).1 h).2]] at d'
  have D := (dist_triangle4 ..).trans (add_le_add_three d (dist_le_far X p θ V ρ _ h) d')
  have e : ∑ a ∈ X.unmarkedPoints, gap (X.bubble p θ a) m k a i = ∑ B : bubbles X p θ, ∑ a ∈ B.1.unmarkedPoints, gap B.1 m k a i :=
    (P.sum _).trans <| sum_congr rfl fun B _ => sum_congr rfl fun a h => by rw [((mem_indexSet_bubble B).1 h).2]
  simp only [dist_pi, dist_pow, sum_add_distrib, ← mul_sum, Nat.card_fin] at D
  rw [sum_add_distrib, e, defects, defects, ← sum_coe_sort]; linarith

variable {X p θ ρ α} {r s h h' : ℝ} (R : IsRadius X.pts ρ r) (H : X.Bubbling ρ p θ m s h) (t : α ≤ m)
include H

omit [Reductions L] in
theorem depth_pos : 0 < h * m * s * Real.log (pnorm p) := mul_pos (one_pos.trans_le H.one_le) (log_pnorm_pos p)

omit [Reductions L] in
theorem bubbling_mono (l : h ≤ h') : X.Bubbling ρ p θ m s h' := by
  have := H.s_pos; have := H.h_pos; have := log_pnorm_pos p
  exact ⟨‹_›, H.h_pos.trans_le l, H.one_le.trans (by gcongr), H.valuation_le, H.le_card, fun a m => (H.radius a m).imp fun _ =>
    .imp_right fun R a ha b hb n => (R a ha b hb n).imp_right fun H w => (H w).trans (by gcongr)⟩

include t
variable (l)

theorem sum_defect_bubble :
    ∑ B : bubbles X p θ, defect ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) B.1 ρ m α l ≤ Module.finrank ℚ K * h * m * #X.pts := by
  rw [← sum_card X p θ, mul_sum]
  refine sum_le_sum fun B _ => ?_
  obtain ⟨a, ha, e⟩ := exists_centre B
  obtain ⟨ρ', v, R⟩ := e ▸ H.radius a ha
  have := H.s_pos
  have := sum_defect (l := l) R (by positivity) t {p} _ fun _ _ => depth_pos H
  rw [sum_singleton] at this
  exact (defect_radius (depth_pos H) v).trans (le_of_mul_le_mul_left (by linarith) (depth_pos H))

include R

theorem far_le : far X p θ ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) ρ m α l ≤ 4 * h * m * #X.pts := by
  have o : X.obey m l = (parts X p θ).glue fun B => B.1.obey m l := by
    ext x
    simp only [Parts.mem_glue, mem_obey, (parts X p θ).bijective.2.forall, Sigma.forall, mark_bubble _ (Subtype.prop _)]
  have c := card_nsmul_le_sum univ (fun B : bubbles X p θ => (#B.1.pts : ℝ)) s fun B _ => let ⟨a, m, e⟩ := exists_centre B; e ▸ H.le_card a m
  simp only [far, solutions, Parts.glue_inf, ← Parts.lax_glue, ← o]
  refine (dist_inf_inf ..).trans ?_
  have := H.h_pos
  grw [dist_fractions 𝓜 (parts X p θ) H.valuation_le (fun B => (exists_centre B).imp fun z e a m => by simp [← e.2, Line.bubble, m]) R t (depth_pos H)
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (log_pnorm_pos p).le), Nat.ceil_le_two_mul (by linarith [H.one_le]), ← sum_card X p θ, ← c]
  simp; linarith

variable [Lines 𝓜]

theorem abs_defect_sub (hl : l ≤ m) : |defect ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) X ρ m α l - loss X p θ m α l| ≤
    (Module.finrank ℚ K + 4) * h * m * #X.pts := by
  have f := (abs_rk_sub_le ..).trans (far_le l R H t)
  have b := sum_defect_bubble l H t
  have n := sum_nonneg (s := univ) fun (B : bubbles X p θ) _ => defect_nonneg ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) B.1 ρ m α l
  simp only [Parts.rk_glue, defect, Lines.rk_fractions _ ρ.ne_zero t hl, sum_sub_distrib, loss, abs_le] at f b n ⊢
  constructor <;> linarith

theorem defects_le (hl : l ≤ m) (le : h ≤ h') : defects X p θ ((h' * m * s * Real.log (pnorm p)) • 𝓜.div p) ρ m α l ≤
    loss X p θ m α l + (2 * Module.finrank ℚ K + 4) * h * m * #X.pts := by
  have := H.s_pos
  have a (X : Line 𝓜) := defect_anti (X := X) (ρ := ρ) (m := m) (α := α) (l := l) (p := p) (Δ' := h' * m * s * Real.log (pnorm p)) (depth_pos H) (by gcongr)
  refine (add_le_add (a X) (sum_le_sum fun B _ => a B.1)).trans ?_
  linarith [sum_defect_bubble l H t, (abs_le.1 (abs_defect_sub l R H t hl)).2]

end GaussianFoundations.Theta.Bubble
