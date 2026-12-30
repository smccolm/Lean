-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.Bubble.Layer

noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub Finset Reduction
open Ideles (Place IsRadius)

section
variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ]

theorem dist_exact (f : Mat ι κ) (X Y : L.Sub ι) : dist (X.map f) (Y.map f) ≤ dist X Y - dist (X ⊓ ker f) (Y ⊓ ker f) := by
  have h := rk_mono (le_inf (map_mono f inf_le_left) (map_mono f (inf_le_right (a := X) (b := Y))))
  have e := rk_exact f (X ⊓ Y)
  rw [inf_inf_distrib_right, rk_inf_eq_dist, rk_inf_eq_dist X Y] at e
  linarith [rk_exact f X, rk_exact f Y, rk_inf_eq_dist (X.map f) (Y.map f)]

theorem rk_le_of_rel {R : L.Sub (ι ⊕ κ)} {X : L.Sub ι} {Y : L.Sub κ} (h : ∀ x ∈ X, ∃ y ∈ Y, R.Rel x y) (i : ∀ x, R.Rel x 0 → x = 0) :
    rk X ≤ rk Y :=
  calc rk X ≤ rk (R.relPreimage Y) := rk_mono fun x m => mem_relPreimage.2 (h x m)
    _ ≤ rk (Y.comap .snd ⊓ R) := rk_map_le ..
    _ = rk ((Y.comap .snd ⊓ R).map .snd) := .symm <| rk_map_eq fun x m z => by
      rw [Mat.pull_app] at z
      ext (j | j); exacts [congrFun (i _ (z ▸ mem_iff_rel.1 m.2)) j, congrFun z j]
    _ ≤ _ := rk_mono (map_le_iff.2 inf_le_left)

end

variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] [Reductions L] {𝓜 : LargeMatrices K L}
  (V : L.Div) (X : Line 𝓜) (ρ : Kˣ) (m α l : ℕ)

/-- `red V (fractions 𝓜 X.pts ρ m α) ⊓ red V (X.obey m l)`, as used in `Theta.Bubble.solutions_inf_ker`, `Theta.Bubble.defect_eq`. -/
def solutions : (Red V).Sub (X.pts × Fin m) := red V (fractions 𝓜 X.pts ρ m α) ⊓ red V (X.obey m l)

/-- Construction for defect used in `Theta.Bubble.defect_eq`, `Theta.Bubble.sum_defect`. -/
def defect : ℝ := rk (solutions V X ρ m α l) - rk (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l)

theorem defect_eq : defect V X ρ m α l = exc (solutions V X ρ m α l) (red V (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l)) := by
  rw [defect, solutions, excess_of_ge₂ ((red V).inf_le ..), Spec.rk_eq]

theorem defect_nonneg : 0 ≤ defect V X ρ m α l := by simp [defect_eq]

variable {V X ρ m α l} {p : Place K} {Δ Δ' r : ℝ} {k : ℕ}

theorem solutions_inf_ker (h : l + k ≤ m) : solutions V X ρ m α l ⊓ ker (X.window h) = solutions V X ρ m α (l + k) := by
  rw [solutions, solutions, ← obey_inf_ker h, (Neutral.keeps neutral_obey V _).inf_ker, inf_assoc]

theorem defect_anti (h : 0 < Δ) (le : Δ ≤ Δ') : defect (Δ' • 𝓜.div p) X ρ m α l ≤ defect (Δ • 𝓜.div p) X ρ m α l := by
  simp only [defect, solutions, rk_inf_red (posDiv_prime 𝓜.toPrimeDivisors p h), rk_inf_red (posDiv_prime 𝓜.toPrimeDivisors p (h.trans_le le))]
  grw [distAt_smul_mono _ _ (𝓜.div_nonneg p) h le]

theorem sum_defect (R : IsRadius X.pts ρ r) (r0 : 0 ≤ r) (t : α ≤ m) (S : Finset (Place K)) (Δ : Place K → ℝ) (h : ∀ p ∈ S, 0 < Δ p) :
    ∑ p ∈ S, Δ p * defect (Δ p • 𝓜.div p) X ρ m α l ≤ Module.finrank ℚ K * r * m ^ 2 * #X.pts := by
  have H := liouville 𝓜.toPrimeDivisors (s := S.map .some) (Δ := (·.elim 0 Δ)) (by simpa using fun p m => (h p m).le)
    (bundle_fractions 𝓜 (α := α) (ρ : K)) (neutral_obey (X := X) (m := m) (l := l)).1
  rw [sum_map, neutral_obey.2, sum_congr rfl (g := fun p => 2 * (Δ p * defect (Δ p • 𝓜.div p) X ρ m α l)) fun p m => ?_, ← mul_sum] at H
  · linarith [ht_fractions 𝓜 R r0 t]
  · rw [defect, solutions, rk_inf_red (posDiv_prime _ _ (h p m))]; simp; ring

theorem defect_radius {ρ' : Kˣ} (h : 0 < Δ) (e : p.valuation K ρ' = p.valuation K ρ) :
    defect (Δ • 𝓜.div p) X ρ m α l ≤ defect (Δ • 𝓜.div p) X ρ' m α l := by
  have o (u : K) : ∀ x ∈ X.obey m l, op 𝓜 (rescale X.pts m u) x ∈ X.obey m l := fun x o => mem_obey.2 fun a => by
    have o := mem_obey.1 o a
    rw [op_rescale]; exact ⟨act_mem (X.off _) _ o.1, fun t lt => by rw [o.2 t lt, map_zero]⟩
  have f (ρ ρ' : Kˣ) : ∀ x ∈ fractions 𝓜 X.pts ρ m α, op 𝓜 (rescale X.pts m (ρ' / ρ : K)) x ∈ fractions 𝓜 X.pts ρ' m α := fun x h => by
    simpa using rescale_mem 𝓜 (ρ' / ρ : K) _ h
  have H (u : K) (e : p.valuation K u = 1) := reduces 𝓜 (p := p) (admissible_rescale (T := X.pts) (m := m) u)
    (fun n a b => by obtain rfl | n := eq_or_ne a b <;> simp [rescale, *]) h
  obtain ⟨u, r⟩ := H (ρ' / ρ) (by simp [e])
  obtain ⟨v, s⟩ := H (ρ' / ρ)⁻¹ (by simp [e])
  have i := s.comp r
  simp only [op_rescale_inv 𝓜 (div_ne_zero ρ'.ne_zero ρ.ne_zero)] at i
  replace i : Function.LeftInverse v u := congrFun (i.unique .id)
  have g := r.rel_iff (rel_plot 𝓜)
  refine sub_le_sub (rk_le_of_rel (fun x m => ⟨u x, ⟨r.mapsTo (f ρ ρ') x m.1, r.mapsTo (o _) x m.2⟩, (g ..).2 rfl⟩)
    fun x z => i.injective (((g ..).1 z).trans ((g ..).1 .zero).symm)) <|
    rk_le_of_rel (fun x m => ⟨_, ⟨f ρ' ρ x m.1, o _ x m.2⟩, (rel_plot ..).2 rfl⟩) fun x z => ?_
  rw [← op_rescale_inv 𝓜 (div_ne_zero ρ.ne_zero ρ'.ne_zero) x, (rel_plot ..).1 z, map_zero]

theorem dist_layer [Lines 𝓜] {q i : ℕ} (f : Fits X l k q) (h : l + k ≤ m) (t : i + q ≤ m) :
    dist ((solutions V X ρ m (i + q) l).map (X.window h)) (pi fun a : X.unmarkedPoints => (red V (X.value m a i)).pow (Fin k)) ≤
      defect V X ρ m (i + q) l + defect V X ρ m (i + q) (l + k) + k * ∑ a ∈ X.unmarkedPoints, gap X m k a i := by
  let S := fractions 𝓜 X.pts ρ m (i + q) ⊓ X.obey m l
  refine (dist_triangle _ (red V (S.map (X.window h))) _).trans (add_le_add ?_ ?_)
  · have e := rk_exact (X.window h) S
    have e' := rk_exact (X.window h) (solutions V X ρ m (i + q) l)
    rw [inf_assoc, obey_inf_ker] at e
    rw [solutions_inf_ker] at e'
    rw [dist_eq_two_mul_excess, Spec.rk_eq]
    grw [← (red V).map_le, excess_map_le₃, ← defect_eq]
    unfold defect; linarith
  · have d := (red V).dist_le (S.map (X.window h)) (pi fun a : X.unmarkedPoints => (X.value m a i).pow (Fin k))
    grw [dist_comm (S.map _), dist_of_le (f.le_layer ρ h t), rk_mono (f.layer_le ρ h t)] at d
    rw [← sum_coe_sort]
    simpa only [Lax.map_pi, Lax.map_pow, rk_pi, rk_pow, gap, mul_sum, mul_sub, sum_sub_distrib, Nat.card_fin] using d

end GaussianFoundations.Theta.Bubble
