-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.LimitFunction

noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Function Metric GaussianFoundations.Flow
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {ℓ : ℝ → ℝ → ℝ → ℝ} {ψ φ' φ ω χ' χ : Z → ℝ} {a b ε : ℝ} {σ θ : Z}

variable (Z) in
/-- Construction for limit formula used in `Boxes.sides_preserving`. -/
def sides : Z × Z ≃ₜ Z × Z :=
  { toFun p := (p.2, p.1 * p.2), invFun p := (p.2 * p.1⁻¹, p.1), left_inv _ := by simp, right_inv _ := by simp }

theorem sides_preserving : MeasurePreserving (sides Z) := measurePreserving_prod_mul_swap_right ..

theorem integrable_sides (h' : Integrable φ') (h : Integrable φ) : Integrable fun p : Z × Z => φ' p.2 * φ (p.1 * p.2) :=
  (sides_preserving.integrable_comp_emb (sides Z).measurableEmbedding).2 (h'.mul_prod h)

theorem integral_sides (φ' φ : Z → ℝ) : ∫ p : Z × Z, φ' p.2 * φ (p.1 * p.2) = (∫ σ, φ' σ) * ∫ σ, φ σ :=
  (sides_preserving.integral_comp (sides Z).measurableEmbedding fun p => φ' p.1 * φ p.2).trans (integral_prod_mul ..)

/-- Construction for limit formula used in `Boxes.Rules.small`, `Boxes.Rules.formula`. -/
def integrand (ℓ : ℝ → ℝ → ℝ → ℝ) (ψ φ' φ : Z → ℝ) (p : Z × Z) : ℝ := Z.exp p.1 * ℓ (ψ p.1) ((Z.exp p.1)⁻¹ * φ' p.2) (φ (p.1 * p.2))

namespace IsForm
variable (F : IsForm ℓ)
include F

theorem integrable (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) : Integrable (integrand ℓ ψ φ' φ) := by
  have e : AEStronglyMeasurable fun p : Z × Z => Z.exp p.1 := by fun_prop
  refine (integrable_sides p'.2 p.2).mono' (e.mul (F.continuous.comp_aestronglyMeasurable (h.2.1.comp_fst.prodMk ((e.inv₀.mul p'.2.1.comp_snd).prodMk
    (p.2.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul ..)))))) (.of_forall fun ⟨σ, θ⟩ => ?_)
  have e := Z.exp_pos σ
  have a := mul_nonneg (inv_pos.2 e).le (p'.1 θ)
  grw [integrand, Real.norm_of_nonneg (mul_nonneg e.le (F.nonneg (h.1 _) a (p.1 _))), F.le (h.1 _) a (p.1 _)]
  apply le_of_eq; field_simp

theorem abs_integral_sub_le (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) (k : IsProfile ω) (q' : IsProfile χ') (q : IsProfile χ) :
    |(∫ p, integrand ℓ ψ φ' φ p) - ∫ p, integrand ℓ ω χ' χ p| ≤
      2 * (Z.dist₁ ψ ω * ∫ σ, φ' σ) + Z.dist₁ φ' χ' * (∫ σ, φ σ) + (∫ σ, χ' σ) * Z.dist₁ φ χ := by
  have i : Integrable fun p : Z × Z => 2 * (|ψ p.1 - ω p.1| * φ' p.2) := ((h.2.sub k.2).abs.mul_prod p'.2).const_mul 2
  have j := integrable_sides (φ' := fun σ => |φ' σ - χ' σ|) (p'.2.sub q'.2).abs p.2
  have l := integrable_sides (φ := fun σ => |φ σ - χ σ|) q'.2 (p.2.sub q.2).abs
  rw [← integral_sub (F.integrable h p' p) (F.integrable k q' q), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((i.add j).add l) (.of_forall fun ⟨σ, θ⟩ => ?_)).trans_eq ?_
  · have e := Z.exp_pos σ
    have e' := (inv_pos.2 e).le
    simp only [integrand, Pi.add_apply]
    grw [← mul_sub, Real.norm_eq_abs, abs_mul, F.abs_sub_le (h.1 _) (mul_nonneg e' (p'.1 _)) (p.1 _) (k.1 _) (mul_nonneg e' (q'.1 _)) (q.1 _),
      ← mul_sub, abs_mul, abs_inv, abs_of_pos e]
    apply le_of_eq; field_simp
  · rw [integral_add' (i.add j) l, integral_add' i j, integral_sides (fun σ => |φ' σ - χ' σ|), integral_sides _ fun σ => |φ σ - χ σ|, integral_const_mul,
      Measure.volume_eq_prod, integral_prod_mul fun σ => |ψ σ - ω σ|]; rfl

end IsForm

theorem Bounds.abs_sub_le (R : Bounds Λ) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) (k : IsProfile ω) (q' : IsProfile χ') (q : IsProfile χ) :
    |Λ ψ φ' φ - Λ ω χ' χ| ≤ Z.dist₁ ψ ω * (∫ σ, φ' σ) + Z.dist₁ φ' χ' * (∫ σ, φ σ) + (∫ σ, χ' σ) * Z.dist₁ φ χ := by
  refine (dist_triangle4 _ (Λ ω φ' φ) (Λ ω χ' φ) _).trans (add_le_add_three ?_ ?_ ?_) <;> rw [Real.dist_eq, abs_sub_le_iff]
  · exact ⟨by linarith [R.lipschitz h k p' p], by rw [dist₁_comm]; linarith [R.lipschitz k h p' p]⟩
  · have M {f g} (a : IsProfile f) (b : IsProfile g) (l : f ≤ g) := R.mono k a p b p l le_rfl
    rw [dist₁_eq p'.2 q'.2]
    constructor <;> linarith [(M (p'.inf q') (p'.sup q') inf_le_sup).2, (M (p'.inf q') p' inf_le_left).1, (M (p'.inf q') q' inf_le_right).1,
      (M p' (p'.sup q') le_sup_left).1, (M q' (p'.sup q') le_sup_right).1]
  · have M {f g} (a : IsProfile f) (b : IsProfile g) (l : f ≤ g) := R.mono k q' a q' b le_rfl l
    rw [dist₁_eq p.2 q.2]
    constructor <;> linarith [(M (p.inf q) (p.sup q) inf_le_sup).2, (M (p.inf q) p inf_le_left).1, (M (p.inf q) q inf_le_right).1,
      (M p (p.sup q) le_sup_left).1, (M q (p.sup q) le_sup_right).1]

theorem exists_dense (Z : Flow) : ∃ g : ℕ → Z → ℝ, (∀ n, IsProfile (g n)) ∧ ∀ f, IsProfile f → ∀ ε > 0, ∃ n, Z.dist₁ f (g n) < ε := by
  let T := {f : Z → ℝ // IsProfile f}
  let _ : TopologicalSpace T := .induced (fun f => f.2.2.toL1) inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology T := TopologicalSpace.secondCountableTopology_induced _ _ fun f : T => f.2.2.toL1
  have : Nonempty T := ⟨⟨0, .zero⟩⟩
  obtain ⟨g, d⟩ := TopologicalSpace.exists_dense_seq T
  refine ⟨fun n => g n, fun n => (g n).2, fun f h ε hε => (d.exists_mem_open (isOpen_induced (isOpen_ball (x := h.2.toL1) (ε := ε)))
    ⟨⟨f, h⟩, mem_ball_self hε⟩).imp fun n => lt_of_eq_of_lt (b := dist (g n).2.2.toL1 h.2.toL1) ?_⟩
  rw [dist_eq_norm', ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl

theorem Bounds.eventually {α : Type*} {l : Filter α} [CountableInterFilter l] {Λ : α → (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} (B : ∀ᶠ y in l, Bounds (Λ y))
    (H : ∀ ψ φ' φ, IsProfile ψ → IsProfile φ' → IsProfile φ → ∃ r, ∀ᶠ y in l, Λ y ψ φ' φ = r) :
    ∃ s ∈ l, ∀ y ∈ s, ∀ y' ∈ s, ∀ ψ φ' φ, IsProfile ψ → IsProfile φ' → IsProfile φ → Λ y' ψ φ' φ = Λ y ψ φ' φ := by
  obtain ⟨g, P, d⟩ := exists_dense Z
  choose r H using fun n : ℕ × ℕ × ℕ => H _ _ _ (P n.1) (P n.2.1) (P n.2.2)
  refine ⟨_, B.and (eventually_countable_forall.2 H), fun y ⟨B, e⟩ y' ⟨B', e'⟩ ψ φ' φ h p' p => eq_of_forall_dist_le fun ε hε => ?_⟩
  obtain ⟨η, hη, s⟩ := (eventually_lt (f := fun η => η * (∫ σ, φ' σ) + η * (∫ σ, φ σ) + ((∫ σ, φ' σ) + η) * η) (by fun_prop) (x := ε / 2) (by simpa)).exists
  obtain ⟨i, di⟩ := d _ h η hη
  obtain ⟨j, dj⟩ := d _ p' η hη
  obtain ⟨k, dk⟩ := d _ p η hη
  have near {y} (B : Bounds (Λ y)) : dist (Λ y ψ φ' φ) (Λ y (g i) (g j) (g k)) ≤ ε / 2 := by
    have := p'.integral_nonneg
    have := p.integral_nonneg
    refine (B.abs_sub_le h p' p (P i) (P j) (P k)).trans (le_trans ?_ s.le)
    gcongr
    exacts [dist₁_nonneg, by linarith [abs_le.1 (Flow.abs_integral_sub_le p'.2 (P j).2)]]
  have a := near B'
  rw [(e' (i, j, k)).trans (e (i, j, k)).symm] at a
  exact (dist_triangle_right ..).trans ((add_le_add a (near B)).trans (by simp))

namespace Rules
variable (R : Rules Λ)
include R

theorem small (h : IsProfile ψ) (p' : ∀ A, Piece A → IsProfile (A.indicator φ')) (p : ∀ A, Piece A → IsProfile (A.indicator φ))
    (c : ContinuousAt ψ σ) (c' : ContinuousAt φ' θ) (c'' : ContinuousAt φ (σ * θ)) (hε : 0 < ε) :
    ∃ r > 0, ∀ A B, Piece A → Piece B → A ⊆ ball θ r → B ⊆ ball (σ * θ) r →
      |Λ ψ (A.indicator φ') (B.indicator φ) - integrand (ell Λ) ψ φ' φ (σ, θ) * (volume.real A * volume.real B)| ≤ ε * (volume.real A * volume.real B) := by
  let G η := Z.exp σ * ell Λ (max (ψ σ - η) 0) ((Z.exp σ)⁻¹ * max (φ' θ + η) 0) (max (φ (σ * θ) + η) 0)
  let E η := err |η| * (max (φ' θ + η) 0 * max (φ (σ * θ) + η) 0)
  have cG : Continuous G := continuous_const.mul (R.isForm.comp (by fun_prop) (by fun_prop) (by fun_prop))
  have n {f : Z → ℝ} (p : ∀ A, Piece A → IsProfile (A.indicator f)) x : 0 ≤ f x := by simpa using (p _ (.ball x 1)).1 x
  rw [show integrand (ell Λ) ψ φ' φ (σ, θ) = G 0 by simp [G, integrand, h.1, n p, n p']]
  obtain ⟨η, ⟨hη, u⟩, -, l⟩ := ((eventually_lt (f := fun η => G η + E η - G 0) (by fun_prop) (x := ε) (by simpa [E])).and
    (eventually_lt (f := fun η => G 0 - G (-η) + E (-η)) (by fun_prop) (x := ε) (by simpa [E]))).exists
  obtain ⟨r₁, _, d₁⟩ := Metric.continuousAt_iff.1 c η hη
  obtain ⟨r₂, _, d₂⟩ := Metric.continuousAt_iff.1 c' η hη
  obtain ⟨r₃, _, d₃⟩ := Metric.continuousAt_iff.1 c'' η hη
  refine ⟨min (min η (r₁ / 4)) (min r₂ r₃), by positivity, fun A B hA hB sA sB => ?_⟩
  simp only [subset_def, mem_ball, lt_min_iff] at sA sB
  have sq {f : Z → ℝ} {A : Set Z} {a} (n : ∀ x, 0 ≤ f x) (d : ∀ x ∈ A, dist (f x) a < η) :
      ind A (max (a + -η) 0) ≤ A.indicator f ∧ A.indicator f ≤ ind A (max (a + η) 0) :=
    ⟨fun x => indicator_le_indicator' fun m => max_le (by linarith [(abs_lt.1 (d x m)).1]) (n x),
      fun x => indicator_le_indicator' fun m => le_max_of_le_left (by linarith [(abs_lt.1 (d x m)).2])⟩
  have a := sq (n p') fun x m => d₂ (sA x m).2.1
  have b := sq (n p) fun x m => d₃ (sB x m).2.2
  have z (x : ℝ) := le_max_right x 0
  have C t := R.compare_flat (z (ψ σ - t)) (z (φ' θ + t)) (z (φ (σ * θ) + t)) hA hB h (isClosed_closedBall (x := σ) (ε := r₁ / 2)) fun x m y m' => by
    have := Z.dist_mul_mul_le y x⁻¹ (σ * θ) θ⁻¹
    rw [mul_inv_cancel_right, dist_inv_inv] at this
    exact this.trans (by linarith [(sA x m).1.2, (sB y m').1.2])
  have D t := abs_le.1 (R.flat_ell (z (ψ σ - t)) (z (φ' θ + t)) (z (φ (σ * θ) + t)) hA hB hη (fun x m => (sA x m).1.1) fun x m => (sB x m).1.1)
  have d x (m : x ∈ closedBall σ (r₁ / 2)) := abs_lt.1 (d₁ (x := x) (lt_of_le_of_lt m (by linarith)))
  have U := (R.mono h (p' A hA) (p B hB) (hA.ind (z _)) (hB.ind (z _)) a.2 b.2).1.trans ((C η).1 fun x m => max_le (by linarith [d x m]) (h.1 x))
  have L := ((C (-η)).2 fun x m => le_max_of_le_left (by linarith [d x m])).trans (R.mono h (hA.ind (z _)) (hB.ind (z _)) (p' A hA) (p B hB) a.1 b.1).1
  have v : 0 ≤ volume.real A * volume.real B := by positivity
  have u := mul_le_mul_of_nonneg_right u.le v
  have l := mul_le_mul_of_nonneg_right l.le v
  generalize G 0 = g at *
  simp only [G, E, abs_neg, abs_of_pos hη] at u l
  exact abs_le.2 ⟨by linarith [(D (-η)).1], by linarith [(D η).2]⟩

theorem tendsto_small (h : IsProfile ψ) (c : ContinuousAt ψ σ) (θ : Z) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun r => Λ ψ (ind (ball θ r) a) (ind (ball (σ * θ) r) b) / (volume.real (ball θ r) * volume.real (ball (σ * θ) r))) (𝓝[>] 0)
      (𝓝 (Z.exp σ * ell Λ (ψ σ) ((Z.exp σ)⁻¹ * a) b)) := by
  refine nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨r, hr, H⟩ := R.small (θ := θ) h (fun A h => h.ind ha) (fun A h => h.ind hb) c continuousAt_const continuousAt_const hε
  filter_upwards [Ioc_mem_nhdsGT hr] with s hs
  have v (x : Z) : 0 < volume.real (ball x s) := ENNReal.toReal_pos (measure_ball_pos _ x hs.1).ne' (Piece.ball x s).finite
  have v := mul_pos (v θ) (v (σ * θ))
  rw [mem_closedBall, Real.dist_eq, div_sub' v.ne', abs_div, abs_of_pos v, div_le_iff₀ v, mul_comm (_ * _)]
  exact H _ _ (.ball ..) (.ball ..) (ball_subset_ball hs.2) (ball_subset_ball hs.2)

theorem formula_of_continuous (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) (c : Continuous ψ) (c' : Continuous φ') (c'' : Continuous φ) :
    Λ ψ φ' φ = ∫ p, integrand (ell Λ) ψ φ' φ p := by
  let F p := integrand (ell Λ) ψ φ' φ ((sides Z).symm p)
  have cF : Continuous F := Continuous.mul (by fun_prop) (R.isForm.comp (by fun_prop) (by simp only [← Z.exp_inv]; fun_prop) (by fun_prop))
  have i {A B} (a : Piece A) (b : Piece B) : IntegrableOn F (A ×ˢ B) :=
    (cF.continuousOn.integrableOn_compact (a.2.prod b.2).isCompact_closure).mono_set subset_closure
  have add {f g : Z → ℝ} {A B} (p : IsProfile f) (q : IsProfile g) (a : Piece A) (b : Piece B) (d : Disjoint A B) :=
    R.add h (p.indicator a.1) (p.indicator b.1) q (d.mono support_indicator_subset support_indicator_subset)
  have := eq_zero_of_density (D := fun A B => Λ ψ (A.indicator φ') (B.indicator φ) - ∫ p in A ×ˢ B, F p)
    (fun A A' B a a' b d => by
      rw [union_prod, setIntegral_union (by simp [d]) (a'.1.prod b.1) (i a b) (i a' b), indicator_union_of_disjoint d, ← Pi.add_def,
        (add p' (p.indicator b.1) a a' d).1]; ring)
    (fun A B B' a b b' d => by
      rw [prod_union, setIntegral_union (by simp [d]) (a.1.prod b'.1) (i a b) (i a b'), indicator_union_of_disjoint d, ← Pi.add_def,
        (add p (p'.indicator a.1) b b' d).2]; ring)
    (fun ε hε x => by
      obtain ⟨⟨σ, θ⟩, rfl⟩ := (sides Z).surjective x
      obtain ⟨r, _, H⟩ := R.small (σ := σ) (θ := θ) h (fun _ a => p'.indicator a.1) (fun _ a => p.indicator a.1)
        c.continuousAt c'.continuousAt c''.continuousAt (half_pos hε)
      obtain ⟨r', _, H'⟩ := Metric.continuous_iff.1 cF (sides Z (σ, θ)) _ (half_pos hε)
      refine ⟨min r r', by positivity, fun A B a b s t => ?_⟩
      simp only [subset_def, mem_ball, lt_min_iff] at s t
      have H := H A B a b (fun x m => (s x m).1) fun x m => (t x m).1
      have v : volume (A ×ˢ B) < ⊤ := (a.2.prod b.2).measure_lt_top
      have := norm_setIntegral_le_of_norm_le_const (f := fun x => F x - F (sides Z (σ, θ))) v fun x m => (H' x (max_lt (s _ m.1).2 (t _ m.2).2)).le
      rw [integral_sub (i a b) (integrableOn_const v.ne), setIntegral_const, show volume.real (A ×ˢ B) = _ from measureReal_prod_prod ..,
        show F (sides Z (σ, θ)) = integrand (ell Λ) ψ φ' φ (σ, θ) by simp [F], smul_eq_mul, Real.norm_eq_abs] at this
      rw [abs_le] at H this ⊢; constructor <;> linarith) p'.3 p.3
  simp only [indicator_eq_self.2 (subset_tsupport _), sub_eq_zero] at this
  rw [this, setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => ?_, ← sides_preserving.integral_comp (sides Z).measurableEmbedding]
  · simp [F]
  obtain ⟨⟨σ, θ⟩, rfl⟩ := (sides Z).surjective x
  have a := mul_nonneg (inv_pos.2 (Z.exp_pos σ)).le (p'.1 θ)
  simp only [F, Homeomorph.symm_apply_apply]
  refine mul_eq_zero_of_right _ (((R.isForm.le (h.1 _) a (p.1 _)).trans ?_).antisymm (R.isForm.nonneg (h.1 _) a (p.1 _)))
  obtain n | n : θ ∉ tsupport φ' ∨ σ * θ ∉ tsupport φ := not_and_or.1 n
  all_goals simp [image_eq_zero_of_notMem_tsupport n]

theorem formula (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) : Λ ψ φ' φ = ∫ p, integrand (ell Λ) ψ φ' φ p := by
  have seq {f : Z → ℝ} (h : IsProfile f) : ∃ g : ℕ → Z → ℝ, (∀ n, IsProfile (g n)) ∧ (∀ n, Continuous (g n)) ∧
      Tendsto (fun n => Z.dist₁ f (g n)) atTop (𝓝 0) := by
    choose g p c _ d using fun n : ℕ => h.exists_continuous isOpen_univ (subset_univ _) (ε := 1 / (n + 1)) (by positivity)
    exact ⟨g, p, c, squeeze_zero (fun _ => dist₁_nonneg) (fun n => (d n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨ω, k, c, t⟩ := seq h
  obtain ⟨χ', q', c', t'⟩ := seq p'
  obtain ⟨χ, q, c'', t''⟩ := seq p
  have m : Tendsto (fun n => ∫ σ, χ' n σ) atTop (𝓝 (∫ σ, φ' σ)) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm ..).trans_le (Flow.abs_integral_sub_le p'.2 (q' n).2)) t')
  refine sub_eq_zero.1 (abs_nonpos_iff.1 ((ge_of_tendsto' (((t.mul_const (∫ σ, φ' σ)).const_mul 3).add
    (((t'.mul_const (∫ σ, φ σ)).add (m.mul t'')).const_mul 2)) fun n => ?_).trans (by simp)))
  have A := R.abs_sub_le h p' p (k n) (q' n) (q n)
  have B := R.isForm.abs_integral_sub_le h p' p (k n) (q' n) (q n)
  rw [R.formula_of_continuous (k n) (q' n) (q n) (c n) (c' n) (c'' n)] at A
  rw [abs_le] at *; constructor <;> linarith

theorem formula' (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) :
    Λ ψ φ' φ = ∫ σ, ∫ θ, Z.exp σ * ell Λ (ψ σ) ((Z.exp σ)⁻¹ * φ' θ) (φ (σ * θ)) :=
  (R.formula h p' p).trans (integral_prod _ (R.isForm.integrable h p' p))

end Rules
end GaussianFoundations.Boxes
