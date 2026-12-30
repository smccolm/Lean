-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.BoxRules

noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Function Metric
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {A B : Set Z} {a a' b b' c c' δ η : ℝ}

/-- Conditions for limit function with fields including `clamp`, `nonneg`, `zero`, `anti`. See `Boxes.IsForm.le`. -/
structure IsForm (ℓ : ℝ → ℝ → ℝ → ℝ) : Prop where
  clamp (c a b : ℝ) : ℓ c a b = ℓ (max c 0) (max a 0) (max b 0)
  nonneg {c a b : ℝ} : 0 ≤ c → 0 ≤ a → 0 ≤ b → 0 ≤ ℓ c a b
  zero {a b : ℝ} : 0 ≤ a → 0 ≤ b → ℓ 0 a b = a * b
  anti {c c' a b : ℝ} : 0 ≤ c → 0 ≤ a → 0 ≤ b → c ≤ c' → ℓ c' a b ≤ ℓ c a b
  lipschitz {c c' a b : ℝ} : 0 ≤ c → 0 ≤ c' → 0 ≤ a → 0 ≤ b → ℓ c a b ≤ ℓ c' a b + 2 * a * |c - c'|
  mono {c a b a' b' : ℝ} : 0 ≤ c → 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' → ℓ c a b ≤ ℓ c a' b'
  sub_mono {c a b a' b' : ℝ} : 0 ≤ c → 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' → a * b - ℓ c a b ≤ a' * b' - ℓ c a' b'

namespace IsForm
variable {ℓ : ℝ → ℝ → ℝ → ℝ} (F : IsForm ℓ)
include F

theorem le (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) : ℓ c a b ≤ a * b := F.zero ha hb ▸ F.anti le_rfl ha hb hc

theorem abs_sub_le (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc' : 0 ≤ c') (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    |ℓ c a b - ℓ c' a' b'| ≤ 2 * a * |c - c'| + |a - a'| * b + a' * |b - b'| := by
  refine (dist_triangle4 _ (ℓ c' a b) (ℓ c' a' b) _).trans (add_le_add_three ?_ ?_ ?_) <;> rw [Real.dist_eq, abs_sub_le_iff]
  · exact ⟨by linarith [F.lipschitz hc hc' ha hb], by rw [abs_sub_comm]; linarith [F.lipschitz hc' hc ha hb]⟩
  · obtain l | l := le_total a a' <;> constructor <;>
      nlinarith [F.mono hc' ‹_› hb l le_rfl, F.sub_mono hc' ‹_› hb l le_rfl, le_abs_self (a - a'), neg_abs_le (a - a')]
  · obtain l | l := le_total b b' <;> constructor <;>
      nlinarith [F.mono hc' ha' ‹_› le_rfl l, F.sub_mono hc' ha' ‹_› le_rfl l, le_abs_self (b - b'), neg_abs_le (b - b')]

theorem continuous : Continuous fun p : ℝ × ℝ × ℝ => ℓ p.1 p.2.1 p.2.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun q => ?_)
    (Continuous.tendsto' (f := fun q : ℝ × ℝ × ℝ => 2 * max q.2.1 0 * |max q.1 0 - max p.1 0| + |max q.2.1 0 - max p.2.1 0| * max q.2.2 0 +
      max p.2.1 0 * |max q.2.2 0 - max p.2.2 0|) (by fun_prop) _ _ (by simp)))
  dsimp only; rw [F.clamp, F.clamp p.1]; apply F.abs_sub_le <;> simp

theorem comp {X : Type*} [TopologicalSpace X] {c a b : X → ℝ} (hc : Continuous c) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => ℓ (c x) (a x) (b x) := F.continuous.comp (hc.prodMk (ha.prodMk hb))

end IsForm

variable (Λ) in
/-- Construction for limit function used in `Boxes.Rules.flat_density`, `Boxes.Rules.tendsto_density`. -/
def density (δ c a b : ℝ) : ℝ := flat Λ c a b (positionStrip Z δ) (positionStrip Z δ) / (2 * δ * (2 * δ))

variable (Λ) in
/-- Construction for limit function used in `Boxes.Rules.flat_ell`, `Boxes.Rules.isForm`. -/
def ell (c a b : ℝ) : ℝ := limUnder (𝓝[>] 0) fun δ => density Λ δ (max c 0) (max a 0) (max b 0)

/-- `Real.exp (4 * δ) ^ 2 - 1`, as used in `Boxes.err_zero`, `Boxes.continuous_err`. -/
def err (δ : ℝ) : ℝ := Real.exp (4 * δ) ^ 2 - 1

@[fun_prop] theorem continuous_err : Continuous err := by unfold err; fun_prop
@[simp] theorem err_zero : err 0 = 0 := by simp [err]

theorem eventually_lt {f : ℝ → ℝ} (c : Continuous f) {x : ℝ} (h : f 0 < x) : ∀ᶠ η in 𝓝[>] 0, 0 < η ∧ f η < x :=
  eventually_mem_nhdsWithin.and (((c.tendsto 0).eventually_lt_const h).filter_mono nhdsWithin_le_nhds)

namespace Rules
variable (R : Rules Λ)
include R

section
variable (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
include hc ha hb

theorem flat_density (hA : Piece A) (hB : Piece B) (sA : A ⊆ positionStrip Z η) (sB : B ⊆ positionStrip Z η) (h : δ ∈ Ioc 0 η) :
    |flat Λ c a b A B - density Λ δ c a b * (volume.real A * volume.real B)| ≤ err η * (a * b) * (volume.real A * volume.real B) := by
  have s := positionStrip_mono (Z := Z) h.2
  have l := R.flat_compare hc ha hb hA hB (.piece_positionStrip δ) (.piece_positionStrip δ) (h.1.le.trans h.2) sA sB s s
  have l' := R.flat_compare hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ) hA hB (h.1.le.trans h.2) s s sA sB
  have p : 0 < 2 * δ * (2 * δ) := by have := h.1; positivity
  rw [volume_positionStrip h.1.le, show flat Λ c a b (positionStrip Z δ) (positionStrip Z δ) = density Λ δ c a b * _ from (div_mul_cancel₀ _ p.ne').symm] at l l'
  rw [abs_sub_le_iff, err]
  constructor <;> refine le_of_mul_le_mul_right ?_ p <;> linarith

theorem tendsto_density : Tendsto (density Λ · c a b) (𝓝[>] 0) (𝓝 (ell Λ c a b)) := by
  simp only [ell, max_eq_left, hc, ha, hb]
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩))
  obtain ⟨η, hη, l⟩ := (eventually_lt (f := fun η => err η * (a * b)) (by fun_prop) (x := ε) (by simpa)).exists
  refine ⟨_, image_mem_map (Ioc_mem_nhdsGT hη), ?_⟩
  rintro _ ⟨δ, h, rfl⟩ _ ⟨δ', h', rfl⟩
  have p : 0 < 2 * δ * (2 * δ) := by have := h.1; positivity
  have := R.flat_density hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ) (positionStrip_mono h.2) (positionStrip_mono h.2) h'
  rw [volume_positionStrip h.1.le, show flat Λ c a b (positionStrip Z δ) (positionStrip Z δ) = density Λ δ c a b * _ from (div_mul_cancel₀ _ p.ne').symm,
    ← sub_mul, abs_mul, abs_of_pos p] at this
  exact (le_of_mul_le_mul_right this p).trans_lt l

theorem flat_ell (hA : Piece A) (hB : Piece B) {σ θ : Z} (hη : 0 < η) (sA : A ⊆ ball θ η) (sB : B ⊆ ball (σ * θ) η) :
    |flat Λ c a b A B - Z.exp σ * ell Λ c ((Z.exp σ)⁻¹ * a) b * (volume.real A * volume.real B)| ≤ err η * (a * b) * (volume.real A * volume.real B) := by
  have e := Z.exp_pos σ
  have ha' : 0 ≤ (Z.exp σ)⁻¹ * a := by positivity
  have s {x y : Z} (h : x ∈ ball y η) := abs_le.1 ((Z.abs_pos_sub_le ..).trans h.le)
  have := le_of_tendsto (((R.tendsto_density hc ha' hb).mul_const _).const_sub _).abs <| eventually_of_mem (Ioc_mem_nhdsGT hη) fun δ =>
    R.flat_density hc ha' hb ((hA.left σ⁻¹).right (σ * θ)) (hB.right (σ * θ)) (fun x m => by have := s (sA m); simp at this; constructor <;> linarith)
      fun x m => by simpa [positionStrip] using s (sB m)
  rw [R.flat_right hc ha' hb (hA.left _) hB] at this
  simp only [Measure.real, measure_preimage_mul_right, measure_preimage_mul] at this ⊢
  have E := R.flat_left hc ha hb (hA.left σ⁻¹) hB σ
  simp only [preimage_preimage, inv_mul_cancel_left, preimage_id'] at E
  grw [E, mul_assoc, ← mul_sub, abs_mul, this, abs_of_pos e]
  apply le_of_eq; field_simp

end

theorem isForm : IsForm (ell Λ) := by
  have T {c a b} := @R.tendsto_density _ _ a b c
  have ev {P : ℝ → Prop} (h : ∀ δ > 0, P δ) : ∀ᶠ δ in 𝓝[>] 0, P δ := eventually_nhdsWithin_of_forall h
  have E {c a b} δ (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) := R.flat_eq hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ) (S := positionStrip Z (2 * δ)) (Z.isCompact_setOf_pos_mem_Icc ..)
    fun θ m ρ m' => by simp only [positionStrip, mem_ofPred_eq, Flow.pos_mul, Flow.pos_inv] at *; constructor <;> linarith
  have P {a} δ (ha : 0 ≤ a) := (Piece.piece_positionStrip (Z := Z) δ).ind ha
  refine ⟨by simp [ell], fun hc ha hb => ?_, fun {a b} ha hb => ?_, fun hc ha hb l => ?_, fun {c c' a b} hc hc' ha hb => ?_, fun hc ha hb l l' => ?_,
    fun {c a b a' b'} hc ha hb l l' => ?_⟩
  · exact ge_of_tendsto (T hc ha hb) (ev fun δ _ => div_nonneg (R.flat_bounds hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ)).1 (by positivity))
  · refine tendsto_nhds_unique (T le_rfl ha hb) (tendsto_nhds_of_eventually_eq (ev fun δ h => ?_))
    rw [density, flat, show ind _ 0 = (0 : Z → ℝ) from indicator_zero .., R.zero (P δ ha) (P δ hb)]
    simp only [(Piece.piece_positionStrip δ).integral, volume_positionStrip h.le]; field_simp
  · refine le_of_tendsto_of_tendsto (T (hc.trans l) ha hb) (T hc ha hb) (ev fun δ _ => div_le_div_of_nonneg_right ?_ (by positivity))
    rw [E δ hc ha hb, E δ (hc.trans l) ha hb]
    exact R.anti (P _ hc) (P _ (hc.trans l)) (P δ ha) (P δ hb) isClosed_univ (by simp) fun σ _ => ind_mono l σ
  · refine le_of_tendsto_of_tendsto (T hc ha hb) ((T hc' ha hb).add_const _) (ev fun δ h => ?_)
    have d : Z.dist₁ (ind (positionStrip Z (2 * δ)) c) (ind (positionStrip Z (2 * δ)) c') = ∫ σ, ind (positionStrip Z (2 * δ)) |c - c'| σ :=
      integral_congr_ae (.of_forall fun σ => by by_cases k : σ ∈ positionStrip Z (2 * δ) <;> simp [ind, k])
    simp only [density]
    grw [E δ hc ha hb, E δ hc' ha hb, R.lipschitz (P _ hc) (P (2 * δ) hc') (P δ ha) (P δ hb), d, (Piece.piece_positionStrip _).integral, (Piece.piece_positionStrip _).integral,
      volume_positionStrip h.le, volume_positionStrip (by positivity)]
    apply le_of_eq; field_simp
  · exact le_of_tendsto_of_tendsto (T hc ha hb) (T hc (ha.trans l) (hb.trans l'))
      (ev fun δ _ => div_le_div_of_nonneg_right (R.flat_mono hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ) l l').1 (by positivity))
  · refine le_of_tendsto_of_tendsto ((T hc ha hb).const_sub _) ((T hc (ha.trans l) (hb.trans l')).const_sub _) (ev fun δ h => ?_)
    simp only [density]
    grw [(R.flat_mono hc ha hb (.piece_positionStrip δ) (.piece_positionStrip δ) l l').2, volume_positionStrip h.le]
    apply le_of_eq; field_simp; ring

end Rules
end GaussianFoundations.Boxes
