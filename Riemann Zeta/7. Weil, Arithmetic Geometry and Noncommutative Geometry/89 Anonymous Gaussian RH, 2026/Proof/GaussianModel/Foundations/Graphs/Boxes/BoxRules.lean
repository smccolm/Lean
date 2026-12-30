-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.AdditiveContent

noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Function Metric
open scoped Pointwise
variable {Z : Flow}

/-- Conditions for box rules with fields `zero`, `lipschitz`, `mono`. See `Boxes.Rules.toBounds`. -/
structure Bounds (Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ) : Prop where
  zero {φ' φ : Z → ℝ} : IsProfile φ' → IsProfile φ → Λ 0 φ' φ = (∫ σ, φ' σ) * ∫ σ, φ σ
  lipschitz {ψ χ φ' φ : Z → ℝ} : IsProfile ψ → IsProfile χ → IsProfile φ' → IsProfile φ → Λ ψ φ' φ ≤ Λ χ φ' φ + (∫ σ, φ' σ) * Z.dist₁ ψ χ
  mono {ψ φ' φ χ' χ : Z → ℝ} : IsProfile ψ → IsProfile φ' → IsProfile φ → IsProfile χ' → IsProfile χ → φ' ≤ χ' → φ ≤ χ →
    Λ ψ φ' φ ≤ Λ ψ χ' χ ∧ (∫ σ, φ' σ) * (∫ σ, φ σ) - Λ ψ φ' φ ≤ (∫ σ, χ' σ) * (∫ σ, χ σ) - Λ ψ χ' χ

/-- Structure for box rules with fields `add`, `shift`, `pullback`, `anti`. See `Boxes.Rules.bounds`. -/
structure Rules (Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ) : Prop extends Bounds Λ where
  add {ψ φ χ φ' : Z → ℝ} : IsProfile ψ → IsProfile φ → IsProfile χ → IsProfile φ' → Disjoint (support φ) (support χ) →
    Λ ψ (φ + χ) φ' = Λ ψ φ φ' + Λ ψ χ φ' ∧ Λ ψ φ' (φ + χ) = Λ ψ φ' φ + Λ ψ φ' χ
  shift {ψ φ' φ : Z → ℝ} (u : Z) : IsProfile ψ → IsProfile φ' → IsProfile φ → Λ ψ (Z.shift u φ') (Z.shift u φ) = Λ ψ φ' φ
  pullback {ψ φ' φ : Z → ℝ} (u : Z) : IsProfile ψ → IsProfile φ' → IsProfile φ → Λ (Z.shift u ψ) (Z.pullback u φ') φ = Z.exp u * Λ ψ φ' φ
  anti {ψ χ φ' φ : Z → ℝ} {S : Set Z} : IsProfile ψ → IsProfile χ → IsProfile φ' → IsProfile φ → IsClosed S →
    (∀ θ ∈ support φ', ∀ ρ ∈ support φ, ρ * θ⁻¹ ∈ S) → (∀ σ ∈ S, ψ σ ≤ χ σ) → Λ χ φ' φ ≤ Λ ψ φ' φ

variable {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {ψ φ' φ : Z → ℝ} {A A' B B' S : Set Z} {a a' b b' c c' δ : ℝ}

/-- Construction for box rules used in `Boxes.ind_mono`, `Boxes.smul_ind`. -/
def ind (A : Set Z) (a : ℝ) : Z → ℝ := A.indicator fun _ => a

theorem Piece.ind (h : Piece A) (ha : 0 ≤ a) : IsProfile (ind A a) := .const h.1 h.2 ha
theorem Piece.integral (h : Piece A) : ∫ σ, Boxes.ind A a σ = volume.real A * a := integral_indicator_const a h.1
theorem ind_of_mem {σ} (h : σ ∈ A) : ind A a σ = a := indicator_of_mem h _
theorem ind_mono (l : a ≤ a') : ind A a ≤ ind A a' := fun _ => indicator_le_indicator l
theorem smul_ind (h : ℝ) : h • ind A a = ind A (h * a) := by ext σ; by_cases k : σ ∈ A <;> simp [ind, k]

/-- `{z | -δ ≤ Z.pos z ∧ Z.pos z ≤ δ}`, as used in `Boxes.positionStrip_mono`, `Boxes.volume_positionStrip`. -/
def positionStrip (Z : Flow) (δ : ℝ) : Set Z := {z | -δ ≤ Z.pos z ∧ Z.pos z ≤ δ}

theorem Piece.piece_positionStrip (δ : ℝ) : Piece (positionStrip Z δ) := .of_compact (Z.isCompact_setOf_pos_mem_Icc ..)
theorem positionStrip_mono (l : a ≤ b) : positionStrip Z a ⊆ positionStrip Z b := fun _ h => ⟨by linarith [h.1], h.2.trans l⟩
theorem volume_positionStrip (h : 0 ≤ δ) : volume.real (positionStrip Z δ) = 2 * δ := by
  rw [Measure.real, positionStrip, Z.volume_pos_mem_Icc, ENNReal.toReal_ofReal] <;> linarith

theorem Piece.compact (h : Piece A) (h' : Piece B) : IsCompact (closure B * (closure A)⁻¹) := h'.2.isCompact_closure.mul h.2.isCompact_closure.inv

theorem mem_quotients : ∀ θ ∈ A, ∀ ρ ∈ B, ρ * θ⁻¹ ∈ closure B * (closure A)⁻¹ :=
  fun _ h _ h' => mul_mem_mul (subset_closure h') (inv_mem_inv.2 (subset_closure h))

variable (Λ) in
/-- `Λ (ind (closure B * (closure A)⁻¹) c) (ind A a) (ind B b)`, as used in `Boxes.Rules.flat_eq`, `Boxes.Rules.flat_mono`. -/
def flat (c a b : ℝ) (A B : Set Z) : ℝ := Λ (ind (closure B * (closure A)⁻¹) c) (ind A a) (ind B b)

namespace Rules
variable (R : Rules Λ)
include R

theorem bounds (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) : 0 ≤ Λ ψ φ' φ ∧ Λ ψ φ' φ ≤ (∫ σ, φ' σ) * ∫ σ, φ σ := by
  have z : Λ ψ 0 φ = 0 := by simpa using (R.add h .zero .zero p (by simp)).1
  simpa [z] using R.mono h .zero p p' p p'.1 le_rfl

variable (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Piece A) (hB : Piece B)
include hc ha hb hA hB

theorem compare_flat (h : IsProfile ψ) (k : IsClosed S) (s : ∀ θ ∈ A, ∀ ρ ∈ B, ρ * θ⁻¹ ∈ S) :
    ((∀ σ ∈ S, c ≤ ψ σ) → Λ ψ (ind A a) (ind B b) ≤ flat Λ c a b A B) ∧ ((∀ σ ∈ S, ψ σ ≤ c) → flat Λ c a b A B ≤ Λ ψ (ind A a) (ind B b)) := by
  have p := (Piece.of_compact (hA.compact hB)).ind hc
  have H {ψ χ} (h : IsProfile ψ) (h' : IsProfile χ) := R.anti h h' (hA.ind ha) (hB.ind hb) (k.inter (hA.compact hB).isClosed) fun θ m ρ m' =>
    ⟨s _ (support_indicator_subset m) _ (support_indicator_subset m'), mem_quotients _ (support_indicator_subset m) _ (support_indicator_subset m')⟩
  exact ⟨fun l => H p h fun σ m => (ind_of_mem m.2).trans_le (l σ m.1), fun l => H h p fun σ m => (l σ m.1).trans (ind_of_mem m.2).ge⟩

theorem flat_eq (k : IsCompact S) (s : ∀ θ ∈ A, ∀ ρ ∈ B, ρ * θ⁻¹ ∈ S) : flat Λ c a b A B = Λ (ind S c) (ind A a) (ind B b) :=
  have := R.compare_flat hc ha hb hA hB ((Piece.of_compact k).ind hc) k.isClosed s
  (this.2 fun _ m => (ind_of_mem m).le).antisymm (this.1 fun _ m => (ind_of_mem m).ge)

theorem flat_bounds : 0 ≤ flat Λ c a b A B ∧ flat Λ c a b A B ≤ a * b * (volume.real A * volume.real B) :=
  (R.bounds ((Piece.of_compact (hA.compact hB)).ind hc) (hA.ind ha) (hB.ind hb)).imp_right fun h => h.trans_eq (by rw [hA.integral, hB.integral]; ring)

theorem flat_mono (l : a ≤ a') (l' : b ≤ b') : flat Λ c a b A B ≤ flat Λ c a' b' A B ∧
    flat Λ c a' b' A B ≤ flat Λ c a b A B + (a' * b' - a * b) * (volume.real A * volume.real B) :=
  (R.mono ((Piece.of_compact (hA.compact hB)).ind hc) (hA.ind ha) (hB.ind hb) (hA.ind (ha.trans l)) (hB.ind (hb.trans l'))
    (ind_mono l) (ind_mono l')).imp_right fun h => by simp only [hA.integral, hB.integral, flat] at h ⊢; linarith

theorem flat_right (u : Z) : flat Λ c a b ((· * u) ⁻¹' A) ((· * u) ⁻¹' B) = flat Λ c a b A B := by
  rw [R.flat_eq hc ha hb (hA.right u) (hB.right u) (hA.compact hB) fun θ m ρ m' => by simpa [mul_assoc] using mem_quotients (A := A) (B := B) (θ * u) m (ρ * u) m',
    flat, ← R.shift u⁻¹ ((Piece.of_compact (hA.compact hB)).ind hc) (hA.ind ha) (hB.ind hb)]
  unfold Flow.shift; rw [inv_inv]; rfl

theorem flat_left (u : Z) : flat Λ c a b ((u * ·) ⁻¹' A) B = Z.exp u * flat Λ c ((Z.exp u)⁻¹ * a) b A B := by
  have e := Z.exp_pos u
  rw [R.flat_eq hc ha hb (hA.left u) hB ((Homeomorph.mulRight u⁻¹).isCompact_preimage.2 (hA.compact hB))
    fun θ m ρ m' => by simpa [mul_assoc] using mem_quotients (A := A) (B := B) (u * θ) m ρ m',
    flat, ← R.pullback u ((Piece.of_compact (hA.compact hB)).ind hc) (hA.ind (by positivity)) (hB.ind hb)]
  congr 1 with σ; by_cases k : u * σ ∈ A <;> simp [Flow.pullback, ind, k, e.ne']

omit hA in
theorem content_left : Content (flat Λ c a b · B) where
  nonneg h := (R.flat_bounds hc ha hb h hB).1
  le := ⟨a * b * volume.real B, fun A h => by linarith [(R.flat_bounds hc ha hb h hB).2]⟩
  add h h' d := by
    have k := (h.union h').compact hB
    rw [R.flat_eq hc ha hb h hB k fun θ m => mem_quotients θ (.inl m), R.flat_eq hc ha hb h' hB k fun θ m => mem_quotients θ (.inr m),
      ← (R.add ((Piece.of_compact k).ind hc) (h.ind ha) (h'.ind ha) (hB.ind hb) (d.mono support_indicator_subset support_indicator_subset)).1]
    exact congrArg (Λ _ · _) (indicator_union_of_disjoint d _)

omit hB in
theorem content_right : Content (flat Λ c a b A) where
  nonneg h := (R.flat_bounds hc ha hb hA h).1
  le := ⟨a * b * volume.real A, fun B h => by linarith [(R.flat_bounds hc ha hb hA h).2]⟩
  add h h' d := by
    have k := hA.compact (h.union h')
    rw [R.flat_eq hc ha hb hA h k fun θ m ρ m' => mem_quotients θ m ρ (.inl m'), R.flat_eq hc ha hb hA h' k fun θ m ρ m' => mem_quotients θ m ρ (.inr m'),
      ← (R.add ((Piece.of_compact k).ind hc) (h.ind hb) (h'.ind hb) (hA.ind ha) (d.mono support_indicator_subset support_indicator_subset)).2]
    exact congrArg (Λ _ _) (indicator_union_of_disjoint d _)

theorem flat_compare (hA' : Piece A') (hB' : Piece B') (hδ : 0 ≤ δ) (sA : A ⊆ positionStrip Z δ) (sB : B ⊆ positionStrip Z δ) (sA' : A' ⊆ positionStrip Z δ) (sB' : B' ⊆ positionStrip Z δ) :
    flat Λ c a b A B * (volume.real A' * volume.real B') ≤
      (flat Λ c a b A' B' + (Real.exp (4 * δ) ^ 2 - 1) * (a * b) * (volume.real A' * volume.real B')) * (volume.real A * volume.real B) := by
  set E := Real.exp (4 * δ)
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have ha' : 0 ≤ E * a := by positivity
  have key := ((R.content_right hc ha hb hA).mul (c := volume.real A') (by positivity)).compare_right
    ((R.content_right hc ha' hb hA').mul (c := E * volume.real A) (by positivity)) hB hB' fun x m u m' X hX => by
      have e := R.flat_right hc ha hb (hA.right u⁻¹) hX u
      simp only [preimage_preimage, mul_inv_cancel_right, preimage_id'] at e
      have := (R.content_left hc ha hb hX).compare_left ((R.content_left hc ha' hb hX).mul (c := E) (by positivity)) (hA.right u⁻¹) hA'
        fun y n v n' Y hY => by
          have := Z.exp_pos v
          have l : Z.exp v ≤ E ∧ Z.exp v⁻¹ ≤ E := by
            have := And.intro (And.intro (sB m) (sB' m')) (And.intro (sA n) (sA' n'))
            simp only [positionStrip, mem_ofPred_eq, Flow.pos_mul, Flow.pos_inv, Flow.exp, E, Real.exp_le_exp] at this ⊢
            constructor <;> linarith
          rw [R.flat_left hc ha hb hY hX]
          exact mul_le_mul l.1 (R.flat_mono hc (by positivity) hb hY hX (by grw [← Z.exp_inv, l.2]) le_rfl).1
            (R.flat_bounds hc (by positivity) hb hY hX).1 (by positivity)
      rw [show volume.real ((· * u⁻¹) ⁻¹' A) = volume.real A by simp [Measure.real]] at this
      rw [e]; linarith
  grw [(R.flat_mono hc ha hb hA' hB' (le_mul_of_one_le_left ha E1) le_rfl).2] at key
  linarith [mul_le_mul_of_nonneg_left (R.flat_bounds hc ha hb hA' hB').2 (mul_nonneg (sub_nonneg.2 E1) (show 0 ≤ volume.real A * volume.real B by positivity))]

end Rules
end GaussianFoundations.Boxes
