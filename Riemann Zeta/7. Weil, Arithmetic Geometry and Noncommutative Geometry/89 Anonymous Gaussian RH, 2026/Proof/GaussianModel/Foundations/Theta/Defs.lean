-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.BlockMatrices
import GaussianModel.Foundations.Slopes.Height
import GaussianModel.Foundations.Ideles.BoxRadius

noncomputable section
namespace GaussianFoundations.Theta
open Lin.Sub Finset
open Ideles (Place pnorm IsRadius)
open scoped Classical BigOperators Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L)

/-- Structure for theta with fields including `pts`, `mark`, `off`, `neutral`. See `Theta.Line.class_step`. -/
@[ext] structure Line where
  /-- Field of `Line` used by `Theta.Line.mem_unmarkedPoints`, `Theta.Line.unmarkedPoints_subset`. -/
  pts : Finset K
  /-- Field of `Line` used by `Theta.Line.mem_unmarkedPoints`, `Theta.Line.class_step`. -/
  mark : K → L.Sub Unit
  off (b) : On {𝓜.site}ᶜ (mark b)
  neutral (b) : Neutral (mark b)
  mark_eq_top {b} : b ∉ pts → mark b = ⊤

/-- Construction for theta used in `Theta.Jet.op_taylor`, `Theta.Jet.sum_rk_jets`. -/
def taylor (b : K) (m D : ℕ) : Big K (Fin m) (Fin D) := fun _ => .of fun k l => (index l).choose (index k) * b ^ (index l - index k)

/-- Construction for theta used in `Theta.Jet.op_cauchy`, `Theta.Bubble.op_cauchy`. -/
def cauchy (X : Finset K) (ρ : K) (m α : ℕ) : Big K (X × Fin m) (X × Fin α) := fun n => .of fun a b =>
  let k := index (a.1.2, a.2)
  let l := index (b.1.2, b.2)
  if a.1.1 = b.1.1 then if k = l then 1 else 0 else if k < α * n ! then 0
  else (-1) ^ (k - α * n !) * (k - l - 1).choose (k - α * n !) * (ρ / (a.1.1 - b.1.1)) ^ (k - l)

/-- `image 𝓜 (cauchy X ρ m α) ⊤`, as used in `Theta.Jet.rk_fractions`, `Theta.Jet.mem_fractions`. -/
def fractions (X : Finset K) (ρ : K) (m α : ℕ) : L.Sub (X × Fin m) := image 𝓜 (cauchy X ρ m α) ⊤

namespace Line
variable {𝓜} (X : Line 𝓜)

/-- `{a ∈ X.pts | X.mark a = ⊤}`, as used in `Theta.Line.mem_unmarkedPoints`, `Theta.Line.unmarkedPoints_subset`. -/
def unmarkedPoints : Finset K := {a ∈ X.pts | X.mark a = ⊤}

@[simp] theorem mem_unmarkedPoints {a} : a ∈ X.unmarkedPoints ↔ a ∈ X.pts ∧ X.mark a = ⊤ := mem_filter
theorem unmarkedPoints_subset : X.unmarkedPoints ⊆ X.pts := filter_subset ..

/-- Construction for theta used in `Theta.Line.rk_sections_le`, `Theta.Jet.rk_sections`. -/
def sections (m D : ℕ) : L.Sub (Fin D) := X.pts.inf fun b => preimage 𝓜 (taylor b m D) ((X.mark b).pow (Fin m))

/-- Construction for theta used in `Theta.Line.class_step`, `Theta.Jet.mem_step`. -/
def step (m : ℕ) (a : K) (D : ℕ) : L.Sub Unit := (image 𝓜 (taylor a 1 (D + 1)) (X.sections m (D + 1))).map (.pull fun _ => 0)

/-- `X.step m a (i * #X.pts)`, as used in `Theta.Bubble.value_le`, `Theta.Test.value_site`. -/
def value (m : ℕ) (a : K) (i : ℕ) : L.Sub Unit := X.step m a (i * #X.pts)

theorem class_step {P : Class L} (h : ∀ a, P (𝓜.graph a)) (h' : ∀ b, P (X.mark b)) (m a D) : P (X.step m a D) :=
  P.map (class_image h (P.finsetInf fun b _ => class_preimage h (P.pow (h' b))))

/-- Construction for theta used in `Theta.Jet.jets_obey`, `Theta.Bubble.mem_obey`. -/
def obey (m l : ℕ) : L.Sub (X.pts × Fin m) := inter fun p : X.pts × Fin m =>
  (if X.mark p.1 = ⊤ ∧ p.2.1 < l then ⊥ else X.mark p.1).comap (.pull fun _ => p)

/-- Construction for theta used in `Theta.Jet.layer_le`, `Theta.Jet.le_layer`. -/
def window {m l k : ℕ} (h : l + k ≤ m) : Mat (X.pts × Fin m) (X.unmarkedPoints × Fin k) :=
  .pull fun p => (⟨p.1, X.unmarkedPoints_subset p.1.2⟩, ⟨l + p.2, by omega⟩)

/-- Construction for theta used in `Theta.Line.count_nonneg`, `Theta.Differ.count_le`. -/
def count (g k : ℕ) : ℝ :=
  𝔼 α ∈ range (g * k), 𝔼 l ∈ range (g + 1), rk (X.sections (g * k) (α * #X.pts - l * k * #X.unmarkedPoints)) / (g * k * #X.pts)

/-- `#X.unmarkedPoints / #X.pts`, as used in `Theta.Similar.share_eq`, `Theta.Test.exists_share`. -/
def share : ℝ := #X.unmarkedPoints / #X.pts

/-- Construction for theta used in `Theta.Line.bubble`, `Theta.Marks.marked`. -/
@[simps] def restrict (P : K → Prop) : Line 𝓜 where
  pts := X.pts.filter P
  mark b := if P b then X.mark b else ⊤
  off b := by split; exacts [X.off b, Class.top _]
  neutral b := by split; exacts [X.neutral b, Class.top _]
  mark_eq_top {b} h := ite_eq_right_iff.2 fun p => X.mark_eq_top fun m => h (mem_filter.2 ⟨m, p⟩)

/-- Construction for theta used in `Theta.Bubble.mem_bubble`, `Theta.Bubble.sum_bubble`. -/
def bubble (p : Place K) (θ : ℤ) (a : K) : Line 𝓜 := X.restrict fun b => p.valuation K (b - a) ≤ .exp θ

/-- Conditions for theta with fields including `s_pos`, `h_pos`, `one_le`, `valuation_le`. See `Theta.Bubble.far_le`. -/
structure Bubbling (ρ : Kˣ) (p : Place K) (θ : ℤ) (m : ℕ) (s h : ℝ) : Prop where
  s_pos : 0 < s
  h_pos : 0 < h
  one_le : 1 ≤ h * m * s
  valuation_le : p.valuation K ρ ≤ .exp θ
  le_card : ∀ a ∈ X.pts, s ≤ #(X.bubble p θ a).pts
  radius : ∀ a ∈ X.pts, ∃ ρ' : Kˣ, p.valuation K ρ' = p.valuation K ρ ∧
    IsRadius (X.bubble p θ a).pts ρ' (h ^ 2 * s * Real.log (pnorm p))

/-- `𝔼 a ∈ X.pts, (X.bubble p θ a).count g k - X.count g k`, as used in `Theta.Bubble.drop_eq`, `Theta.Bubble.sum_drop`. -/
def drop (g k : ℕ) (p : Place K) (θ : ℤ) : ℝ := 𝔼 a ∈ X.pts, (X.bubble p θ a).count g k - X.count g k

end Line

/-- Conditions for theta with fields including `step_mono`, `step_le_mark`, `step_eq_top`, `rk_sections`. See `Theta.Jet.lines`. -/
class Lines : Prop where
  step_mono (X : Line 𝓜) (m a) : Monotone (X.step m a)
  step_le_mark (X : Line 𝓜) {m D} (a b) : D < m → X.step m a D ≤ X.mark b
  step_eq_top (X : Line 𝓜) {m a D} : X.mark a = ⊤ → m * (#X.pts - #X.unmarkedPoints) ≤ D → X.step m a D = ⊤
  rk_sections (X : Line 𝓜) {m D} : m * (#X.pts - #X.unmarkedPoints) ≤ D → rk (X.sections m D) = D - m * ∑ b ∈ X.pts, (1 - rk (X.mark b))
  sum_rk_step (X : Line 𝓜) {a} (m D) : X.mark a = ⊤ → ∑ j ∈ range D, rk (X.step m a j) = rk (X.sections m D)
  sum_dist_step (X X' : Line 𝓜) {a} (m D) : X.mark a = ⊤ → X'.mark a = ⊤ →
    ∑ j ∈ range D, dist (X.step m a j) (X'.step m a j) ≤ m * ∑ b ∈ X.pts ∪ X'.pts, dist (X.mark b) (X'.mark b)
  sumExcessStep (X : Line 𝓜) {a} {Z : L.Sub Unit} (m D) : X.mark a = ⊤ → On {𝓜.site}ᶜ Z →
    ∑ j ∈ range D, exc Z (X.step m a j) ≤ m * ∑ b ∈ X.pts, exc Z (X.mark b)
  step_translate (X X' : Line 𝓜) {a} (m) : (∀ b, X'.mark b = X.mark (a + b)) → X'.step m 0 = X.step m a
  step_dilate (X X' : Line 𝓜) {c} (m D) : c ≠ 0 → (∀ b, X'.mark b = X.mark (c * b)) → 0 ∈ X.unmarkedPoints →
    X'.step m 0 D ≤ X.step m 0 (D + #X.pts)
  rk_sections_affine (X X' : Line 𝓜) {a c} (m D) : c ≠ 0 → (∀ b, X'.mark b = X.mark (a + c * b)) →
    rk (X'.sections m D) = rk (X.sections m D)
  rk_fractions (X : Line 𝓜) {ρ m α l} : ρ ≠ 0 → α ≤ m → l ≤ m →
    rk (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l) = rk (X.sections m (α * #X.pts - l * #X.unmarkedPoints))
  layer_le (X : Line 𝓜) {ρ m α l k} (h : l + k ≤ m) : ρ ≠ 0 → α ≤ m → (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l).map (X.window h) ≤
    pi fun a : X.unmarkedPoints => (X.step m a (α * #X.pts - l * #X.unmarkedPoints + k * #X.pts)).pow (Fin k)
  le_layer (X : Line 𝓜) {ρ m α l k D} (h : l + k ≤ m) : ρ ≠ 0 → α ≤ m → D + k * #X.pts + l * #X.unmarkedPoints < α * #X.pts →
    (pi fun a : X.unmarkedPoints => (X.step m a D).pow (Fin k)) ≤ (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l).map (X.window h)

/-- Conditions for theta with fields including `one_le`, `exists_low`, `rk_le`, `drop_nonneg`. See `Theta.exists_apart`. -/
structure Bubbles (C : ℝ) : Prop where
  one_le : 1 ≤ C
  exists_low (X : Line 𝓜) {ρ r} (m : ℕ) : IsRadius X.pts ρ r → 0 ≤ r → ∃ B : K → ℕ → L.Sub Unit, (∀ a i, Bdl (B a i)) ∧
    (∀ a ∈ X.unmarkedPoints, ∑ i ∈ range m, dist (B a i) (X.value m a i) ≤ C) ∧
    ∑ a ∈ X.unmarkedPoints, ∑ i ∈ range m, ht (B a i) ≤ C * r * m ^ 2 * #X.pts
  rk_le (X : Line 𝓜) {ρ r p θ s h m α} : IsRadius X.pts ρ r → X.Bubbling ρ p θ m s h → α ≤ m → rk (X.sections m (α * #X.pts)) ≤
    ∑ a ∈ X.pts, (rk ((X.bubble p θ a).sections m (α * #(X.bubble p θ a).pts)) / #(X.bubble p θ a).pts + C * h * m)
  drop_nonneg (X : Line 𝓜) {ρ r p θ s h} (g k) : IsRadius X.pts ρ r → X.Bubbling ρ p θ (g * k) s h → 0 ≤ X.drop g k p θ + C * h
  sum_drop (X : Line 𝓜) {ρ r h} {θ : Place K → ℤ} {s : Place K → ℝ} (g k) (S : Finset _) : IsRadius X.pts ρ r → 0 ≤ r →
    (∀ p ∈ S, X.Bubbling ρ p (θ p) (g * k) (s p) h) → ∑ p ∈ S, h * s p * Real.log (pnorm p) * (X.drop g k p (θ p) - C * h) ≤ C * r
  congruent (X : Line 𝓜) {ρ r p θ s h h'} {g k : ℕ} : IsRadius X.pts ρ r → X.Bubbling ρ p θ (g * k) s h → h ≤ h' →
    (∀ a ∈ X.pts, |(X.bubble p θ a).share - X.share| ≤ (g : ℝ)⁻¹) →
    ∑ a ∈ X.unmarkedPoints, 𝔼 i ∈ range (g * k), distAt ((h' * (g * k) * s * Real.log (pnorm p)) • 𝓜.div (some p))
      (X.value (g * k) a i) ((X.bubble p θ a).value (g * k) a i) ≤ C * #X.pts * ((g : ℝ)⁻¹ + h' + g * (X.drop g k p θ + C * h))

end GaussianFoundations.Theta
