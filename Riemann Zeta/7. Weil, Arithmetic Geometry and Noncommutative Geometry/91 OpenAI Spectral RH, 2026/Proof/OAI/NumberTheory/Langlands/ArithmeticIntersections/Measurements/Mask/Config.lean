-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane

/-!
# Common coefficients: sensors/geometry parameters

See Paper 1 P:common. A configuration for implementing
a **group** of truncated profile tests. All centered at zero in one apartment.
Side clauses nonempty. For convenience we present each side clause as the
maximum of forms indexed by the same `W` indexing records; one can pad
using repetitions.

See `Tape` for letter values & gauges, `Layout` for request arrays,
`API` for the comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open MeasureTheory
open scoped RealInnerProductSpace

/-- The geometry for one group.

* Band boundaries `0 < near < far`, signs `true` for upper, `false` for lower.
* The actual oscillator span is `reach` times n.
* Sites w of the records (including 0).
* Head: site and intercepts (special readings).
* Cut oscillators: grade and bonus (raise both endpoint scores).
* Side clauses: sites & intercept; grade d for baseline & padding.
-/
@[ext]
structure Config (I J W : Type) where
  /-- Field of `Config` with type `ℝ`. See `ArithmeticIntersections.Measurements.Mask.Config.hi`, `ArithmeticIntersections.Measurements.Mask.Config.lo`. -/
  near : ℝ
  /-- Field of `Config` with type `ℝ`. See `ArithmeticIntersections.Measurements.Mask.Config.hi`, `ArithmeticIntersections.Measurements.Mask.Config.lo`. -/
  far : ℝ
  /-- Field of `Config` with type `ℝ`. See `ArithmeticIntersections.Measurements.Mask.Config.span`. -/
  reach : ℝ
  /-- Field of `Config` with type `W → Plane`. See `ArithmeticIntersections.Measurements.Mask.Config.g`. -/
  w : W → Plane
  /-- Field of `Config` with type `Plane`. See `ArithmeticIntersections.Measurements.Mask.Config.head`. -/
  point : Plane
  /-- Field of `Config` with type `I → ℝ`. See `ArithmeticIntersections.Measurements.Mask.Config.head`. -/
  h : I → ℝ
  /-- Field of `Config` with type `I → ℝ`. -/
  cut : I → ℝ
  /-- Field of `Config` with type `I → ℝ`. See `ArithmeticIntersections.Measurements.Mask.Config.bonusFee`. -/
  bonus : I → ℝ
  /-- Field of `Config` with type `I → Bool → J → W → Plane × ℝ`. See `ArithmeticIntersections.Measurements.Mask.Config.term`. -/
  side : I → Bool → J → W → Plane × ℝ
  /-- Field of `Config` with type `I → Bool → J → ℝ`. See `ArithmeticIntersections.Measurements.Mask.Config.F`, `ArithmeticIntersections.Measurements.Mask.Config.tax`. -/
  d : I → Bool → J → ℝ

namespace Config

variable {I J W : Type} (r : Config I J W)

/-- Conditions for config with fields including `near_pos`, `near_lt`. -/
structure Valid : Prop where
  near_pos : 0 < r.near
  near_lt : r.near < r.far
  reach_pos : 0 < r.reach
  zero_mem : ∃ w, r.w w = 0
  h_neg : ∀ i, r.h i < 0
  cut_neg : ∀ i, r.cut i < 0
  d_neg : ∀ i s j, r.d i s j < 0
  h_lt : ∀ i s j, r.h i < r.d i s j

/-- In config, `lo` denotes `if s then r.near else -r.far`. See `ArithmeticIntersections.Measurements.Mask.Config.band`. -/
def lo (s : Bool) : ℝ := if s then r.near else -r.far
/-- In config, `hi` denotes `if s then r.far else -r.near`. See `ArithmeticIntersections.Measurements.Mask.Config.band`. -/
def hi (s : Bool) : ℝ := if s then r.far else -r.near
/-- In config, `band` denotes `{q | q.im ∈ Set.Ioo (r.lo s) (r.hi s)}`. See `ArithmeticIntersections.Measurements.Mask.Config.trunc`, `ArithmeticIntersections.Measurements.Mask.Config.maskFee`. -/
def band (s : Bool) : Set Plane := {q | q.im ∈ Set.Ioo (r.lo s) (r.hi s)}
/-- In config, `span` denotes `n * r.reach`. See `ArithmeticIntersections.Measurements.Mask.Config.fee`. -/
def span (n : ℕ) : ℝ := n * r.reach

/-- Record roof. -/
def g (q : Plane) : ℝ := ⨆ w, ⟪r.w w, q⟫

/-- In config, `head` denotes `⟪r.point, q⟫ + r.h i`. See `ArithmeticIntersections.Measurements.Mask.Config.tax`, `ArithmeticIntersections.Measurements.Mask.Config.trunc`. -/
def head (i : I) (q : Plane) : ℝ := ⟪r.point, q⟫ + r.h i

/-- In config, `term` denotes `⟪(r.side i s j w).1, q⟫ + (r.side i s j w).2`. See `ArithmeticIntersections.Measurements.Mask.Config.clause`. -/
def term (i : I) (s : Bool) (j : J) (w : W) (q : Plane) : ℝ :=
  ⟪(r.side i s j w).1, q⟫ + (r.side i s j w).2

/-- In config, `clause` denotes `⨆ w, r.term i s j w q`. See `ArithmeticIntersections.Measurements.Mask.Config.F`, `ArithmeticIntersections.Measurements.Mask.Config.profile`. -/
def clause (i : I) (s : Bool) (j : J) (q : Plane) : ℝ :=
  ⨆ w, r.term i s j w q

/-- Padded clause. -/
def F (i : I) (s : Bool) (j : J) (q : Plane) : ℝ :=
  max (r.clause i s j q) (r.g q + r.d i s j)

/-- In config, `profile` denotes `min (r.head i q) (⨅ j, r.clause i s j q)`. See `ArithmeticIntersections.Measurements.Mask.Config.trunc`. -/
def profile (i : I) (s : Bool) (q : Plane) : ℝ :=
  min (r.head i q) (⨅ j, r.clause i s j q)

open Classical in
/-- Truncated profile. -/
def trunc (i : I) (q : Plane) : ℝ :=
  if |q.im| < r.near then r.head i q
  else if q ∈ r.band true then r.profile i true q
  else if q ∈ r.band false then r.profile i false q
  else 0

/-! ## Normalizations -/

/-- Cut oscillator independent price per unit span; frame parameter m.
Plus bonus cost (below). -/
def cutRate (far m : ℝ) : ℝ :=
  2 * Real.log (1 / (m * far))

/-- Strip oscillator independent price per unit span. Second term:
center request charge for wedge. -/
def stripRate (near far m : ℝ) (s : Bool) : ℝ :=
  2 * Real.log (2 / (m * (near + far))) +
    ∫ q : Plane, (-max (near - (if s then q.im else -q.im))
      ((if s then q.im else -q.im) - far))⁺ ∂(Λ Plane)

variable [Fintype I] [Fintype J]

/-- In config, `wireRate` denotes `∑ _ : I, ∑ s : Bool, (cutRate far m + ∑ _ : J, stripRate near far m s)`. See `ArithmeticIntersections.Measurements.Mask.Config.fee`. -/
def wireRate (I J : Type) [Fintype I] [Fintype J] (near far m : ℝ) : ℝ :=
  ∑ _ : I, ∑ s : Bool, (cutRate far m +
    ∑ _ : J, stripRate near far m s)

/-- In config, `bonusFee` denotes `∑ i, ∑ _ : Bool, 2 * r.bonus i / r.far`. See `ArithmeticIntersections.Measurements.Mask.Config.fee`. -/
def bonusFee : ℝ := ∑ i, ∑ _ : Bool, 2 * r.bonus i / r.far

/-- In config, `tax` denotes `(∑ j, (r.F i s j q - r.d i s j)) + (r.head i q - ⨅ j, r.F i s j q)⁺`. See `ArithmeticIntersections.Measurements.Mask.Config.maskFee`. -/
def tax (i : I) (s : Bool) (q : Plane) : ℝ :=
  (∑ j, (r.F i s j q - r.d i s j)) + (r.head i q - ⨅ j, r.F i s j q)⁺

/-- P:mask normalization. -/
def maskFee : ℝ :=
  ∑ i, ∑ s, ∫ q in r.band s, r.tax i s q ∂(Λ Plane)

/-- Total subtraction for the realization, through frame parameter m. -/
def fee (m : ℝ) (n : ℕ) : ℝ :=
  r.span n * wireRate I J r.near r.far m + r.bonusFee + r.maskFee

end Config

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
