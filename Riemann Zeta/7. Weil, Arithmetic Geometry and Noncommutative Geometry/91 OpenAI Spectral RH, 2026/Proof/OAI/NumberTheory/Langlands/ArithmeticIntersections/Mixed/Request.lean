-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace

/-!
# Shape data for a moving leg

Generalizes the moving band data of Paper 1 (`mixed:taper`,
`mixed:deform`) to include ramified labels and a free static base.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped NumberField

/-- Request one deformation: static base `A`, leg of thickness `a−b*s`
at level `s` on `(x,x+ℓ] × {g}`, and moving branch equation `π−y` on
the corresponding sheet. Numeric/profile conditions are in `Request.Fits`.
Further local condition: `π` is a uniformizer on the sheet. -/
structure Request (F : GField) where
  /-- Field of `Request` with type `F.G`. See `ArithmeticIntersections.Mixed.Request.return_self`, `ArithmeticIntersections.Mixed.Request.At`. -/
  g : F.G
  /-- Field of `Request` with type `𝓞 F`. See `ArithmeticIntersections.Mixed.Request.At`, `ArithmeticIntersections.Mixed.Request.letter`. -/
  π : 𝓞 F
  /-- Field of `Request` with type `ℝ`. See `ArithmeticIntersections.Mixed.Request.leg`, `ArithmeticIntersections.Mixed.Request.rate`. -/
  x : ℝ
  /-- Field of `Request` with type `ℝ`. See `ArithmeticIntersections.Mixed.Request.leg`, `ArithmeticIntersections.Mixed.Request.area`. -/
  ℓ : ℝ
  /-- Field of `Request` with type `ℝ`. See `ArithmeticIntersections.Mixed.Request.Fits.base_pos`, `ArithmeticIntersections.Mixed.Request.Fits.leg_mass`. -/
  a : ℝ
  /-- Field of `Request` with type `ℝ`. See `ArithmeticIntersections.Mixed.Request.Fits.leg_mass`, `ArithmeticIntersections.Mixed.Request.Fits.level_mass`. -/
  b : ℝ
  /-- Field of `Request` with type `Profile F.G`. See `ArithmeticIntersections.Mixed.Request.Fits.level_mass`, `ArithmeticIntersections.Mixed.Request.Fits.level_mass_zero`. -/
  A : Profile F.G

namespace Request

variable {F : GField} (r : Request F)

/-- Returns indexed by period shift `k` and return color `h`.
Thickness cut off at zero. -/
def leg (p : ℕ) (k : ℤ) (h : F.G) (s : ℝ) : Profile F.G :=
  Profile.colored (r.x + k * Real.log p) (r.x + k * Real.log p + r.ℓ) {h} (r.a - r.b * s)

/-- In request, `level` denotes `r.A + r.leg p k h s`. See `ArithmeticIntersections.Mixed.Request.Fits.level_mass`, `ArithmeticIntersections.Mixed.Request.Fits.step_level`. -/
def level (p : ℕ) (k : ℤ) (h : F.G) (s : ℝ) : Profile F.G :=
  r.A + r.leg p k h s


/-- Product measure of the colored band. -/
def area : ℝ := r.ℓ / F.d

/-- Comparison rate in log-height units per contact depth; depth
uses `v(p)=1` normalization, whereas heights use natural log. -/
def rate (p : ℕ) : ℝ := r.b * Real.exp r.x * Real.log p

/-- Numeric and profile conditions for requesting at width `w`. -/
structure Fits (p : ℕ) (w : ℝ) : Prop where
  step : r.A.Step
  slope : 0 < r.b
  taper : r.b ≤ r.a
  len : 0 < r.ℓ
  short : r.ℓ ≤ Real.log p
  slack : r.A.mass + r.a * r.area < w

end Request

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
