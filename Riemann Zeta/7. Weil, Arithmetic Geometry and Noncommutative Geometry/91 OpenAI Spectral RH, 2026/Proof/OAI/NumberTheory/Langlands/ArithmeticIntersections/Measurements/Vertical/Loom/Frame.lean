-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad

/-!
# Looms: strip pads

A *loom* fixes finitely many frequency bands, each missing zero vertically,
and depths. With fresh names and a span, this gives a simultaneous Pad.
The tax parameter is added to each depth; also influences strip endpoints.
This file: shape of the pad.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator MeasureTheory Set

/-- A simultaneous strip pad, omitting oscillator names and span. -/
structure Loom (J : Type) where
  /-- Field of `Loom` with type `J → ℝ`. See `ArithmeticIntersections.Measurements.Vertical.Loom.far`, `ArithmeticIntersections.Measurements.Vertical.Loom.band`. -/
  lo : J → ℝ
  /-- Field of `Loom` with type `J → ℝ`. See `ArithmeticIntersections.Measurements.Vertical.Loom.far`, `ArithmeticIntersections.Measurements.Vertical.Loom.band`. -/
  hi : J → ℝ
  /-- Field of `Loom` with type `J → ℝ`. See `ArithmeticIntersections.Measurements.Vertical.Loom.port`, `ArithmeticIntersections.Measurements.Vertical.Loom.frame`. -/
  d : J → ℝ

namespace Loom

variable {J : Type} (f : Loom J)
variable (s : ℝ) (e : J ↪ Var)

/-- Conditions for frame with fields `lt`, `out`. See `ArithmeticIntersections.Measurements.Vertical.Loom.Good.frame`, `ArithmeticIntersections.Measurements.Vertical.Loom.Good.near_lt`. -/
structure Good : Prop where
  lt (j) : f.lo j < f.hi j
  out (j) : 0 < f.lo j ∨ f.hi j < 0

/-- In frame, `band` denotes `{z | z.im ∈ Ioo (f.lo j) (f.hi j)}`. See `ArithmeticIntersections.Measurements.Vertical.Loom.mass`. -/
def band (j : J) : Set Plane := {z | z.im ∈ Ioo (f.lo j) (f.hi j)}

/-- In frame, `mass` denotes `(Λ Plane).real (f.band j)`. -/
def mass (j : J) : ℝ := (Λ Plane).real (f.band j)

/-- In frame, `near` denotes `if 0 < f.lo j then f.lo j else -f.hi j`. See `ArithmeticIntersections.Measurements.Vertical.Loom.Good.near_lt`, `ArithmeticIntersections.Measurements.Vertical.Loom.Good.near_pos`. -/
def near (j : J) : ℝ := if 0 < f.lo j then f.lo j else -f.hi j
/-- In frame, `far` denotes `if 0 < f.lo j then f.hi j else -f.lo j`. See `ArithmeticIntersections.Measurements.Vertical.Loom.Good.near_lt`, `ArithmeticIntersections.Measurements.Vertical.Loom.port`. -/
def far (j : J) : ℝ := if 0 < f.lo j then f.hi j else -f.lo j

/-- Construction for frame used in `ArithmeticIntersections.Measurements.Vertical.Loom.active`, `ArithmeticIntersections.Measurements.Vertical.Loom.frame`. -/
def port (j : J) : Port where
  row := if 0 < f.lo j then -s else s
  power := if 0 < f.lo j then s else -s
  cut := 0
  bRow := f.d j + s*f.near j
  bPower := f.d j - s*f.far j
  level := 1
  base := f.d j - s*f.far j - 2

/-- Construction for frame used in `ArithmeticIntersections.Measurements.Vertical.Loom.Good.frame`, `ArithmeticIntersections.Measurements.Vertical.Loom.frameAt`. -/
def frame : Pad J where
  name := e
  port := f.port s
  time := 0
  center := f.d

/-- Construction for frame used in `ArithmeticIntersections.Measurements.Vertical.Cloth.upgrade`. -/
def frameAt (b : ℝ) (d : J → ℝ) : Pad J :=
  { (f.frame s e).tax b with center := d }

variable {f s}

lemma Good.near_pos (h : f.Good) (j) : 0 < f.near j := by
  unfold near
  split
  · assumption
  · exact neg_pos.mpr ((h.out j).resolve_left ‹_›)

lemma Good.near_lt (h : f.Good) (j) : f.near j < f.far j := by
  unfold near far
  split
  · exact h.lt j
  · exact neg_lt_neg (h.lt j)

lemma active {t : ℝ} (j) (ht : |t| < s) : (f.port s j).Active t := by
  rw [Port.Active,Port.lo,Port.hi]
  simp only [port]
  obtain ⟨a,b⟩ := abs_lt.mp ht
  split <;> simp [a,b]

lemma Good.frame (h : f.Good) (hs : 0 < s) : (f.frame s e).Good := by
  have hrow (j) : f.d j < (f.port s j).bRow :=
    lt_add_of_pos_right _ (mul_pos hs (h.near_pos j))
  have hlt (j) : (f.port s j).bPower < (f.port s j).bRow :=
    (sub_lt_self _ (mul_pos hs ((h.near_pos j).trans (h.near_lt j)))).trans (hrow j)
  have ha (j) : (f.port s j).Active 0 := active _ (by simpa)
  have he (j) : (f.port s j).base + 2 = (f.port s j).bPower := sub_add_cancel ..
  exact ⟨fun j => ⟨ha j,(he j).trans_le (hlt j).le,(he j).le⟩,ha,hlt,hrow⟩

end Loom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
