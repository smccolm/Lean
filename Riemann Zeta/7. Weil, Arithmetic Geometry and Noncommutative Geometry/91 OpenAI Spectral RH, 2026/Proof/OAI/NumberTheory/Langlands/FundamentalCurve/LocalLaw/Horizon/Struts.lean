-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Bony
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Badge
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The strut triangle

Local coordinate interface for the equality argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Vertices ordered 0 < 1 < 2. -/
abbrev Vertex := Fin 3

/-- Reference radii. -/
def refR (i : Vertex) : ℝ := i.val + 1

lemma refR_pos (i : Vertex) : 0 < refR i := by unfold refR; positivity
lemma refR_mono : StrictMono refR := by
  intro i j h
  exact add_lt_add_left (by exact_mod_cast (show i.val < j.val from h)) _

/-- Log-radius and angular coordinates. -/
abbrev Stage (G : Type) [Group G] [TopologicalSpace G] :=
  Vertex → ℝ × LieAlg G

/-- In struts, `radius` denotes `refR i * Real.exp (x i).1`. See `FundamentalCurve.LocalLaw.Horizon.exp_logR`, `FundamentalCurve.LocalLaw.Horizon.radius_zero`. -/
def radius (i : Vertex) (x : Stage G) : ℝ :=
  refR i * Real.exp (x i).1

/-- In struts, `Loc` denotes `Option (oidx G)`. See `FundamentalCurve.LocalLaw.Horizon.cut_pair`, `FundamentalCurve.LocalLaw.Horizon.axis_none`. -/
abbrev Loc (G : Type) [Group G] [TopologicalSpace G] :=
  Option (oidx G)

/-- In struts, `Index` denotes `Vertex × Loc G`. See `FundamentalCurve.LocalLaw.Horizon.pair_flip`, `FundamentalCurve.LocalLaw.Horizon.spark_gen`. -/
abbrev Index (G : Type) [Group G] [TopologicalSpace G] :=
  Vertex × Loc G

/-- In struts, `drift` denotes `fun i => (‖v i‖^2,0)`. See `FundamentalCurve.LocalLaw.Horizon.spark_gen`, `FundamentalCurve.LocalLaw.Horizon.Strut.warm`. -/
def drift (G : Type) [Group G] [TopologicalSpace G] (v : Vertex → V) : Stage G :=
  fun i => (‖v i‖^2,0)

variable (G) in
/-- In struts, `radialAxis` denotes `Pi.single i (1,0)`. See `FundamentalCurve.LocalLaw.Horizon.axis_none`, `FundamentalCurve.LocalLaw.Horizon.latchMap_coord`. -/
def radialAxis (i : Vertex) : Stage G :=
  Pi.single i (1,0)

/-- In struts, `angleAxis` denotes `Pi.single i (0,y)`. See `FundamentalCurve.LocalLaw.Horizon.axis_some`, `FundamentalCurve.LocalLaw.Horizon.latchMap_coord`. -/
def angleAxis (i : Vertex) (y : LieAlg G) : Stage G :=
  Pi.single i (0,y)

variable (G) in
/-- Construction for struts used in `FundamentalCurve.LocalLaw.Horizon.cut_pair`, `FundamentalCurve.LocalLaw.Horizon.axis_none`. -/
def axis (p : Index G) : Stage G :=
  match p.2 with
  | none => radialAxis G p.1
  | some k => angleAxis p.1 (axes G k)

/-- Construction for struts used in `FundamentalCurve.LocalLaw.Horizon.motor_none`, `FundamentalCurve.LocalLaw.Horizon.motor_some`. -/
def motor (J : Wheel G V) (k : Loc G) : V →L[ℝ] V :=
  match k with
  | none => .id ℝ V
  | some i => J (axes G i)

/-- Coupled Hilbert velocities. -/
def cord (J : Wheel G V) (v : Vertex → V) (p : Index G) : V :=
  motor J p.2 (v p.1)

/-- Frame of left multiplication in angular coordinates. -/
structure Framed (B : Belt (Stage G)) : Prop where
  silk : Silk B 0
  at_zero : ∀ x, B 0 x = x
  height (x u) (i : Vertex) : (B x u i).1 = (u i).1
  slot_zero (x u) (i : Vertex) : u i = 0 → B x u i = 0
  curvature (u v) (i : Vertex) :
    (twist B 0 u v i).2 = -⁅(u i).2,(v i).2⁆

/-- Conditions for struts with fields including `silk`, `length`. See `FundamentalCurve.LocalLaw.Horizon.fire`, `FundamentalCurve.LocalLaw.Horizon.flat`. -/
structure Strut (B : Belt (Stage G)) (J : Wheel G V) (i j : Vertex)
    (d : Stage G → ℝ) : Prop where
  silk : Silk d 0
  length : ∀ᶠ x in 𝓝 0, radius j x - radius i x ≤ d x
  diag : ∀ᶠ x in 𝓝 0, (x i).2 = (x j).2 → d x = radius j x - radius i x
  pair : ∀ x y, x i = y i → x j = y j → d x = d y
  heat (g : G) : ∀ᶠ x in 𝓝 0, ∀ v : Vertex → V,
    gen B x (axis G) (cord (yaw J g) v) (drift G v) (fun x => (d x)⁻¹) = 0

/-- Triangle germ. -/
structure Struts (J : Wheel G V) where
  /-- Field of `Struts` with type `Belt (Stage G)`. See `FundamentalCurve.LocalLaw.Horizon.Struts.roll`, `FundamentalCurve.LocalLaw.Horizon.Struts.falls`. -/
  B : Belt (Stage G)
  frame : Framed B
  /-- Field of `Struts` with type `Stage G → ℝ`. See `FundamentalCurve.LocalLaw.Horizon.Struts.roll`, `FundamentalCurve.LocalLaw.Horizon.Struts.falls`. -/
  a : Stage G → ℝ
  /-- Field of `Struts` with type `Stage G → ℝ`. See `FundamentalCurve.LocalLaw.Horizon.Struts.roll`, `FundamentalCurve.LocalLaw.Horizon.Struts.falls`. -/
  b : Stage G → ℝ
  /-- Field of `Struts` with type `Stage G → ℝ`. See `FundamentalCurve.LocalLaw.Horizon.Struts.slack`. -/
  c : Stage G → ℝ
  first : Strut B J 0 1 a
  second : Strut B J 1 2 b
  long : Strut B J 0 2 c
  triangle : ∀ᶠ x in 𝓝 0, c x ≤ a x + b x

/-- Wrist construction via equality. -/
def Fold : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [LieAlgebra.IsSimple ℝ (LieAlg G)]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (J : Wheel G V), J ≠ 0 → Struts J → ∃ Q, Wrist J Q

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
