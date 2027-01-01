-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Par
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Bill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album

/-! The mirror stop policy.
A token identifies a sequence of plates, i.e. choices of a pair
of probes (an isotope plane) in backing grids on a Sheet,
with a scale denominator. A ride authorizes a flag and labels if
along each integer direction the strike prices on these plates
approach the rates predicted by the labels, with bounded overall
variance cost.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Spindle
open Code hiding Plane
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open Topology
variable {W : Bank N}



/-- In plate, `Axis2` denotes `Fin 2 → ℤ`. See `FundamentalCurve.Mirror.cost`, `FundamentalCurve.Mirror.leaf`. -/
abbrev Axis2 := Fin 2 → ℤ

/-- In plate, `way` denotes `fun i => p i`. See `FundamentalCurve.Mirror.leaf`, `FundamentalCurve.Mirror.Plate.rides`. -/
def way (p : Axis2) : Plane := fun i => p i

/-- Data for plate with fields including `a`, `n`. See `FundamentalCurve.Mirror.cost`, `FundamentalCurve.Mirror.Plate.arm`. -/
structure Plate (W : Bank N) (s : Sheet S X) where
  /-- Field of `Plate` with type `Mantle Axis2 s`. See `FundamentalCurve.Mirror.Plate.par`, `FundamentalCurve.Mirror.Plate.zoom`. -/
  a : Mantle Axis2 s
  /-- Field of `Plate` with type `ℤ`. See `FundamentalCurve.Mirror.Plate.arm`, `FundamentalCurve.Mirror.Plate.par`. -/
  n : ℤ
  backed : a.Backed W
  iso : a.Iso
  ne : n ≠ 0

instance (d : Plate W s) : NeZero d.n := ⟨d.ne⟩

/-- In plate, `par` denotes `d.a.room.par d.n`. See `FundamentalCurve.Mirror.Plate.arm`, `FundamentalCurve.Mirror.Plate.pair`. -/
abbrev Plate.par (d : Plate W s) := d.a.room.par d.n

/-- In plate, `Roll` denotes `ℕ → Plate W s`. See `FundamentalCurve.Mirror.Pocket.pay`, `FundamentalCurve.Mirror.Rides.mean`. -/
abbrev Roll (W : Bank N) (s : Sheet S X) := ℕ → Plate W s

/-- Construction for plate used in `FundamentalCurve.Mirror.Rides.mean`, `FundamentalCurve.Mirror.Rides.pair`. -/
def Rides (r : Roll W s) {n : ℕ} (F : FlagChain (Sb X) n) (t : Fin n → Triple)
    (w : Plane → ℝ) :=
  (∀ x, 0 ≤ w x) ∧
  ∀ p, ∃ (f : ℕ → Fin n → ℝ) (c : ℕ → ℝ),
    Tendsto f atTop (𝓝 (fun i => diag (t i) (way p))) ∧

    Tendsto c atTop (𝓝 (w (way p))) ∧
    ∀ k, Bill ((r k).par p) F.lo F.hi (f k) (c k)

variable (S) in
/-- Construction for plate used in `FundamentalCurve.Mirror.Pocket.pay`, `FundamentalCurve.Mirror.Pocket.idle`. -/
@[instance_reducible] def catalog (W : Bank N) : Album S where
  Token := Roll W
  rides r := Rides r

variable (S) in
/-- Construction for plate used in `FundamentalCurve.Mirror.catalog_valid`. -/
def Change (W : Bank N) :=
  ∀ j, ∃ (X : C) (s : Sheet S X) (r : Roll W s),
    (catalog S W).Coin r 0 ∧ (catalog S W).Coin r (Pi.single j 1)

lemma Plate.rides (d : Plate W s) {n} {F : FlagChain (Sb X) n} {t : Fin n → Triple}
    {w : Plane → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : ∀ p, Bill (d.par p) F.lo F.hi (fun i => diag (t i) (way p)) (w (way p))) :
    Rides (fun _ => d) F t w :=
  ⟨hw,fun _ => ⟨_,_,tendsto_const_nhds,tendsto_const_nhds,fun _ => h _⟩⟩


end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
