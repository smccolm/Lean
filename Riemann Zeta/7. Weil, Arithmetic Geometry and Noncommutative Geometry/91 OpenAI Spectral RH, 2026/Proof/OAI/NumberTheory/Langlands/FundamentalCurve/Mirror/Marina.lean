-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle.Bearing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Lit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws

/-! Camera launches. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured N] [Measured C] [TensorMeasured C]
variable [LengthComplete N] [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]


variable {d Λ : Type} [Fintype d] [DecidableEq d]

/-- Raw camera before descent; powered by passive drives. -/
structure Kit (s : Sheet S X) (n : ℤ) (T : Λ → Matrix d d ℤ) where
  /-- Field of `Kit` with type `Mantle (d → ℤ) s`. See `FundamentalCurve.Mirror.Plate.arm`, `FundamentalCurve.Mirror.Skiff.Link.duet`. -/
  a : Mantle (d → ℤ) s
  iso : a.Iso
  /-- Field of `Kit` with type `Slider d X`. See `FundamentalCurve.Mirror.Kit.Emits`, `FundamentalCurve.Mirror.Skiff.Shields`. -/
  wind : Slider d X
  /-- Field of `Kit` with type `Λ → Slider d X`. See `FundamentalCurve.Mirror.Kit.Emits`, `FundamentalCurve.Mirror.Skiff.Shields`. -/
  slide : Λ → Slider d X
  gust : a.Drives n 1 wind
  spin (l) : a.Drives n (T l) (slide l)

/-- Construction for marina used in `FundamentalCurve.Mirror.Kit.launch`, `FundamentalCurve.Mirror.Fleet.focus`. -/
def Kit.Emits {n : ℤ} {T : Λ → Matrix d d ℤ} (k : Kit s n T) (c : Glass d Λ X) :=
  c.Valid T ∧ Glass.Port d c s ∧
    (∀ p, (k.a.room.ribbon p).Rollback (c.R p) n) ∧
    c.wind = k.wind ∧ c.slide = k.slide


/-- Conditions for marina with fields `launch`. See `FundamentalCurve.Mirror.marina`, `FundamentalCurve.Mirror.Fleet.lit`. -/
class Marina : Prop where
  launch {M : ModeAlg} {N C : Ac.{0}}
    [Tensor N] [Abel N] [Tensor C] [Abel C] [Measured N] [Measured C] [TensorMeasured C]
    [LengthComplete N] [LengthComplete C] [Space N] [Space C] [SpaceTensor C]
    {S : Stage M N C} [Wired S] {X : C} {s : Sheet S X}
    {d Λ : Type} [Fintype d] [DecidableEq d]
    {n : ℤ} [NeZero n] {T : Λ → Matrix d d ℤ}
    (L : S.Laws) (k : Kit s n T) : ∃ c, k.Emits c

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
