-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Splice.Burst
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent

/-!
# Clock plan shape for synchronizing two ordinary wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Overt

open Splice
variable {I : Type}

/-- The two catalyst wires. -/
structure Duo (I : Type) where
  /-- Field of `Duo` with type `Block I`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.cut`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Duo.obj`. -/
  A : Block I
  /-- Field of `Duo` with type `Block I`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.cut`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Duo.obj`. -/
  B : Block I

namespace Duo

/-- In stroke, `energy` denotes `U.A.energy + U.B.energy`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Fail.tabs`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Promote.V`. -/
abbrev energy (U : Duo I) := U.A.energy + U.B.energy

/-- In stroke, `obj` denotes `U.A.obj C i ⊗ₒ U.B.obj C i`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Fail.bill`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Promote.path`. -/
abbrev obj (C : Ac.{0}) [Tensor C] (U : Duo I) (i) :=
  U.A.obj C i ⊗ₒ U.B.obj C i

/-- In stroke, `rack` denotes `(U.A.rack a).pair (U.B.rack a)`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Fail.bill`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Fail.tabs`. -/
abbrev rack {D H : Type} (U : Duo I) (a : H) : Rack I D H :=
  (U.A.rack a).pair (U.B.rack a)

/-- Conditions for stroke with fields `A`, `B`. -/
structure Valid (t : Timer I) (U : Duo I) : Prop where
  A : U.A.Valid t
  B : U.B.Valid t

end Duo

/-- Data for stroke with fields including `S`, `rateA`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.cut`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.clean`. -/
structure Stroke (J K : Label I) (U V : Duo I) where
  /-- Field of `Stroke` with type `Label I`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.cut`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.left`. -/
  S : Label I
  /-- Field of `Stroke` with type `ℝ`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.bill`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.left`. -/
  rateA : ℝ
  /-- Field of `Stroke` with type `ℝ`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.bill`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.right`. -/
  rateB : ℝ
  /-- Field of `Stroke` with type `I) : S i → J i → Matrix (V.A.box i).Ix (U.A.box i).Ix ℚ`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.left`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.step`. -/
  A (i : I) : S i → J i → Matrix (V.A.box i).Ix (U.A.box i).Ix ℚ
  /-- Field of `Stroke` with type `I) : S i → K i → Matrix (V.B.box i).Ix (U.B.box i).Ix ℚ`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.step`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.right`. -/
  B (i : I) : S i → K i → Matrix (V.B.box i).Ix (U.B.box i).Ix ℚ

variable {J K : Label I} {U V : Duo I}

namespace Stroke

variable (p : Stroke J K U V)

/-- In stroke, `left` denotes `⟨⟨U.A,V.A,p.rateA⟩,p.A⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.cut`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.step`. -/
abbrev left : Gate p.S J :=
  ⟨⟨U.A,V.A,p.rateA⟩,p.A⟩

/-- In stroke, `right` denotes `⟨⟨U.B,V.B,p.rateB⟩,p.B⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.cut`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.step`. -/
abbrev right : Gate p.S K :=
  ⟨⟨U.B,V.B,p.rateB⟩,p.B⟩

/-- Conditions for stroke with fields `small`, `left`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.Valid.legal`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke.Valid.cancel`. -/
structure Valid (t : Timer I) (ε : ℝ) (p : Stroke J K U V) : Prop where
  small : Small t p.S ε
  left : p.left.Valid t
  right : p.right.Valid t

/-- In stroke, `step` denotes `fun i l => ∑ᶠ s, p.left.map C i (p.A i s l.1) ⊗ₐ p.right.map C i (p.B i s l.2)`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Fail.tabs`. -/
abbrev step (C : Ac.{0}) [Tensor C] [QLinear C] (p : Stroke J K U V) :
    Step (J ×ₗ K) (U.obj C) (V.obj C) :=
  fun i l => ∑ᶠ s,
    p.left.map C i (p.A i s l.1) ⊗ₐ p.right.map C i (p.B i s l.2)

end Stroke

variable {C : Ac.{0}} [Tensor C]

/-- Bin using the two steps in order xy or yx. -/
inductive Path [QLinear C] (t : Timer I) (ε : ℝ) (z : I → ℝ) (U : Duo I) :
    Thread (J ×ₗ K) (U.obj C) → Prop where
  | xy {V : Duo I} {p : Stroke J K U V} {q : Stroke J K V U}
    (hp : p.Valid t ε) (hq : q.Valid t ε)
    (e : V.energy - U.energy = z) :
      Path t ε z U (xy (p.step C) (q.step C))
  | yx {V : Duo I} {p : Stroke J K V U} {q : Stroke J K U V}
    (hp : p.Valid t ε) (hq : q.Valid t ε)
    (e : U.energy - V.energy = z) :
      Path t ε z U (yx (p.step C) (q.step C))

variable [QLinear C]

/-- Data for stroke with fields including `U`, `valid`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.HasPlans`. -/
structure Plan (t : Timer I) (k : Kit C) (J K : Label I) (ε T : ℝ) (z : I → ℝ) where
  /-- Field of `Plan` with type `Duo I`. -/
  U : Duo I
  valid : U.Valid t
  /-- Field of `Plan` with type `ℕ`. -/
  n : ℕ
  /-- Field of `Plan` with type `Fin n → Thread (J ×ₗ K) (U.obj C)`. -/
  bin : Fin n → Thread (J ×ₗ K) (U.obj C)
  path (j) : Path t ε z U (bin j)
  /-- Field of `Plan` with type `Thread (J ×ₗ K) (U.obj C)`. -/
  err : Thread (J ×ₗ K) (U.obj C)
  covers : Covers t k (J ×ₗ K) (U.obj C) bin err T

/-- Construction for stroke used in `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.scatter`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.unstack`. -/
def HasPlans (t : Timer I) (k : Kit C) :=
  ∀ ⦃J K : Label I⦄, Modest t J → Modest t K →
    ∀ ⦃ε T z r⦄, 0 < ε → 0 < T → Rate t z r → Nonempty (Plan t k J K ε T z)

end Overt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
