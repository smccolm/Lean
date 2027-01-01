-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReedPlay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lyre
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.HarpFits

/-!
# Old chart seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] in
lemma charge_old (A : Row B.R.Bs) (J : ℝ) (s : ℕ) :
    Film.charge (L.inclR.row A) J s = 0 := by
  change J * Real.log (Nat.card Unit) = 0
  simp

lemma string_zero (A : Row B.R.Bs) :
    h.string L (A := A) (fun _ => Reed.zero _) =
      (h.film L).origin (L.inclR.row A) := by
  unfold string Film.origin
  exact congrArg Film.Strip.mk (funext fun s => Reed.solo_zero ..)

/-- In string play, `silent` denotes `fun _ => Crate.origin ..`. See `ArithmeticIntersections.Meters.Harp.staff_zero`, `ArithmeticIntersections.Meters.Harp.lyre_silent`. -/
abbrev silent (p : Nat.Primes) (A : Row B.R.Bs) : Chord p A :=
  fun _ => Crate.origin ..

lemma lyre_silent (A : Row B.R.Bs) :
    h.lyre L (silent p A) = (h.film L).origin (L.inclR.row A) :=
  h.string_zero L A

/-- In string play, `Strings` denotes `ℕ → Reed (port p A)`. See `ArithmeticIntersections.Meters.Harp.Whole.val`, `ArithmeticIntersections.Meters.Harp.Ballad.law`. -/
abbrev Strings (p : Nat.Primes) (A : Row B.R.Bs) := ℕ → Reed (port p A)

/-- In string play, `Whole` denotes `∀ᶠ s in haze.f, Bundle.BoundedSlopes (r s).inlet.port ∧ Bundle.BoundedSlopes (r s).outlet.port`. See `ArithmeticIntersections.Meters.Harp.Whole.val`, `ArithmeticIntersections.Meters.Harp.Whole.good`. -/
abbrev Whole (_h : Harp B p N) (r : Strings p A) :=
  ∀ᶠ s in haze.f,
    Bundle.BoundedSlopes (r s).inlet.port ∧ Bundle.BoundedSlopes (r s).outlet.port

variable {h} {r t : Strings p A}

lemma Whole.good (hr : h.Whole r) :
    (h.string L r).Good :=
  hr.mono fun s hs => (r s).solo_good hs.1 hs.2

variable [Nontrivial N]

lemma Whole.val (hr : h.Whole r) (ht : h.Whole t) {J : ℝ} (hJ : 0 < J) :
    (h.string L r).val (aid _) (h.string L t) J =
      nlim haze scale (fun _ => 0)
        (fun s => (h.scene s).through (scale s * J) ((r s).inlet.f ≫ₐ (t s).outlet.f)) := by
  apply nlim.congr (.of_forall fun _ => charge_old ..)
  exact (hr.and ht).mono fun s hs => by
    rw [Film.Strip.raw, Film.Strip.block, Projection.map_aid]
    exact Reed.price_solo ((h.valid L).tariff s) (r s) (t s) hs.1.1 hs.2.2
      (mul_pos (scale_pos s) hJ).le

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
