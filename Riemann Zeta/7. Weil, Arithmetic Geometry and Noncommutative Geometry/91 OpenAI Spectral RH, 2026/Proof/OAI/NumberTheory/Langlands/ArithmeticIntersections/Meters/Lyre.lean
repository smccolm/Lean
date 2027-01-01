-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.Scan
public import OAI.NumberTheory.Langlands.Requests

/-!
# Old charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith

/-- In lyre, `reed` denotes `⟨⟨_,c.g.hom⟩, ⟨_,c.g.inv⟩⟩`. See `ArithmeticIntersections.Meters.Office.of_plain`, `ArithmeticIntersections.Meters.Harp.lyre`. -/
@[instance_reducible] def Crate.reed {R : Arith} {v : R.Place} [v.Central] {A : R.Bundle}
    (c : Crate v A) : Reed (v.atL A.inB) :=
  ⟨⟨_,c.g.hom⟩, ⟨_,c.g.inv⟩⟩

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

/-- In lyre, `port` denotes `(B.prime p).atL A.asB.obj`. See `ArithmeticIntersections.Meters.Harp.Whole.val`, `ArithmeticIntersections.Meters.Harp.lift_voice`. -/
abbrev port (p : Nat.Primes) (A : Row B.R.Bs) :=
  (B.prime p).atL A.asB.obj

/-- In lyre, `Chord` denotes `ℕ → Crate (B.prime p) A.asB.bdl`. See `ArithmeticIntersections.Meters.Harp.move_map`, `ArithmeticIntersections.Meters.Harp.Ballad.law`. -/
abbrev Chord (p : Nat.Primes) (A : Row B.R.Bs) := ℕ → Crate (B.prime p) A.asB.bdl

/-- In lyre, `film` denotes `(h.stand L).film`. See `ArithmeticIntersections.Meters.Harp.pack`, `ArithmeticIntersections.Meters.Harp.voice`. -/
@[instance_reducible] def film := (h.stand L).film

/-- In lyre, `string` denotes `(r s).patch _ _`. See `ArithmeticIntersections.Meters.Harp.Whole.val`, `ArithmeticIntersections.Meters.Harp.Ballad.law`. -/
@[instance_reducible] def string (r : ℕ → Reed (port p A)) : (h.film L).Strip (L.inclR.row A) where
  patch s := (r s).patch _ _

/-- In lyre, `lyre` denotes `h.string L (fun s => (c s).reed)`. See `ArithmeticIntersections.Meters.Harp.move_map`, `ArithmeticIntersections.Meters.Harp.duet_patch`. -/
@[instance_reducible] def lyre (c : Chord p A) := h.string L (fun s => (c s).reed)

/-- In lyre, `strum` denotes `(h.stand L).frame (h.lyre L c)`. See `ArithmeticIntersections.Meters.Harp.atom_mark`, `ArithmeticIntersections.Meters.Harp.spread_pt`. -/
def strum (c : Chord p A) : (h.film L).charts (L.inclR.row A) :=
  (h.stand L).frame (h.lyre L c)

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
