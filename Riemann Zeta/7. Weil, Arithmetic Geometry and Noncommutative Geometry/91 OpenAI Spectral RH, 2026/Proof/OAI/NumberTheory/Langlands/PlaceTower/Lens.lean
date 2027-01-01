-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.ArithmeticGeometry.Langlands.CpUnram.CpFrame
public import OAI.NumberTheory.Langlands.PlaceTower

/-!
# Unramified lift of sector embeddings
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Witt.Laurent.PAdic

namespace PlaceTower

open ArithmeticGeometry.Langlands

variable (P : PlaceTower) (E : GField) {p : Nat.Primes} (v : AbovePrime E p)

/-- Unramified lift of a sector embedding. -/
structure Lens where
  /-- Field of `Lens` with type `v.val.Comp →ₐ[ℚ_[p.val]] CpUnram p.val`. See `PlaceTower.Lens.fr`. -/
  nr : v.val.Comp →ₐ[ℚ_[p.val]] CpUnram p.val
  iso : Isometry nr
  theta (x : E) : CpUnram.theta p.val (nr (algebraMap _ _ x)) =
    algebraMap _ (Cp p.val) (P.cast E v x)
  frob (x : E) : Witt.Laurent.frob (nr (algebraMap _ _ x)) =
    nr (algebraMap _ _ (v.val.arFrob ℚ x))

variable {P E v}

instance : Subsingleton (Lens P E v) where
  allEq a b := by
    have : a.nr = b.nr := by
      ext x
      induction x using v.val.toPlace.denseRange.induction_on with
      | hp => exact isClosed_eq a.iso.continuous b.iso.continuous
      | ih x => exact (CpUnram.theta p.val).injective ((a.theta x).trans (b.theta x).symm)
    cases a; cases b; congr

/-- In lens, `fr` denotes `(CpUnram.toFrame p.val).comp L.nr`. See `ArithmeticShtukas.Pulse.Lines.eye_eq`, `ArithmeticShtukas.Pulse.Lines.eye`. -/
def Lens.fr (L : Lens P E v) : v.val.Comp →ₐ[ℚ_[p.val]] Witt.Frame p.val (Tilt p.val (Cp p.val)) :=
  (CpUnram.toFrame p.val).comp L.nr

/-- Conditions for lens with fields `exists_lens`. See `ArithmeticShtukas.Pulse.studio`, `PlaceTower.lens`. -/
class LensAPI : Prop where
  exists_lens (P : PlaceTower) (E : GField) {p : Nat.Primes}
    (v : AbovePrime E p) (h : v.val.ramIdx ℚ = 1) : Nonempty (Lens P E v)

/-- In lens, `lens` denotes `(LensAPI.exists_lens P E v h).some`. -/
def lens [LensAPI] (P : PlaceTower) (E : GField) {p : Nat.Primes}
    (v : AbovePrime E p) (h : v.val.ramIdx ℚ = 1) : Lens P E v :=
  (LensAPI.exists_lens P E v h).some

end PlaceTower

end OAI.NumberTheory.Langlands
