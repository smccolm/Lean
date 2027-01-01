-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.DewSampling
public import OAI.NumberTheory.Langlands.AbelArray

/-! Transfer interface from copies in neutrals to wire arrays. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Arith Separation
open scoped Ac NNRat

variable {I : Type} {c : Clock I} (s : Snow c)
  {R : Arith} [Full R] [LengthComplete R.N]
  (J : Ribbon R.B)

/-- In cable, `port` denotes `H.obj.tensor (glass c s.i J a)`. See `ArithmeticIntersections.Measurements.Mist.Cable.ok`, `ArithmeticIntersections.Measurements.Mist.Cable.jump`. -/
abbrev port (H : R.Spectator) (a : ℚ≥0) :=
  H.obj.tensor (glass c s.i J a)

/-- Data for cable with fields including `H`, `feed`. See `ArithmeticIntersections.Measurements.Mist.Cable.ok`, `ArithmeticIntersections.Measurements.Mist.unitCable`. -/
structure Cable (E : R.N) where
  /-- Field of `Cable` with type `R.Spectator`. See `ArithmeticIntersections.Measurements.Mist.Cable.ok`, `ArithmeticIntersections.Measurements.Mist.Cable.emit`. -/
  H : R.Spectator
  /-- Field of `Cable` with type `s.Slot a n →`. See `ArithmeticIntersections.Measurements.Mist.Cable.atSlot`, `ArithmeticIntersections.Measurements.Mist.Cable.dot`. -/
  feed {a n} : s.Slot a n →
    RankHom (Sb (copies (Words s.L n) E)) (port s J H a).Cut
  mass a : (port s J H a).rank = 1
  lit {a n} (t : s.Slot a n) x : (port s J H a).Clear (feed t x)
  works {q : Nozzle c} {n k} (w : s.Socket q n k) :
    ∃ e : IsoA ((glass c s.i J q.a).gen ⊗ₒ (glass c s.i J q.b).gen)
        (glass c s.i J (q.a+q.b)).gen,
      e.hom = tap s.i J q ∧
      (∀ x, (H.obj.gen ◁ₐ e.hom).push (R.wireSys.rkCyl12 _ (feed w.left x)) =
        feed w.result (w.target.onCut
          (x.tile ((wordsAdd s.L n k).trans (Equiv.prodComm ..))))) ∧
      ∀ y, (H.obj.gen ◁ₐ e.hom).push (R.wireSys.rkCyl13 _ (feed w.right y)) =
        feed w.result (w.target.onCut (y.tile (wordsAdd s.L n k)))

/-- Predicate for cable used in `ArithmeticIntersections.Measurements.Mist.hasCable`, `ArithmeticIntersections.Measurements.Mist.CanSample.of_cable`. -/
def HasCable : Prop :=
  ∀ {I : Type} {c : Clock I} (s : Snow c)
    {R : Arith} [Full R] [LengthComplete R.N] {J : Ribbon R.B}, J.Valid →
    ∀ E : R.N, 0 < len R.N E → Nonempty (Cable s J E)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
