-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.TapeMapLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation

/-!
# Preserving labels (statements)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith

/-- Conditions for label api with fields including `valid`, `slotK`. See `ArithmeticIntersections.TapeMap.Change.preserves`, `ArithmeticIntersections.TapeMap.Change.Slots.preserves`. -/
structure PreservesLabel
    {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S}
    {L} {t : Tape P L} {u : Tape Q L}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (l : t.Label G) (l' : u.Label G)
    (s : ∀ B w, (t.S B w).Cut → (u.S B w).Cut)
    (k : ∀ w, (t.T w).Cut → (u.T w).Cut) : Prop where
  valid : l'.Valid
  slotK (B w f) : l'.slotK B w f = s B w (l.slotK B w f)
  mask (B w d) : l'.mask B w d = s B w (l.mask B w d)
  kernel (w f) : l'.kernel w f = k w (l.kernel w f)
  regular {f} : l.Regular f → l'.Regular f
  separation : l.Separation → l'.Separation

/-- Data for label api with fields `map`, `amplify`. See `ArithmeticIntersections.TapeMap.labelProof`, `ArithmeticIntersections.TapeMap.LabelAPI.proved`. -/
class LabelAPI : Prop extends TapeAPI where
  map {R S : Arith} [Ambient R] [Ambient S]
    {P : PrimePlaces R} {Q : PrimePlaces S}
    {m : Map R S} {L} {t : Tape P L}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {l : t.Label G} :
    m.Matches P Q t.uses → t.Valid → l.Valid →
      PreservesLabel l (l.map m Q) (fun _ _ => m.g.sub) (fun _ => m.g.sub)

  amplify {R : Arith} [Ambient R] {P : PrimePlaces R}
    {A : R.Bundle} {L} {t : Tape P L}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {l : t.Label G} :
    A.Neutral → 0 < A.rank → t.Valid → l.Valid →
      PreservesLabel l (l.amplify A)
        (fun _ _ => (tLeft A.gen).sub) (fun _ => (tLeft A.gen).sub)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
