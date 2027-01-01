-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TwistMover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.AtSlot
public import OAI.NumberTheory.Langlands.ED.Mix.MixEvents
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post.PostMover

/-!
# Mixed slot formula with events

Extension of the vector step (`Mix.API`) used in alignment.
Keep track of degrees of each event, not just normalized pairings.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open Filter Topology

section
variable [Division] {I : Type} {U : UFrame I}
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G]
variable {S : Arith}
variable {e : Type} [Fintype e]

/-- Sequence data for an event formula. -/
structure Train (p : Passage U (fun _ => R) S) (m : PrimeMotion P G) (close : Bool)
    (d : Type) [Fintype d] (B : Diagram e S.B) (W : S.Bundle) (κ : Type) where
  /-- Field of `Train` with type `I → RelDiagram d (m.horiz close).R`. See `ED.Mix.Train.Hits.lands`, `ED.Mix.Train.Hits`. -/
  X : I → RelDiagram d (m.horiz close).R
  /-- Field of `Train` with type `I → RelDiagram e R`. See `ED.Mix.Train.Hits`, `ED.Mix.Train.excl`. -/
  Y : I → RelDiagram e R
  /-- Field of `Train` with type `Landing p Y B`. See `ED.Mix.Train.Hits`. -/
  ref : Landing p Y B
  /-- Field of `Train` with type `I → R.N`. See `ED.Mix.Train.Hits`, `ED.Mix.Train.excl`. -/
  wire : I → R.N
  /-- Field of `Train` with type `Bridge p (fun i => R.ofN (wire i)) W`. See `ED.Mix.Train.Hits`. -/
  bridge : Bridge p (fun i => R.ofN (wire i)) W
  /-- Field of `Train` with type `κ → Post.WithRel (m.horiz close).F (fun i => X i 0) (fun i => X i 0) wire wire`. See `ED.Mix.Train.Hits`, `ED.Mix.Train.cylinder`. -/
  left : κ → Post.WithRel (m.horiz close).F (fun i => X i 0) (fun i => X i 0) wire wire
  /-- Field of `Train` with type `κ →`. See `ED.Mix.Train.Hits`, `ED.Mix.Train.excl`. -/
  right : κ →
    RelSeq (fun i => (R.ofN (wire i)).tensor (Y i 0)) (fun i => (R.ofN (wire i)).tensor (Y i 0))

variable {p : Passage U (fun _ => R) S} {m : PrimeMotion P G} {close : Bool}
variable {d : Type} [Fintype d] {B : Diagram e S.B} {W : S.Bundle} {κ : Type}
variable (T : Train p m close d B W κ)

/-- Landing of the events at zeros and of the left family. -/
def Train.Hits {a : I → AddMap (m.horiz close).R R}
    (M : ∀ i, (a i).Mover (m.horiz close).F R.nInclT)
    (F : Frame d B W.inB κ) : Prop :=
  ∃ l : Landing p (fun i => (T.X i).post (a i)) F.A,
    (∀ j, ((l.bridge 0).tensor T.bridge).Lifts ((l.bridge 0).tensor T.bridge)
      (Post.rotate M (T.left j)) (F.p j)) ∧
    (∀ j, (T.bridge.tensor (T.ref.bridge 0)).Lifts (T.bridge.tensor (T.ref.bridge 0))
      (T.right j) (F.q j))
end

/-- Eventwise version of `Mix.API`. -/
class FrameAPI [Division] : Prop where
  compare
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I} [U.CI]
      {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {t : Tape P L}
      {S : Arith} {p : Passage U (fun _ => R) S} {s : Scalar S}
      {m : PrimeMotion P G} {l : t.Label G} (h : l.RunSetup m) (hs : s.Valid)
      {close : Bool} {d e : Type} [Fintype d] [Fintype e]
      (x : d → GaussRat) (y : e → GaussRat)
      {B : Diagram e S.B} (hb : s.Horizontal B) {W : S.Bundle} {κ : Type} [Fintype κ]
      (T : Train p m close d B W κ) (v : Place R) (c : I → ℝ)
      (w : ℝ) {g : Profile G} (hg : l.SlotOK 0 g)
      {F : Frame d B W.inB κ} (hf : F.Valid s)
      (slot : T.Hits (fun i => m.slotMover close l (w + c i) g) F)
      (u : κ → ℝ) (fee : κ → Bool → TimeGroup G → ℝ)
      (cont : ∀ j neg, Continuous (fee j neg))
      (moved : ∀ {z : I → TimeGroup G} {r}, Tendsto z U.f (𝓝 r) →
        IsCompact (closure (Set.range z)) →
        ∃ D : Frame d B W.inB κ, D.Valid s ∧
          T.Hits (fun i => m.movedMover close v (c i) (z i)) D ∧
          (∀ j, D.mass j = u j) ∧
          (∀ j neg, D.degree j (theta x y neg) = fee j neg r))
      (j : κ) :
    F.mass j = g.mass * u j ∧ ∀ neg,
      F.degree j (theta x y neg) =
        u j * (l.slotCost g + (w - g.mass) * g.moment) +
        ∫ z, g z * fee j neg z ∂TimeGroup.kappa G

end OAI.NumberTheory.Langlands.ED.Mix
