-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Lace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuCovariance

/-!
# Survey interface

For the weak fee assumption: seam estimates on sparse samples.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {S : Space}

/-- Epoch and two strips giving a rectangle. -/
structure Vote (G ι : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] where
  /-- Field of `Vote` with type `ι`. See `ArithmeticIntersections.Packet.Slots.draw_menu`, `ArithmeticIntersections.Packet.Slots.MDS.draw_cut`. -/
  i : ι
  /-- Field of `Vote` with type `Strip G`. See `ArithmeticIntersections.Packet.Slots.draw_menu`, `ArithmeticIntersections.Packet.Forum.Wall.estimate`. -/
  s : Strip G
  /-- Field of `Vote` with type `Strip G`. See `ArithmeticIntersections.Packet.Slots.draw_menu`, `ArithmeticIntersections.Packet.Forum.Wall.estimate`. -/
  t : Strip G

namespace Slots

variable (A : Slots G ι S) (P Q : Chart G ι)

/-- In survey, `piece` denotes `A.tile P Q v.i v.s v.t`. See `ArithmeticIntersections.Packet.Slots.draw_le`, `ArithmeticIntersections.Packet.Slots.has_piece`. -/
def piece (v : Vote G ι) : Cut S := A.tile P Q v.i v.s v.t

/-- Span of rectangles in the box. -/
def draw (u : Set (Vote G ι)) : Cut S :=
  (A.box P Q).lo ⊔ Cut.span (fun v : u => A.piece P Q v)

variable [LinearOrder ι] {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

/-- A sample for comparing two charts across a seam.
The mass-scaled access inequality is for use in visibility sweeps. -/
structure Ballot (b : Band l z f m) (σ : α → ι) where
  escape : Tendsto σ l atBot
  /-- Field of `Ballot` with type `α → Set (Vote G ι)`. See `ArithmeticIntersections.Packet.Slots.Ballot.flat`, `ArithmeticIntersections.Packet.Slots.Ballot.draw_cut`. -/
  votes : α → Set (Vote G ι)
  early (a) (v) : v ∈ votes a → v.i < σ a
  lace : A.Lace P Q b (fun a => A.draw P Q (votes a)) False
  /-- Field of `Ballot` with type `α → ℝ`. -/
  tax : α → ℝ
  nonneg (a) : 0 ≤ tax a
  small : Tendsto (fun a => tax a / m a) l (𝓝 0)
  access : ∀ᶠ a in l, ∀ X Y i (s t : Strip G), Test (f a) s t →
    ∀ g : Profile G, g ≤ s.profile →
      (A.rect (P.cut X) (Q.cut Y) (.single i g) (.single i t.profile)).gap
        (A.draw (P.cut X) (Q.cut Y) (votes a)) ≤ tax a * g.mass

/-- Samples for arbitrary seams and residual charts. -/
structure Survey : Prop where
  mds : A.MDS
  mobile : A.Mobile
  covariant : A.Covariant
  ballot {P Q : Chart G ι} (sep : P.wire ≠ Q.wire)
      {α : Type} {l : Filter α} [l.NeBot] {z f m} (b : Band l z f m)
      {σ : α → ι} (escape : Tendsto σ l atBot) :
    Nonempty (A.Ballot P Q b σ)

end Slots

/-- Conditions for survey with fields `survey`. -/
class SurveyTheory : Prop where
  survey {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
      {S : Space} (T : Forum G ι S) (w : T.Weak) (d : T.Indisc) :
    T.slots.Survey

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
