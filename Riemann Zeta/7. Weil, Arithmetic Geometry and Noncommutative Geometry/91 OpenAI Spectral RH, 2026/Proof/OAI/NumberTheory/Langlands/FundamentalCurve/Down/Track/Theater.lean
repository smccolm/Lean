-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cam
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.House

/-!
# Theater

Putting a house of ports to use in the trimmed limit via a path to Raw.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ArithmeticIntersections Arith Spindle
open scoped Ac

variable {I : Type} {U : UFrame I}
variable {R T L : Arith} {m : Map T L}
variable [Serre.Available.{0}]

/-- Route to Raw via `under` inverse. -/
structure Track (l : ALim U (fun _ => R) m) where
  /-- Field of `Track` with type `TFun T.G (Raw U R)`. See `FundamentalCurve.Down.Track.send_e`, `FundamentalCurve.Down.Track.pre_iff`. -/
  g : TFun T.G (Raw U R)
  /-- Field of `Track` with type `TI m.gT (g.seq l.under)`. See `FundamentalCurve.Down.Track.boat`. -/
  cycle : TI m.gT (g.seq l.under)
  tight : g.toAF.Scales 1

namespace Track
variable {l : ALim U (fun _ => R) m} (r : Track l)

/-- Construction for theater used in `FundamentalCurve.Down.Track.send_e`, `FundamentalCurve.Down.Track.boat_plus`. -/
@[instance_reducible]
def boat {X} (c : Cam r.g X) : Boat l X where
  B := c.bundle
  e := (r.cycle.app _).trans (l.under.iso c.lens.i)

variable [R.NeutralTensor]
variable {H : Type} [Group H] {D : R.wires.SubRightAct (TimeGroup H)}
variable {v : Place R} (p : House l D v)

/-- In theater, `Visit` denotes `Cam r.g (amber U R X)`. See `FundamentalCurve.Down.Track.Fit.plus`, `FundamentalCurve.Down.Track.plays_iff`. -/
abbrev Visit (X) := Cam r.g (amber U R X)

/-- In theater, `Fit` denotes `p.Suits (r.boat c) a`. See `FundamentalCurve.Down.Track.Fit.plus`, `FundamentalCurve.Down.Track.fit_tensor`. -/
def Fit {X} (a : Port D X) (c : r.Visit X) : Prop :=
  p.Suits (r.boat c) a

/-- A valid port available for all moves. -/
structure Seat (D : R.wires.SubRightAct (TimeGroup H))
    (cost : I → ℝ) (X : Clear U R) where
  /-- Field of `Seat` with type `Port D X`. See `FundamentalCurve.Down.Concert.roll`, `FundamentalCurve.Down.Show.Book.seat`. -/
  a : Port D X
  valid : a.Valid
  fee : a.c = cost

variable {r p}

/-- In theater, `idle` denotes `p.lawn h`. See `FundamentalCurve.Down.FilmCan.same`, `FundamentalCurve.Down.Backstage.edge`. -/
def Fit.idle {X} {c : r.Visit X} (h : r.Fit p (.idle D X) c) :=
  p.lawn h

variable {cost : I → ℝ}
variable (p)

/-- In theater, `showing` denotes `p.bridge a.valid a.fee hz h`. See `FundamentalCurve.Down.Seats.Slide.bridge`. -/
def Seat.showing {X} (a : Seat D cost X)
    {ζ} (hz : Paced U ζ) {c : r.Visit X} (h : r.Fit p (a.a.run ζ) c) :=
  p.bridge a.valid a.fee hz h

/-- There is an integral pin-thread. -/
def Plays {X Y : Clear U R} (x : r.Visit X) (y : r.Visit Y) (f : Mor X Y) : Prop :=
  ∃ g, x.send y g = (amber U R).map f

variable (r)

/-- Venue rules. `lift` and `spotlight` use House relation and spectator laws.
By House degrees the pin-thread guarantees graph finite. -/
structure Venue : Prop where
  has {X} (a : Port D X) : a.Valid → ∃ x, r.Fit p a x
  tensor {X Y} {a : Port D X} {b : Port D Y} {x y} :
    r.Fit p a x → r.Fit p b y → r.Fit p (a.tensor b) (x.tensor y)
  lawn {X} {x : r.Visit X} (h : r.Fit p (.idle D X) x) (K : Sb (X ⊗ₒ X))
      (W : (x.bundle.tensor x.bundle).Cut) :
    (x.tensor x).lens.cut W = (amber U R).sub K →
      ∃ Z : ∀ i, Sb ((X.rep i) ⊗ₒ (X.rep i)),
        (h.idle.tensor h.idle).Cut (fun i => R.nGen.sub (Z i)) W
  lift {cost : I → ℝ} {X Y} (a : Seat D cost X) (b : Seat D cost Y) (f : Mor X Y) :
    (∃ x y, r.Fit p a.a x ∧ r.Fit p b.a y ∧ Plays x y f) →
    ∃ u : ∀ i, RelA (a.a.y i).gen (b.a.y i).gen,
      ∀ {ζ} (hz : Paced U ζ) {x y} (hx : r.Fit p (a.a.run ζ) x) (hy : r.Fit p (b.a.run ζ) y)
        (g), x.send y g = (amber U R).map f →
          (Seat.showing p a hz hx).Lifts (Seat.showing p b hz hy)
            (fun i => (shipping D v cost ζ i).g.relMap (u i)) g
  spotlight {cost : I → ℝ} {X P} (a : Seat D cost X) {z : r.Visit P}
      (k : r.Fit p (.idle D P) z) (f : Mor (X ⊗ₒ P) (X ⊗ₒ P)) :
    (∃ x, r.Fit p a.a x ∧ Plays (x.tensor z) (x.tensor z) f) →
    ∃ u : ∀ i, RelA
        ((a.a.y i).tensor ((res D).F.bundle (P.rep i))).gen
        ((a.a.y i).tensor ((res D).F.bundle (P.rep i))).gen,
      ∀ {ζ} (hz : Paced U ζ) {x} (hx : r.Fit p (a.a.run ζ) x)
        (g), (x.tensor z).send (x.tensor z) g = (amber U R).map f →
          ((Seat.showing p a hz hx).tensor k.idle).Lifts
            ((Seat.showing p a hz hx).tensor k.idle)
            (fun i => (rotateShip D v cost ζ i).rotate _ _ _ _ (u i)) g

end Track
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
