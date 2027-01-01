-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Yield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Readout
public import OAI.NumberTheory.Langlands.RenewalTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Rel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post

/-! # Services for carriage -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I} {T : Arith} {a : Passage U (fun _ => R) T}

/-- Renewal viewpoint, with the adjustment of width origin. -/
structure Depot (_ : Passage U (fun _ => R) T) (_ : Kit l m) where
  /-- Field of `Depot` with type `R.Place`. See `FundamentalCurve.Voucher.Depot.Ticket.carries`, `FundamentalCurve.Voucher.Depot.ground`. -/
  v : R.Place
  /-- Field of `Depot` with type `I → ℝ`. See `FundamentalCurve.Voucher.Depot.cap`, `FundamentalCurve.Voucher.Depot.wide`. -/
  c : I → ℝ
  tall : Tendsto c U.f atTop

namespace Depot

variable {k : Kit l m} (d : Depot a k)

/-- In coach, `ground` denotes `m.twist false d.v (d.c i)`. See `FundamentalCurve.Voucher.Depot.cap`, `FundamentalCurve.Voucher.Depot.issue`. -/
abbrev ground (i) := m.twist false d.v (d.c i)
/-- In coach, `mail` denotes `J (w + d.c i) f`. See `FundamentalCurve.Voucher.Depot.On.touch`, `FundamentalCurve.Voucher.Depot.rank_mail`. -/
abbrev mail (w) (f) (i) := J (w + d.c i) f

/-- Data for coach with fields including `body`, `core`. See `FundamentalCurve.Voucher.Depot.On.rank`, `FundamentalCurve.Voucher.Depot.Lift.ker`. -/
structure Coach where
  /-- Field of `Coach` with type `I → m.H.Bundle`. See `FundamentalCurve.Voucher.Depot.On.touch`, `FundamentalCurve.Voucher.Depot.On.trace`. -/
  body : I → m.H.Bundle
  /-- Field of `Coach` with type `T.Bundle`. See `FundamentalCurve.Voucher.Depot.On.rank`, `FundamentalCurve.Voucher.Depot.Lift.ker`. -/
  core : T.Bundle
  /-- Field of `Coach` with type `Bridge a (Post.bundles d.ground body) core`. See `FundamentalCurve.Voucher.Depot.capacity`, `FundamentalCurve.Voucher.Depot.Coach.pair`. -/
  base : Bridge a (Post.bundles d.ground body) core
  /-- Field of `Coach` with type `ℝ → Profile G → T.Bundle`. See `FundamentalCurve.Voucher.Depot.Coach.pair_rad`, `FundamentalCurve.Voucher.Depot.Coach.pair_res`. -/
  slot : ℝ → Profile G → T.Bundle
  /-- Field of `Coach` with type `l.SlotOK 0 f) :`. See `FundamentalCurve.Voucher.Depot.On.touch`, `FundamentalCurve.Voucher.Depot.Lift.slot_eq`. -/
  pay (w) {f} (hf : l.SlotOK 0 f) :
    Bridge a (Post.bundles (d.mail w f) body) (slot w f)
  /-- Field of `Coach` with type `∀ i, Cert k (body i)`. See `FundamentalCurve.Voucher.Depot.capacity`, `FundamentalCurve.Voucher.Depot.On.paper_left`. -/
  q : ∀ i, Cert k (body i)
  err (w) : Tendsto (fun i => (q i).err (w + d.c i)) U.f (𝓝 0)

lemma wide (w) : ∀ᶠ i in U.f, 0 ≤ w + d.c i :=
  (d.tall.eventually (eventually_ge_atTop (-w))).mono (fun _ h => by linarith)

variable {d}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

namespace Coach

variable (X : d.Coach)

/-- In coach, `res` denotes `(X.pay w hf).mor (X.pay w hg) (fun i => (X.q i).res _ _ _)`. See `FundamentalCurve.Voucher.Depot.Coach.pair_res`, `FundamentalCurve.Voucher.Depot.Coach.Track.res`. -/
def res (w) (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) :
    Mor (X.slot w f).obj (X.slot w g).obj :=
  (X.pay w hf).mor (X.pay w hg) (fun i => (X.q i).res _ _ _)

/-- In coach, `rad` denotes `(X.pay u hf).mor (X.pay w hf) (fun i => (X.q i).rad p _ _ _)`. See `FundamentalCurve.Voucher.Depot.Coach.pair_rad`, `FundamentalCurve.Voucher.Depot.Coach.Track.rad`. -/
def rad (p : Nat.Primes) (u w) (hf : l.SlotOK 0 f) :
    Mor (X.slot u f).obj (X.slot w f).obj :=
  (X.pay u hf).mor (X.pay w hf) (fun i => (X.q i).rad p _ _ _)

/-- In coach, `paper` denotes `(X.q i).paper (w + d.c i)`. See `FundamentalCurve.Voucher.Depot.On.touch`, `FundamentalCurve.Voucher.Depot.On.trace`. -/
abbrev paper (w) (i) := (X.q i).paper (w + d.c i)

end Coach

/-- Data for coach with fields `tape`, `bridge`. See `FundamentalCurve.Voucher.Depot.On.rank`, `FundamentalCurve.Voucher.Depot.On.touch`. -/
structure On (X : Coach d) (w : ℝ) where
  /-- Field of `On` with type `T.Bundle`. See `FundamentalCurve.Voucher.Depot.On.rank`, `FundamentalCurve.Voucher.Depot.On.touch`. -/
  tape : T.Bundle
  /-- Field of `On` with type `Bridge a (X.paper w) tape`. See `FundamentalCurve.Voucher.Depot.On.touch`, `FundamentalCurve.Voucher.Depot.On.trace`. -/
  bridge : Bridge a (X.paper w) tape

/-- Data for coach with fields `core`, `rel`. See `FundamentalCurve.Voucher.Depot.Lift.ker`, `FundamentalCurve.Voucher.Depot.Lift.rad`. -/
structure Lift (X Y : d.Coach) where
  /-- Field of `Lift` with type `Mor X.core.obj Y.core.obj`. See `FundamentalCurve.Voucher.Depot.Lift.ker`, `FundamentalCurve.Voucher.Depot.Lift.same`. -/
  core : Mor X.core.obj Y.core.obj
  /-- Field of `Lift` with type `RelSeq X.body Y.body`. See `FundamentalCurve.Voucher.Depot.Lift.render`, `FundamentalCurve.Voucher.Depot.Lift.slot_eq`. -/
  rel : RelSeq X.body Y.body
  lifts : X.base.Lifts Y.base (Post.rel d.ground rel) core

variable {X Y : d.Coach}

namespace Lift

/-- Conditions for coach with fields `lifts`. See `FundamentalCurve.Voucher.Depot.Lift.slot_shows`, `FundamentalCurve.Voucher.Depot.Lift.exists_show`. -/
structure Shows (h : Lift X Y) (hf : l.SlotOK 0 f)
    (α : Mor (X.slot w f).obj (Y.slot w f).obj) : Prop where
  lifts : (X.pay w hf).Lifts (Y.pay w hf) (Post.rel (d.mail w f) h.rel) α

end Lift

/-- In coach, `ev` denotes `t.bridge.mor (X.pay w hf) (fun i => (X.q i).ev _ _)`. See `FundamentalCurve.Voucher.Depot.On.touch`, `FundamentalCurve.Voucher.Depot.On.pair_ev`. -/
def On.ev (t : On X w) (hf : l.SlotOK 0 f) :
    Mor t.tape.obj (X.slot w f).obj :=
  t.bridge.mor (X.pay w hf) (fun i => (X.q i).ev _ _)

/-- In coach, `Lit` denotes `∃ (f : Profile G) (hf : l.SlotOK 0 f), (t.ev hf).Monic`. See `FundamentalCurve.Voucher.Depot.On.Lit.withWire`, `FundamentalCurve.Voucher.Depot.Ticket.lit`. -/
def On.Lit (t : On X w) : Prop :=
  ∃ (f : Profile G) (hf : l.SlotOK 0 f), (t.ev hf).Monic

/-- Predicate for coach used in `FundamentalCurve.Voucher.Depot.Lift.render`, `FundamentalCurve.Voucher.Depot.Lift.Plays.eq`. -/
def Lift.Plays (h : Lift X Y) (t : On X w) (u : On Y w)
    (β : Mor t.tape.obj u.tape.obj) : Prop :=
  ∀ {f} (hf : l.SlotOK 0 f) (α : Mor (X.slot w f).obj (Y.slot w f).obj),
    h.Shows hf α → t.ev hf ≫ₐ α = β ≫ₐ u.ev hf

end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
