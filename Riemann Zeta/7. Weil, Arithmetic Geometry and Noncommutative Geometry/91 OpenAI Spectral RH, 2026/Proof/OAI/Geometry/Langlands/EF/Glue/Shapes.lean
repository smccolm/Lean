-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Assembly.API
public import OAI.Geometry.Langlands.EF.Shrink.API

/-!
# Ports for the diagonal identity
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

variable (s : Scale) (k : ℕ)

-- query, label (from tag removal), dial (shell setting), universal code
/-- In shapes, `QLane` denotes `Bool × s.Cost`. See `EF.Glue.xv_N`, `EF.Glue.align`. -/
abbrev QLane := Bool × s.Cost
/-- In shapes, `SLane` denotes `BitVec (s.tiny 12 / s.H)`. See `EF.Glue.xv_N`, `EF.Glue.align`. -/
abbrev SLane := BitVec (s.tiny 12 / s.H)
/-- In shapes, `ALane` denotes `Assembly.Setting s`. See `EF.Glue.xv_N`, `EF.Glue.align`. -/
abbrev ALane := Assembly.Setting s
/-- In shapes, `DLane` denotes `BitVec (s.tiny 4 / s.H - (1 + s.h^2))`. See `EF.Glue.xv_N`, `EF.Glue.assemble`. -/
abbrev DLane := BitVec (s.tiny 4 / s.H - (1 + s.h^2))

/-- In shapes, `Query` denotes `s.Lane → QLane s`. See `EF.Glue.con`, `EF.Glue.align`. -/
abbrev Query := s.Lane → QLane s
/-- In shapes, `Label` denotes `s.Lane → SLane s`. See `EF.Glue.con`, `EF.Glue.align`. -/
abbrev Label := s.Lane → SLane s
/-- In shapes, `Dial` denotes `s.Lane → ALane s`. See `EF.Glue.con`, `EF.Glue.align`. -/
abbrev Dial := s.Lane → ALane s
/-- In shapes, `Code` denotes `s.Lane → DLane s`. See `EF.Glue.con`, `EF.Glue.align`. -/
abbrev Code := s.Lane → DLane s

-- state p=(q,a,τ); its per-lane type
/-- In shapes, `State` denotes `Query s × Dial s × Label s`. See `EF.Glue.con`, `EF.Glue.target_tv`. -/
abbrev State := Query s × Dial s × Label s
/-- In shapes, `PLane` denotes `QLane s × ALane s × SLane s`. See `EF.Glue.xv_N`, `EF.Glue.assemble`. -/
abbrev PLane := QLane s × ALane s × SLane s

-- Payload per lane; exterior of page tensors per lane
/-- In shapes, `Payload` denotes `DLane s × PLane s`. See `EF.Glue.xv_N`, `EF.Glue.assemble`. -/
abbrev Payload := DLane s × PLane s
/-- In shapes, `Exterior` denotes `Assembly.Rail s k × Payload s`. See `EF.Glue.xv_N`, `EF.Glue.assemble`. -/
abbrev Exterior := Assembly.Rail s k × Payload s

/-- In shapes, `AxWord` denotes `s.Lane → BitVec (s.e / s.H)`. See `EF.Glue.Frame`. -/
abbrev AxWord := s.Lane → BitVec (s.e / s.H)
/-- In shapes, `Frame` denotes `(Fin k × Bool) → AxWord s`. See `EF.Glue.con`, `EF.Glue.G`. -/
abbrev Frame := (Fin k × Bool) → AxWord s

/-- In shapes, `Shell` denotes `Assembly.Kit s k (Payload s) β`. See `EF.Glue.con`, `EF.Glue.xv_N`. -/
abbrev Shell (β : Type) [Bits β] := Assembly.Kit s k (Payload s) β
/-- In shapes, `Layout` denotes `Page.Layout s (Exterior s k)`. See `EF.Glue.assemble`, `EF.Glue.G`. -/
abbrev Layout := Page.Layout s (Exterior s k)

/-- In shapes, `Coeff` denotes `Query s × Dial s × s.Cost → ℤ`. See `EF.Glue.align`, `EF.Glue.assemble`. -/
abbrev Coeff := Query s × Dial s × s.Cost → ℤ
/-- In shapes, `Fee` denotes `Label s × s.Cost → ℤ`. See `EF.Glue.align`, `EF.Glue.target_tv`. -/
abbrev Fee := Label s × s.Cost → ℤ

-- interface of universal tensor, per lane
/-- In shapes, `ULane` denotes `QLane s × PLane s`. See `EF.Glue.xv_N`, `EF.Glue.target_tv`. -/
abbrev ULane := QLane s × PLane s

-- the universal tensor, including code as open pins
/-- In shapes, `Board` denotes `(s.Lane → ULane s × DLane s) → ℤ`. See `EF.Glue.con`, `EF.Glue.xv_N`. -/
abbrev Board := (s.Lane → ULane s × DLane s) → ℤ

variable {s k}

/-- Construction for shapes used in `EF.Glue.U`, `EF.Glue.payload`. -/
def lanes : State s ≃ (s.Lane → PLane s) where
  toFun p l := (p.1 l, p.2.1 l, p.2.2 l)
  invFun x := (fun l => (x l).1, fun l => (x l).2.1, fun l => (x l).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- In shapes, `payload` denotes `(d l, lanes p l)`. See `EF.Glue.port`. -/
def payload (d : Code s) (p : State s) (l : s.Lane) : Payload s :=
  (d l, lanes p l)

/-- In shapes, `port` denotes `(fun i => r i l, payload d p l)`. See `EF.Glue.con`, `EF.Glue.G`. -/
def port (r : Frame s k) (d : Code s) (p : State s) (l : s.Lane) : Exterior s k :=
  (fun i => r i l, payload d p l)

/-- In shapes, `queryId` denotes `fun _ => (false, 0)`. -/
def queryId : Query s := fun _ => (false, 0)
/-- In shapes, `regular` denotes `fun _ => (true, j)`. See `EF.Glue.send`. -/
def regular (j : s.Cost) : Query s := fun _ => (true, j)

/-- In shapes, `wt` denotes `2 ^ s.exp j`. See `EF.Glue.B`, `EF.Glue.C`. -/
def wt (j : s.Cost) : ℚ := 2 ^ s.exp j

/-- In shapes, `C` denotes `∑ᶠ j, wt j * f (q, a, j)`. -/
def C (f : Coeff s) (q : Query s) (a : Dial s) : ℚ :=
  ∑ᶠ j, wt j * f (q, a, j)

/-- In shapes, `B` denotes `∑ᶠ j, wt j * b (τ, j)`. -/
def B (b : Fee s) (τ : Label s) : ℚ :=
  ∑ᶠ j, wt j * b (τ, j)

/-- In shapes, `U` denotes `u (fun l => ((q l, lanes p l), d l))`. See `EF.Glue.con`. -/
def U (u : Board s) (d : Code s) (q : Query s) (p : State s) : ℚ :=
  u (fun l => ((q l, lanes p l), d l))

/-- In shapes, `frameTarget` denotes `iv (∀ i l, r (i,false) l = r (i,true) l)`. -/
def frameTarget (r : Frame s k) : ℚ :=
  iv (∀ i l, r (i,false) l = r (i,true) l)

/-- In shapes, `G` denotes `o.eval j (l.pins (port r d p))`. -/
def G (l : Layout s k) (o : Shrink.Output s)
    (r : Frame s k) (d : Code s) (j : s.Cost) (p : State s) : ℚ :=
  o.eval j (l.pins (port r d p))

/-- Diagonal code chosen. -/
structure Aligned (u : Board s) (d : Code s) (f : Coeff s) (b : Fee s) : Prop where
  unit : ∑ᶠ p, U u d queryId p = 1
  regulars (q : Query s) (a : Dial s) (τ : Label s) :
    ∑ᶠ j, wt j * U u d (regular j) (q, a, τ) = C f q a * B b τ
  small (q p) : Tame s.e (U u d q p)

variable {β : Type} [Bits β]

/-- In shapes, `H` denotes `w.eval a (port r d p)`. -/
def H (w : Shell s k β) (r : Frame s k) (d : Code s) (a : Dial s) (p : State s) : ℚ :=
  w.eval a (port r d p)

/-- Coefficient for assembled expansion, with exponent. -/
structure Assembled (l : Layout s k) (w : Shell s k β) (o : Shrink.Output s)
    (m cap : ℕ) (f : Coeff s) : Prop where
  tv : TV (s.tiny 7) f
  support (q a j) : f (q, a, j) ≠ 0 → w.Legal m a ∧ (s.exp j).natAbs ≤ cap
  decomp (r d p) (κ : Query s → ℚ) :
    (∑ᶠ q, ∑ᶠ a, H w r d a p * (C f q a * κ q)) =
      frameTarget r * κ queryId + ∑ᶠ j, G l o r d j p * κ (regular j)

end OAI.Geometry.Langlands.EF.Glue
