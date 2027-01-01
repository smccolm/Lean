-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Base.Ground
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PrimeMatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FixedScene
public import OAI.NumberTheory.Langlands.Mean.Integral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Sensor comparison: source

The readings are organized by a prime station for an arithmetic system of directed prices.
Our prices already include the positive scale factor m from the frame.

* `Roster B N`: outside inputs at a given base and book. Includes ordinary
  coordinates, a system of directed prices, compatible choices of embeddings
  and prime matrix actions, and means extending the probabilities.
* `Station X`: literal readers for all samples, with bridge laws.
  `StationTheorem`: stations can be built.
* `SourceTheorem`: on any station a market exists and has the
  sensor comparison, including compatibility for backgrounds.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac NNReal

variable {N L : Type}

theorem Legal.paint {C : Ac.{0}} [Tensor C] {good : C → Prop} {I S : Type}
    {A B : Ports C} {F : Tensor.Format S I} {s : I → ℝ}
    {f : L → I → Mor A.obj B.obj}
    (h : Legal good A B F s f) (c : ℝ≥0) :
    Legal good (A.paint c) (B.paint c) F s f :=
  { h with runs := fun _ _ => (h.runs ..).paint c }

/-- In source, `paint` denotes `⟨_, _, _, _, _, x.legal.paint c⟩`. See `ArithmeticIntersections.Measurements.Trial.stretch_paint`, `ArithmeticIntersections.Measurements.PF.Roster.cross`. -/
abbrev Trial.paint {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type}
    (x : Trial H good L) (c : ℝ≥0) : Trial H good L :=
  ⟨_, _, _, _, _, x.legal.paint c⟩

/-- Predicate for source used in `ArithmeticIntersections.Decks.trial_integral`, `ArithmeticIntersections.Measurements.PF.Station.free`. -/
def Trial.Integral {R : Arith} {W : Set R.Place} {H : Type}
    {good : R.boundCat W → Prop}
    (x : Trial (C := R.boundCat W) H good L) : Prop :=
  ∀ l i, Bundle.Budget x.A.obj x.B.obj (x.f l i).val 0

namespace PF

variable {B : Base}

/-- In source, `post` denotes `⟨B.prime p, .finite (botPrime p), rfl⟩`. See `ArithmeticIntersections.Measurements.PF.flag_at`, `ArithmeticIntersections.Measurements.PF.specialize_play`. -/
abbrev post (B : Base) (p : Nat.Primes) : B.ground := ⟨B.prime p, .finite (botPrime p), rfl⟩
/-- In source, `arena` denotes `B.R.boundCat B.ground`. See `ArithmeticIntersections.Measurements.PF.flag_at`, `ArithmeticIntersections.Measurements.PF.flag_legal`. -/
abbrev arena (B : Base) := B.R.boundCat B.ground

/-- Construction for source used in `ArithmeticIntersections.Measurements.PF.Roster.cross`, `ArithmeticIntersections.Measurements.PF.Roster.insure`. -/
abbrev Play (B : Base) (N L : Type) :=
  Trial (C := arena B) (RayStar N) Bundle.BoundedSlopes L

namespace PrimeCentral

/-- Use exactly the central structures specified in the system of prices. -/
@[reducible]
scoped instance [h : ∀ v : B.ground, v.val.Central] (p : Nat.Primes) :
    (B.prime p).Central :=
  h (post B p)

end PrimeCentral

open scoped PrimeCentral

set_option backward.isDefEq.respectTransparency.types false in
/-- Data for source with fields including `s`, `f`. See `ArithmeticIntersections.Measurements.PF.licensed`, `ArithmeticIntersections.Measurements.PF.Roster.cross`. -/
structure Roster (B : Base) [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    (N : Type) where
  /-- Field of `Roster` with type `OC.Scale`. See `ArithmeticIntersections.Measurements.PF.Roster.gate_leaf`, `ArithmeticIntersections.Measurements.PF.Register.symm_amt`. -/
  s : OC.Scale
  /-- Field of `Roster` with type `Oscillator.Frame s`. See `ArithmeticIntersections.Measurements.PF.Roster.gate_leaf`, `ArithmeticIntersections.Measurements.PF.Register.symm_amt`. -/
  f : Oscillator.Frame s
  /-- Field of `Roster` with type `OC.Realization s B`. See `ArithmeticIntersections.Measurements.PF.Register.twist_bdd`, `ArithmeticIntersections.Measurements.PF.Register.port`. -/
  d : OC.Realization s B
  /-- Field of `Roster` with type `PlaceTower`. See `ArithmeticIntersections.Measurements.PF.Roster.embed`. -/
  T : PlaceTower
  /-- Field of `Roster` with type `System B.ground N`. See `ArithmeticIntersections.Decks.gen_in`, `ArithmeticIntersections.Decks.gen_out`. -/
  Q : System B.ground N
  law : Q.Law f.m
  /-- Field of `Roster` with type `Nat.Primes) : (B.prime p).Eval → T.Path p`. See `ArithmeticIntersections.Measurements.PF.Roster.embed`. -/
  path (p : Nat.Primes) : (B.prime p).Eval → T.Path p
  picks (p e) : (path p e).Picked e
  /-- Field of `Roster` with type `Nat.Primes) : OC.PrimeAct d p`. See `ArithmeticIntersections.Measurements.PF.Station.fixed`. -/
  I (p : Nat.Primes) : OC.PrimeAct d p
  primeAct (p) : (I p).Law T
  /-- Field of `Roster` with type `Nat.Primes) : Mean (Q.world (post B p))`. See `ArithmeticIntersections.Measurements.PF.Station.framed`, `ArithmeticIntersections.Measurements.PF.Station.samples`. -/
  μ (p : Nat.Primes) : Mean (Q.world (post B p))
  extendsLaw (p) : (μ p).Extends (Q.world (post B p)).law

variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

namespace Roster

variable (X : Roster B N)

/-- In source, `generic` denotes `⟨X.Q.gen, X.law.gen.toLaw⟩`. See `ArithmeticIntersections.Measurements.PF.Roster.cross`, `ArithmeticIntersections.Measurements.PF.Roster.insure`. -/
abbrev generic : Scene (arena B) (RayStar N) Bundle.BoundedSlopes :=
  ⟨X.Q.gen, X.law.gen.toLaw⟩

/-- In source, `world` denotes `X.Q.world (post B p)`. See `ArithmeticIntersections.Decks.play_eq`, `ArithmeticIntersections.Decks.cost_bwd`. -/
abbrev world (p) := X.Q.world (post B p)

/-- In source, `localD` denotes `⟨_, (X.law.loc (post B p) i).toLaw⟩`. See `ArithmeticIntersections.Decks.play_eq`, `ArithmeticIntersections.Decks.cost_bwd`. -/
abbrev localD (p) (i : X.world p) :
    Scene (B.prime p).L (RayStar N) Bundle.BoundedSlopes :=
  ⟨_, (X.law.loc (post B p) i).toLaw⟩

/-- In source, `embed` denotes `(X.path p ((X.world p).eval i)).emb.toRingHom`. See `ArithmeticIntersections.Measurements.PF.Station.framed`, `ArithmeticIntersections.Measurements.PF.Station.samples`. -/
abbrev embed (p) (i : X.world p) :=
  (X.path p ((X.world p).eval i)).emb.toRingHom

end Roster

/-- Data for source with fields including `lands`, `calibration`. See `ArithmeticIntersections.Measurements.PF.licensed`, `ArithmeticIntersections.Measurements.PF.Station.free`. -/
structure Station (X : Roster B N) where
  lands (F) : X.d.toData.Lands B.ground F
  calibration (p i) : PrimeCalibration X.d (X.localD p i) ((X.world p).eval i) X.f
  cheap (p i) (q : ℚ) : q ≠ 0 → (X.localD p i).scalar (q • aid (tUnit _)) = 0
  /-- Field of `Station` with type `Literal.Reader X.s (QpBar (p : Nat.Primes)) N (X.localD p i).data`. See `ArithmeticIntersections.Measurements.PF.Station.fixed`. -/
  reader (p i) : Literal.Reader X.s (QpBar (p : Nat.Primes)) N (X.localD p i).data
  bridge (p i) :
    Literal.Bridge (X.localD p i) (localBudget X.f p) (X.I p).inc (reader p i)

/-- Conditions for source with fields `station`. -/
class StationTheorem : Prop where
  station {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [B.Regular] [Full B.R] {N : Type} [Nontrivial N]
    (X : Roster B N) : Nonempty (Station X)

namespace Station

variable {X : Roster B N} (S : Station X)

/-- Construction for source used in `ArithmeticIntersections.Measurements.PF.Station.framed`, `ArithmeticIntersections.Measurements.PF.Station.samples`. -/
abbrev fixed (p : Nat.Primes) (i : X.world p) : FixedScene X.f p N :=
  { S.bridge p i with
    C := (B.prime p).L
    good := Bundle.BoundedSlopes
    D := X.localD p i
    bookLaw := X.law.loc (post B p) i
    cheap := S.cheap p i
    reader := S.reader p i }

/-- Construction for source used in `ArithmeticIntersections.Measurements.PF.Station.free`, `ArithmeticIntersections.Measurements.PF.Station.travel`. -/
abbrev samples : Samples N where
  sample p := X.world p
  loc p i := (S.fixed p i).toLocalScene
  emb := X.embed
  mean := X.μ

variable [Finite L]

set_option backward.isDefEq.respectTransparency.types false in
/-- Render a trial locally. -/
def render (x : Play B N L) : S.samples.Pack L :=
  fun p i => (X.localD p i).token x.A x.B x.F x.s
    (fun l j => atPlace (post B p) (x.f l j))

set_option backward.isDefEq.respectTransparency.types false in
/-- Render a dilating play. Used at nonnegative scales. Ports keep their colors. -/
def play (x : Play B N L) (t : ℝ) : S.samples.Pack L :=
  fun p i => (X.localD p i).token (x.A.mapTime (t * ·)) (x.B.mapTime (t * ·))
    (x.F.map (Book.dilate t)) (fun j => t * x.s j)
    (fun l j => atPlace (post B p) (x.f l j))

end Station

/-- Conditions for source with fields `dil`, `compatible`. See `ArithmeticIntersections.Measurements.PF.Wide.Licensed.toHasPlayLaw`, `ArithmeticIntersections.Decks.compatible`. -/
structure HasPlayLaw {X : Roster B N} (S : Station X) (M : Market S.samples) : Prop where
  dil {L : Type} [Finite L] (x : Play B N L) :
    x.Integral → M.Dil (S.play x)
  compatible {L : Type} [Finite L] {Z : ℝ} (x y : Play B N L) :
    0 < Z → x.Integral → y.Integral →
    X.generic.ofTrial (x.paint 0) ≤ X.generic.ofTrial (y.paint (Z⁻¹).toNNReal) →
    M.Compatible Z (S.play x) (S.play y)
  price {L : Type} [Finite L] (x : Play B N L) :
    x.Integral →
    S.samples.price (S.render x) = (X.generic.ofTrial (x.paint 0)).price

/-- Arithmetic sensor comparison interface. -/
class SourceTheorem [VerticalSystem] : Prop where
  source {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [B.Regular] [Full B.R] {N : Type} [Nontrivial N]
    {X : Roster B N} (S : Station X) :
    ∃ M : Market S.samples, M.Law ∧ HasPlayLaw S M

end PF
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
