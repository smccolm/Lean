-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Folio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpindleNozzle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Degree.Capacity
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Arithmetic realization: pulse radar

On top of metered scenes, in the clear (neutral-ultralimit)
category. For each machine we have an actual ship,
identified in the limit with the scene relation. Various
queries (pulses on a selection of anchors) are represented
by a core cut (echo) on the actual ship plus a diverging cost.
They obey a price law: the limiting pressure on ship × passive
is given by masked rank in the scene. The same plugged pin
works for every machine and overlay. Its column is fixed,
and price incorporates the diverging cost.

* `Radar`: raw data.
* `Radar.Sound`: laws. Including concatenation and motion of pulses.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Spindle Filter Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Compatible]
  {G : Type} [Group G]

/-- Data for radar with fields including `ship`, `dock`. See `FundamentalCurve.Var.HasKit`, `FundamentalCurve.Var.Radar.read`. -/
structure Radar (M : ModeAlg) (D : R.wires.SubRightAct (TimeGroup G))
    (P : Palette (Clear U R)) where
  /-- Field of `Radar` with type `Machine P → Clear U R`. See `FundamentalCurve.Var.Vault.off`, `FundamentalCurve.Var.Vault.elev`. -/
  ship : Machine P → Clear U R
  /-- Field of `Radar` with type `Machine P) : Mor (ship m) m.amb`. See `FundamentalCurve.Var.Vault.elev`, `FundamentalCurve.Var.Radar.targets`. -/
  dock (m : Machine P) : Mor (ship m) m.amb
  /-- Field of `Radar` with type `Machine P) (i : I) :`. See `FundamentalCurve.Var.Radar.linkIso`. -/
  link (m n : Machine P) (i : I) :
    IsoA ((ship m).rep i ⊗ₒ (ship n).rep i) ((ship (m.pair n)).rep i)
  /-- Field of `Radar` with type `I) :`. See `FundamentalCurve.Var.Radar.unitIso`. -/
  unit (i : I) :
    IsoA (tUnit R.N) ((ship (.empty P .one)).rep i)
  /-- Field of `Radar` with type `I → ℝ`. See `FundamentalCurve.Var.Station.bench`, `FundamentalCurve.Var.Terrace.bench`. -/
  gain : I → ℝ
  /-- Field of `Radar` with type `Shape → Type`. See `FundamentalCurve.Var.Vault.off`, `FundamentalCurve.Var.Vault.spin`. -/
  Pulse : Shape → Type
  /-- Field of `Radar` with type `{A : Shape} → Pulse A → Bool`. See `FundamentalCurve.Var.Vault.off`, `FundamentalCurve.Var.Station.action`. -/
  live : {A : Shape} → Pulse A → Bool
  /-- Field of `Radar` with type `{A : Shape} → Pulse A → M.Rect A.pos Unit`. See `FundamentalCurve.Var.Vault.read_eq`, `FundamentalCurve.Var.Station.action`. -/
  column : {A : Shape} → Pulse A → M.Rect A.pos Unit
  /-- Field of `Radar` with type `{A : Shape} → Pulse A → I → ℝ`. See `FundamentalCurve.Var.Radar.read`, `FundamentalCurve.Var.Vault.radiate`. -/
  cost : {A : Shape} → Pulse A → I → ℝ
  /-- Field of `Radar` with type `Shape} (p : Pulse A) (m : Machine P)`. See `FundamentalCurve.Var.Radar.rawCut`, `FundamentalCurve.Var.Vault.radiate`. -/
  echo {A : Shape} (p : Pulse A) (m : Machine P)
      (f : A.pos ↪ m.A.pos) (i : I) :
    D.sub.sys.pred ((ship m).rep i)
  /-- Field of `Radar` with type `{A : Shape} → Pulse A → Prop`. -/
  Static : {A : Shape} → Pulse A → Prop

variable {M : ModeAlg} {D : R.wires.SubRightAct (TimeGroup G)}
  {P : Palette (Clear U R)}
  {A B : Shape}

namespace Radar
variable (H : Radar M D P)

/-- In radar, `linkIso` denotes `(clearPlan U R).iso _ _ (H.link m n)`. See `FundamentalCurve.Var.Vault.split`, `FundamentalCurve.Var.Vault.split_right`. -/
def linkIso (m n : Machine P) :
    IsoA (H.ship m ⊗ₒ H.ship n) (H.ship (m.pair n)) :=
  (clearPlan U R).iso _ _ (H.link m n)

/-- In radar, `unitIso` denotes `(clearPlan U R).iso _ _ H.unit`. -/
def unitIso :
    IsoA (tUnit (Clear U R)) (H.ship (.empty P .one)) :=
  (clearPlan U R).iso _ _ H.unit

/-- In radar, `rawCut` denotes `D.sub.incl (H.echo p m f i)`. See `FundamentalCurve.Var.Radar.read`. -/
def rawCut (p : H.Pulse A) (m : Machine P) (f : A.pos ↪ m.A.pos) (i : I) :
    Sb (R.nGen ((H.ship m).rep i)) :=
  D.sub.incl (H.echo p m f i)

/-- In radar, `targets` denotes `J.label fun s => (H.dock m ▷ₐ E).push ((clearPlan U R).sub _ s)`. -/
def targets (m : Machine P) (E : Clear U R)
    (J : Folio (∀ i, Sb ((H.ship m ⊗ₒ E).rep i))) :
    Folio (Sb (m.amb ⊗ₒ E)) :=
  J.label fun s => (H.dock m ▷ₐ E).push ((clearPlan U R).sub _ s)

/-- Press with shifted price t and the designated band lengths. -/
def read (p : H.Pulse A) (m : Machine P) (f : A.pos ↪ m.A.pos)
    (E : Clear U R)
    (J : Folio (∀ i, Sb ((H.ship m ⊗ₒ E).rep i))) (t : ℝ) (i : I) : ℝ :=
  ((R.ofN ((H.ship m ⊗ₒ E).rep i)).degree +
    (J.fees.refMap fun s => R.nGen.sub (s i)).charges).capacity
      ((H.rawCut p m f i).tensor ⊤) (H.cost p i + t)

variable (L : Meter M P) (S : Scene P)

/-- Probe gives an individual pin, usable in any machine.
Here t is the effective width. -/
structure Prices (p : H.Pulse A) (t w : ℝ) (x : Plug P A) : Prop where
  individual : L.spread x.stamp = false
  column : L.query x = H.column p
  width : 1 + M.a * L.charge x.stamp = t
  payout : len (Clear U R) x.cash = w
  static : H.Static p → L.Static x.stamp
  lim (m : Machine P) (f : A.pos ↪ m.A.pos)
      (E : Clear U R) (J) : J.Fits w →
    Tendsto (H.read p m f E J t) U.f
      (𝓝 (rk (L.run S m (x.plug f) (H.targets m E J))))

variable [TopologicalSpace G] (π : TimeGroup G → M.Mat)

/-- Conditions for radar with fields including `range`, `monic`. See `FundamentalCurve.Var.Build.radar_sound`, `FundamentalCurve.Var.Build.radar_sound_of_prices`. -/
structure Sound : Prop where
  range (m) : (H.dock m).range = S.rel m
  monic (m) : (H.dock m).Monic
  pair (m n) :
    (H.dock m ⊗ₐ H.dock n) ≫ₐ (m.onPair n).hom =
    (H.linkIso m n).hom ≫ₐ H.dock (m.pair n)
  unit : H.unitIso.hom ≫ₐ H.dock (.empty P .one) =
    (tRUnit _).inv
  off {A : Shape} (p : H.Pulse A) :
    H.live p = false →
    H.column p = 0 ∧ H.cost p =ᶠ[U.f] 0 ∧
    ∀ m f, ∀ᶠ i in U.f, H.echo p m f i = ⊤
  idle (A : Shape) : ∃ p : H.Pulse A, H.live p = false
  single (v : M.Rect Unit Unit) (c d : ℝ) : 0 < c →
    ∃ p : H.Pulse .leaf, H.live p = true ∧ H.Static p ∧
      H.column p = v ∧ H.cost p =ᶠ[U.f] (fun i => c * H.gain i + d)
  join {A B : Shape} (p : H.Pulse A) (q : H.Pulse B) :
    ∃ r : H.Pulse (A.pair B), H.live r = (H.live p || H.live q) ∧
    H.column r = Matrix.fromRows (H.column p) (H.column q) ∧
    H.cost r =ᶠ[U.f] H.cost p + H.cost q ∧
    ∀ m n f g, ∀ᶠ i in U.f,
      (R.nGen.map (H.link m n i).hom).push
        ((H.rawCut p m f i).tensor (H.rawCut q n g i)) =
      H.rawCut r (m.pair n) (f.sumMap g) i
  motion {A : Shape} (p : H.Pulse A) (z : I → TimeGroup G) (w : TimeGroup G) :
    Tendsto z U.f (𝓝 w) →
    ∃ q : H.Pulse A, H.live q = H.live p ∧
    H.column q = Matrix.of (fun i j =>
      Real.sqrt w.scale • (H.column p i j * π w)) ∧
    H.cost q =ᶠ[U.f] (fun i => (z i).scale * H.cost p i) ∧
    ∀ m f, ∀ᶠ i in U.f,
      H.echo q m f i = D.action.act (z i) (H.echo p m f i)
  prices {A : Shape} (p : H.Pulse A) (t w : ℝ) :
    H.live p = true → t ≤ w → 0 < w →
    ∃ x, H.Prices L S p t w x

end Radar
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
