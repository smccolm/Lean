-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.SafeBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock

/-!
# Valid looms as binary trees with two kinds of leaves

These are shared between deck building for arithmetic and for LAND.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter
open scoped Ac Topology

variable {I : Type}

/-- Construction for node used in `ArithmeticIntersections.Measurements.Directed.Spindle.okNode`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.valid`. -/
abbrev Clock.timer (c : Clock I) : Directed.Timer I where
  u := c.U.ultra
  n := c.n
  pos := c.pos
  top := c.top

namespace Directed.Spindle

/-- Horizontal leaf. -/
structure Cable (c : Clock I) where
  /-- Field of `Cable` with type `I → Box`. See `ArithmeticIntersections.Measurements.Directed.Spindle.tie_incl`, `ArithmeticIntersections.Measurements.Directed.Spindle.tie_proj`. -/
  box : I → Box
  /-- Field of `Cable` with type `I → ℝ`. See `ArithmeticIntersections.Measurements.Directed.Spindle.tie_incl`, `ArithmeticIntersections.Measurements.Directed.Spindle.tie_proj`. -/
  energy : I → ℝ
  size : WireSize c.timer box energy

variable {c : Clock I}

namespace Cable

/-- Construction for node used in `ArithmeticIntersections.Measurements.Directed.Spindle.Cable.wire_pair`, `ArithmeticIntersections.Measurements.Directed.Spindle.shelf_nor_fuse`. -/
abbrev pair (a b : Cable c) : Cable c where
  box i := (a.box i).prod (b.box i)
  energy := a.energy + b.energy
  size := a.size.prod b.size

/-- Construction for node used in `ArithmeticIntersections.Measurements.Directed.Spindle.Cable.wire_pair`, `ArithmeticIntersections.Measurements.Directed.Spindle.tie_incl`. -/
abbrev wire (a : Cable c) : PureWire c where
  idx i := (a.box i).Ix
  energy := a.energy
  bounded_energy := by
    obtain ⟨m, h⟩ := a.size.lower
    obtain ⟨M, g⟩ := a.size.energy
    refine ⟨max (-m) M, ?_⟩
    filter_upwards [h, g] with i hi gi
    exact ⟨(neg_le.mp (le_max_left ..)).trans hi,
      gi.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))⟩
  bounded_mass := by
    obtain ⟨_, r, _, h⟩ := size_iff.mp a.size.size
    exact ⟨r, h.mono fun _ hi ↦ hi.2⟩

lemma wire_pair (a b : Cable c) : (a.pair b).wire = a.wire.tensor b.wire := rfl

end Cable

variable {V : Type}

/-- In node, `Marks` denotes `(I → V) → (I → ℝ) → Prop`. See `ArithmeticIntersections.Measurements.Directed.Spindle.marks`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.hor`. -/
abbrev Marks (I V : Type) := (I → V) → (I → ℝ) → Prop

/-- Vertical leaf. -/
structure Jug (w : Marks I V) where
  /-- Field of `Jug` with type `I → V`. See `ArithmeticIntersections.Measurements.Directed.Spindle.Jug.healthy`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.vert`. -/
  val : I → V
  /-- Field of `Jug` with type `I → ℝ`. See `ArithmeticIntersections.Measurements.Directed.Spindle.Jug.healthy`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.vert`. -/
  energy : I → ℝ
  ok : w val energy

/-- A valid loom (forgetting colors). -/
structure Node (c : Clock I) (w : Marks I V) where
  /-- Field of `Node` with type `Loom I V`. See `ArithmeticIntersections.Measurements.Directed.Spindle.SafeMap.tensor`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.ind`. -/
  val : Loom I V
  ok : Loom.ok c.timer w val

namespace Node

variable {w : Marks I V}

/-- In node, `one` denotes `⟨.one, trivial⟩`. See `ArithmeticIntersections.Measurements.Directed.Spindle.Motor.Law.lunit_inv`, `ArithmeticIntersections.Measurements.Directed.Spindle.Motor.Law.runit_inv`. -/
abbrev one : Node c w := ⟨.one, trivial⟩
/-- In node, `hor` denotes `⟨.hor a.box a.energy, a.size⟩`. See `ArithmeticIntersections.Measurements.Directed.Spindle.Node.mass_hor`, `ArithmeticIntersections.Measurements.Directed.Spindle.Panel.safe_mount`. -/
abbrev hor (a : Cable c) : Node c w := ⟨.hor a.box a.energy, a.size⟩
/-- In node, `vert` denotes `⟨.vert x.val x.energy, x.ok⟩`. See `ArithmeticIntersections.Measurements.Directed.Spindle.Node.ind`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.rack`. -/
abbrev vert (x : Jug w) : Node c w := ⟨.vert x.val x.energy, x.ok⟩
/-- In node, `pair` denotes `⟨.pair X.val Y.val, X.ok, Y.ok⟩`. See `ArithmeticIntersections.Measurements.Directed.Spindle.Node.mass_pair`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.rack_pair`. -/
abbrev pair (X Y : Node c w) : Node c w := ⟨.pair X.val Y.val, X.ok, Y.ok⟩

universe u

/-- Construction for node used in `ArithmeticIntersections.Measurements.Directed.Spindle.Node.rack`, `ArithmeticIntersections.Measurements.Directed.Spindle.mark`. -/
abbrev ind {motive : Node c w → Sort u}
    (one : motive one)
    (hor : ∀ a, motive (.hor a))
    (vert : ∀ x, motive (.vert x))
    (pair : ∀ X Y, motive X → motive Y → motive (.pair X Y))
    (X : Node c w) : motive X :=
  Loom.rec (motive := fun s ↦ ∀ h, motive ⟨s, h⟩)
    (fun _ ↦ one)
    (fun _ _ h ↦ vert ⟨_, _, h⟩)
    (fun _ _ h ↦ hor ⟨_, _, h⟩)
    (fun _ _ i j h ↦ pair _ _ (i h.1) (j h.2)) X.val X.ok

/-- In node, `energy` denotes `X.val.energy`. See `ArithmeticIntersections.Measurements.Directed.Spindle.Motor.Law.inv`, `ArithmeticIntersections.Measurements.Directed.Spindle.SafeMap`. -/
abbrev energy (X : Node c w) := X.val.energy

/-- Blank rack realizing the node, for stating colorless laws on Safe arrows. -/
abbrev rack (X : Node c w) : Rack I V Unit :=
  ⟨X.val, ind (motive := fun X ↦ X.val.Palette Unit)
    () (fun _ ↦ ()) (fun _ ↦ 0) (fun _ _ ↦ Prod.mk) X⟩

variable {C : Ac.{0}} [Tensor C]

/-- In node, `obj` denotes `X.rack.obj`. See `ArithmeticIntersections.Measurements.Directed.Spindle.safeId`, `ArithmeticIntersections.Measurements.Directed.Spindle.SafeMap.seq`. -/
abbrev obj {w : Marks I C} (X : Node c w) : I → C := X.rack.obj

end Node

variable {C : Ac.{0}} [Tensor C]

/-- Kept as a conjunction, not a kit-specific predicate; nodes the same
for kits agreeing on ranks and fits definitionally. -/
abbrev marks (c : Clock I) (k : Kit C) : Marks I C := fun X e ↦
  Size c.timer (fun i ↦ k.rank (X i)) e ∧
  ∃ r, ∀ᶠ i in c.timer.fl, k.fits (X i) (r * c.timer.N i)

/-- In node, `Arbor` denotes `Node c (marks c k)`. See `ArithmeticIntersections.Measurements.Directed.Spindle.safeId`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.valid`. -/
abbrev Arbor (c : Clock I) (k : Kit C) := Node c (marks c k)

variable {k : Kit C}

lemma Jug.healthy (x : Jug (marks c k)) : Healthy c.timer k x.val x.energy :=
  ⟨x.ok.1, x.ok.2⟩

/-- In node, `node` denotes `⟨A.shape, ha⟩`. See `ArithmeticIntersections.Measurements.Directed.Spindle.okNode`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.mass_node`. -/
abbrev node {H : Type} (A : Rack I C H) (ha : A.Valid c.timer k) : Arbor c k :=
  ⟨A.shape, ha⟩

/-- In node, `SafeMap` denotes `X.energy = Y.energy ∧ Temp c.timer k f`. See `ArithmeticIntersections.Measurements.Directed.Spindle.okNode`, `ArithmeticIntersections.Measurements.Directed.Spindle.safeId`. -/
abbrev SafeMap (X Y : Arbor c k) (f : Arr X.obj Y.obj) :=
  X.energy = Y.energy ∧ Temp c.timer k f

namespace Node

lemma valid (X : Arbor c k) : X.rack.Valid c.timer k := X.ok

/-- In node, `mass` denotes `X.rack.mass c.timer k`. See `ArithmeticIntersections.Measurements.Directed.Spindle.Node.mass_hor`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.mass_node`. -/
abbrev mass (X : Arbor c k) := X.rack.mass c.timer k


lemma rack_pair (X Y : Arbor c k) :
    (X.pair Y).rack = X.rack.pair Y.rack := rfl

lemma mass_pair (X Y : Arbor c k) : (X.pair Y).mass = X.mass * Y.mass := by
  unfold mass
  rw [rack_pair]
  exact X.valid.mass_pair Y.valid

lemma mass_node {H : Type} (A : Rack I C H) (ha : A.Valid c.timer k) :
    (node A ha).mass = A.mass c.timer k := by
  unfold mass Rack.mass
  exact congrArg (limUnder c.timer.fl) rfl

lemma mass_hor (k : Kit C) (a : Cable c) :
    (hor a : Arbor c k).mass = a.wire.mass := by
  unfold mass Rack.mass PureWire.mass
  apply congrArg (limUnder c.timer.fl)
  funext i
  change k.rank ((a.box i).obj C) * _ = _
  rw [k.rank_box]
  rfl

end Node

lemma okNode {H : Type} {A B : Rack I C H} {f : Arr A.obj B.obj}
    (h : Safe c.timer k A B f) :
    SafeMap (node A h.src) (node B h.tgt) f :=
  ⟨h.balance, h.temp⟩


lemma SafeMap.seq {X Y Z : Arbor c k} {f g} (h : SafeMap X Y f) (h' : SafeMap Y Z g) :
    SafeMap X Z (fun i ↦ f i ≫ₐ g i) :=
  ⟨h.1.trans h'.1, h.2.seq h'.2⟩

lemma SafeMap.tensor {X Y Z P : Arbor c k} {f g} (h : SafeMap X Y f) (h' : SafeMap Z P g) :
    SafeMap (X.pair Z) (Y.pair P) (fun i ↦ f i ⊗ₐ g i) :=
  ⟨show X.energy + Z.energy = Y.energy + P.energy by rw [h.1, h'.1], h.2.tensor h'.2⟩

lemma safeId (X : Arbor c k) : SafeMap X X (fun _ ↦ aid _) :=
  ⟨rfl, temp_id ..⟩

end Directed.Spindle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
