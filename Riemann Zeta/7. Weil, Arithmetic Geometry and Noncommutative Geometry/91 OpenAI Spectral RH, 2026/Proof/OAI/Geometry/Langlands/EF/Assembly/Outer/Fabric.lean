-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Assembly.Outer
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Router fabric

Internal layout. Each bin consists of an equal-width strip from each lane,
with one common reindexing to its chunk sources. Axis bins are homogeneous
and together carry one axis. Remaining bins carry side payload and two
copies of bus. Each worker receives replies from all bins. Replies from one
axis group are split as a worker rail word and a narrow spill.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Outer

/-- Data for fabric with fields including `s`, `m`. See `EF.Assembly.Outer.chip`, `EF.Assembly.Outer.fabric`. -/
structure Shape where
  /-- Field of `Shape` with type `Scale`. See `EF.Assembly.Outer.chip`, `EF.Assembly.Outer.fabric`. -/
  s : Scale
  /-- Field of `Shape` with type `ℕ`. See `EF.Assembly.Outer.router`, `EF.Assembly.Outer.Harness.router`. -/
  m : ℕ
  /-- Field of `Shape` with type `ℕ`. See `EF.Assembly.Outer.chip`, `EF.Assembly.Outer.fabric`. -/
  k : ℕ
  /-- Field of `Shape` with type `ℕ`. See `EF.Assembly.Outer.Layout.Plan.feed_side`, `EF.Assembly.Outer.Shape.Index`. -/
  x : ℕ
  /-- Field of `Shape` with type `ℕ`. See `EF.Assembly.Outer.Chip.net_cost`, `EF.Assembly.Outer.Chip.gate_cost`. -/
  y : ℕ

namespace Shape

variable (d : Shape)

/-- In fabric, `Axis` denotes `Fin d.k × Bool`. See `EF.Assembly.Outer.Chip.net_cost`, `EF.Assembly.Outer.Chip.gate_cost`. -/
abbrev Axis := Fin d.k × Bool
/-- In fabric, `Index` denotes `(d.Axis × Fin d.x) ⊕ Fin d.y`. See `EF.Assembly.Outer.Chip.input_wire`, `EF.Assembly.Outer.Fabric.store_iff`. -/
abbrev Index := (d.Axis × Fin d.x) ⊕ Fin d.y

/-- In fabric, `count` denotes `Nat.card d.Index`. See `EF.Assembly.Outer.Chip.net_cost`, `EF.Assembly.Outer.Chip.gate_cost`. -/
def count := Nat.card d.Index

/-- In fabric, `num` denotes `Finite.equivFin _`. See `EF.Assembly.Outer.Chip.input`, `EF.Assembly.Outer.Fabric.rail`. -/
def num : d.Index ≃ Fin d.count := Finite.equivFin _

/-- In fabric, `Port` denotes `Rail d.s d.k × α`. See `EF.Assembly.Outer.chip`, `EF.Assembly.Outer.fabric`. -/
abbrev Port (α : Type) := Rail d.s d.k × α
/-- In fabric, `AxisWord` denotes `BitVec (d.s.e / d.s.H)`. See `EF.Assembly.Outer.Fabric.rail`, `EF.Assembly.Outer.Layout.Plan.arrange`. -/
abbrev AxisWord := BitVec (d.s.e / d.s.H)

/-- In fabric, `busWidth` denotes `d.s.e / 2^(d.m + 6) / d.s.H`. See `EF.Assembly.Outer.Chip.net_cost`, `EF.Assembly.Outer.Chip.gate_cost`. -/
def busWidth := d.s.e / 2^(d.m + 6) / d.s.H
/-- In fabric, `span` denotes `src d.s * d.s.Q / d.s.H`. See `EF.Assembly.Outer.Chip.input_wire`, `EF.Assembly.Outer.Layout.Plan.feed_wire`. -/
def span := src d.s * d.s.Q / d.s.H

/-- In fabric, `Strip` denotes `Fin d.span → Bool`. See `EF.Assembly.Outer.Chip.input_wire`, `EF.Assembly.Outer.Layout.Plan.feed_side`. -/
abbrev Strip := Fin d.span → Bool
/-- In fabric, `Cable` denotes `Fin d.busWidth → Bool`. See `EF.Assembly.Outer.Chip.net_eq`, `EF.Assembly.Outer.Chip.net_cost`. -/
abbrev Cable := Fin d.busWidth → Bool

/-- In fabric, `Demand` denotes `Fin (slots d.s) → BitVec (d.s.n^12)`. See `EF.Assembly.Outer.Chip.net_cost`, `EF.Assembly.Outer.Chip.gate_cost`. -/
abbrev Demand := Fin (slots d.s) → BitVec (d.s.n^12)
/-- In fabric, `Reply` denotes `Fin (slots d.s) → Chunk d.s`. See `EF.Assembly.Outer.Chip.net_cost`, `EF.Assembly.Outer.Chip.gate_cost`. -/
abbrev Reply := Fin (slots d.s) → Chunk d.s
/-- In fabric, `Spill` denotes `BitVec (d.s.r / d.s.T)`. See `EF.Assembly.Outer.Chip.net_cost`, `EF.Assembly.Outer.Chip.gate_cost`. -/
abbrev Spill := BitVec (d.s.r / d.s.T)

/-- Non-rail worker argument. -/
abbrev Aux := Prog d.s × (Fin d.y → d.Reply) × (d.Axis → d.Spill)
/-- In fabric, `Arg` denotes `In d.s d.k d.Aux`. See `EF.Assembly.Outer.Chip.net_eq`, `EF.Assembly.Outer.Chip.net_cost`. -/
abbrev Arg := In d.s d.k d.Aux

/-- In fabric, `Cmd` denotes `Commands d.s d.count`. See `EF.Assembly.Outer.Chip.net_eq`, `EF.Assembly.Outer.Chip.setup_wire`. -/
abbrev Cmd := Commands d.s d.count

end Shape

/-- Data for fabric with fields including `bundle`, `bundle_wire`. See `EF.Assembly.Outer.chip`, `EF.Assembly.Outer.fabric`. -/
structure Fabric (d : Shape) {α : Type} [Bits α] (p : Page.Layout d.s (d.Port α))
    (e : Flatten d.s) where
  /-- Transversal replies from axis bins at one worker. -/
  bundle : (Fin d.x → d.Reply) ≃ BitVec d.s.r × d.Spill
  bundle_wire : Rewire bundle.symm
  /-- Assigned source coordinates and arrival slots. -/
  map : d.Index × Fin (src d.s) ≃ Coord d.s d.m p.count
  /-- Field of `Fabric` with type `Fin d.count × Fin (slots d.s) ↪ Fin (G d.s)`. See `EF.Assembly.Outer.Fabric.decode`, `EF.Assembly.Outer.Fabric.buckets`. -/
  addr : Fin d.count × Fin (slots d.s) ↪ Fin (G d.s)
  /-- Arrangement of bus bits and of sources in each bin. -/
  tie : (d.s.Lane → d.Cable) ≃ Bus d.s d.m
  /-- Field of `Fabric` with type `d.Index → d.Port α × d.Cable → d.Strip`. See `EF.Assembly.Outer.Fabric.replies`, `EF.Assembly.Outer.Chip.input`. -/
  feed : d.Index → d.Port α × d.Cable → d.Strip
  feed_wire (i) : Rewire (feed i)
  /-- Field of `Fabric` with type `(d.s.Lane → d.Strip) → Fin (src d.s) → Chunk d.s`. See `EF.Assembly.Outer.Fabric.deliver`. -/
  unpack : (d.s.Lane → d.Strip) → Fin (src d.s) → Chunk d.s
  unpack_wire : Rewire unpack
  unpack_eq (z b i j) : unpack (fun l => feed i (z l, b l)) j =
    stream e (p.pins z) (tie b) (map (i,j))
  /-- Homogeneity. -/
  stripe : Fin d.x → d.AxisWord → d.Strip
  /-- Field of `Fabric` with type `Fin d.y → α → d.Cable → d.Strip`. See `EF.Assembly.Outer.Fabric.tests`. -/
  sideways : Fin d.y → α → d.Cable → d.Strip
  axis (a i z b) : feed (.inl (a, i)) (z, b) = stripe i (z.1 a)
  side (i z b) : feed (.inr i) (z, b) = sideways i z.2 b

namespace Fabric

variable {d : Shape} {α : Type} [Bits α]
  {p : Page.Layout d.s (d.Port α)} {e : Flatten d.s}

variable (F : Fabric d p e)

/-- Construction for fabric used in `EF.Assembly.Outer.Fabric.decode_target`. -/
abbrev buckets : Buckets d.s d.m p.count where
  bins := d.count
  map := (d.num.symm.prodCongr (.refl _)).trans F.map
  addr := F.addr

/-- Construction for fabric used in `EF.Assembly.Outer.Fabric.store_iff`, `EF.Assembly.Outer.Fabric.view_wire`. -/
def view (y : d.Arg) : d.Index → d.Reply
  | .inl (a, i) => F.bundle.symm (y.1 a, y.2.2.2 a) i
  | .inr i => y.2.2.1 i

theorem view_wire (i : d.Index) : Rewire (fun y => F.view y i) := by
  rcases i with ⟨a,i⟩|i
  · exact (Rewire.eval i).comp (F.bundle_wire.comp
      (((Rewire.eval a).comp .fst).pair ((Rewire.eval a).comp
        (Rewire.snd.comp (Rewire.snd.comp .snd)))))
  · exact (Rewire.eval i).comp (Rewire.fst.comp (Rewire.snd.comp .snd))

/-- In fabric, `decode` denotes `(Function.extend F.addr (fun x => F.view y (d.num.symm x.1) x.2) (fun _ _ => false), y.2.1)`. See `EF.Assembly.Outer.Fabric.decode_wire`, `EF.Assembly.Outer.Fabric.decode_target`. -/
def decode (y : d.Arg) : File d.s × Prog d.s :=
  (Function.extend F.addr (fun x => F.view y (d.num.symm x.1) x.2)
    (fun _ _ => false), y.2.1)

theorem decode_wire : Rewire F.decode := by
  classical
  refine Rewire.pair (Rewire.pi fun i => ?_) (Rewire.fst.comp .snd)
  by_cases hi : ∃ x, F.addr x = i
  · obtain ⟨x,rfl⟩ := hi
    simpa only [F.addr.injective.extend_apply] using (Rewire.eval x.2).comp (F.view_wire _)
  · simp only [Function.extend, dite_eq_right hi]
    exact .const _

/-- Construction for fabric used in `EF.Assembly.Outer.Fabric.store_iff`, `EF.Assembly.Outer.Fabric.store_view`. -/
def store (prog : Prog d.s) (r : d.Index → d.Reply) : d.Arg :=
  let rail (a) := F.bundle (fun i => r (.inl (a,i)))
  (fun a => (rail a).1, prog, fun i => r (.inr i), fun a => (rail a).2)

theorem view_store (prog r) : F.view (F.store prog r) = r := by
  funext i
  rcases i with ⟨a,i⟩|i
  · simp [view, store]
  · rfl

theorem store_view (y : d.Arg) : F.store y.2.1 (F.view y) = y := by
  simp [store, view]

theorem store_iff (prog r y) :
    y = F.store prog r ↔ y.2.1 = prog ∧ ∀ i, F.view y i = r i := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun i => congrFun (F.view_store ..) i⟩
  · rintro ⟨rfl, h⟩
    rw [← funext h, F.store_view]

/-- In fabric, `deliver` denotes `fun j => gather (F.unpack s) (q j)`. See `EF.Assembly.Outer.Fabric.rail`, `EF.Assembly.Outer.Fabric.test`. -/
def deliver (q : d.Demand) (s : d.s.Lane → d.Strip) : d.Reply :=
  fun j => gather (F.unpack s) (q j)

/-- In fabric, `replies` denotes `F.deliver ((c w).2 (d.num i)) (fun l => F.feed i (z l, b l))`. See `EF.Assembly.Outer.Fabric.target`. -/
def replies (c : d.Cmd) (z : d.s.Lane → d.Port α) (b : d.s.Lane → d.Cable)
    (w : Workers d.s) (i : d.Index) : d.Reply :=
  F.deliver ((c w).2 (d.num i)) (fun l => F.feed i (z l, b l))

/-- In fabric, `target` denotes `F.store (c w).1 (F.replies c z b w)`. See `EF.Assembly.Outer.Fabric.tests_eq`, `EF.Assembly.Outer.Fabric.decode_target`. -/
def target (c : d.Cmd) (z : d.s.Lane → d.Port α) (b : d.s.Lane → d.Cable)
    (w : Workers d.s) : d.Arg :=
  F.store (c w).1 (F.replies c z b w)

theorem decode_target (c z b w) : F.decode (F.target c z b w) =
    (F.buckets.file c (stream e (p.pins z) (F.tie b)) w, (c w).1) := by
  simp only [target, decode, F.view_store, replies, deliver, Equiv.apply_symm_apply]
  simp_rw [show ∀ i, F.unpack (fun l => F.feed i (z l, b l)) =
    (fun j => stream e (p.pins z) (F.tie b) (F.map (i,j))) from fun i => funext (F.unpack_eq z b i)]
  rfl

end Fabric

/-- The XOR linking tensor: low trivalent volume, command semantics
at the settings corresponding to commands. -/
structure Harness {d : Shape} {α : Type} [Bits α] {p : Page.Layout d.s (d.Port α)}
    {e : Flatten d.s} (F : Fabric d p e) where
  /-- Field of `Harness` with type `d.Cmd → d.s.Lane → Setting d.s`. -/
  enc : d.Cmd → d.s.Lane → Setting d.s
  rewire : Rewire enc
  /-- Field of `Harness` with type `(d.s.Lane → Setting d.s) → (d.s.Lane → d.Port α) →`. -/
  link : (d.s.Lane → Setting d.s) → (d.s.Lane → d.Port α) →
    (Workers d.s → d.Arg) → ℤ
  xv : XV (d.s.e * d.s.t^8 / d.s.H) (fun x :
        d.s.Lane → Setting d.s × d.Port α × (d.s.Core → d.Arg) =>
      link (fun i => (x i).1) (fun i => (x i).2.1) (fun i => (x i.1).2.2 i.2))
  spec (c z y) : link (enc c) z y = ∑ᶠ b, iv (y = F.target c z b)

end OAI.Geometry.Langlands.EF.Assembly.Outer
