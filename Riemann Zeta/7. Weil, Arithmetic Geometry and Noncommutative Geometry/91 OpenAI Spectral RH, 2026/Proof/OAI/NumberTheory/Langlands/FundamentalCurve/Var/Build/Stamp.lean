-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Machine

/-!
# Palette of currency pins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]

/-- In stamp, `Static` denotes `∀ j, (c.ray j).Static`. See `FundamentalCurve.Var.Build.Chip.Static.place`, `FundamentalCurve.Var.Build.meter`. -/
def Chip.Static {α : Type} [Fintype α] (c : Chip T α) : Prop :=
  ∀ j, (c.ray j).Static

omit [Ready t] [Serre.Available] in
lemma Chip.Static.place {α β : Type} [Fintype α] [Fintype β] {c : Chip T α}
    (h : c.Static) (f : α ↪ β) : (c.place f).Static := by
  intro k
  by_cases e : k ∈ Set.range f
  · obtain ⟨j,rfl⟩ := e
    rw [place_at]; exact h j
  rw [place_off _ e]
  simp [Ray.Static]

/-- Currency stamp. Spread bonus arbitrary; individual with diverging raw width. -/
structure Stamp (T : System t) where
  /-- Field of `Stamp` with type `Shape`. See `FundamentalCurve.Var.Build.Stamp.due`, `FundamentalCurve.Var.Build.Stamp.paid`. -/
  src : Shape
  /-- Field of `Stamp` with type `Socket T src.pos`. See `FundamentalCurve.Var.Build.Stamp.paid`, `FundamentalCurve.Var.Build.Stamp.receipt`. -/
  pin : Socket T src.pos
  pos : 0 < pin.chip.bonus
  many : pin.chip.many = true → pin.chip.face = some 1 ∧ pin.chip.Static
  indiv : pin.chip.many = false →
    pin.chip.bonus = 1 ∧ Tendsto pin.chip.w later atTop ∧ ∃ v, pin.chip.face = some v

namespace Stamp

/-- In stamp, `chip` denotes `x.pin.chip`. See `FundamentalCurve.Var.Build.Stamp.due`, `FundamentalCurve.Var.Build.Stamp.paid`. -/
abbrev chip (x : Stamp T) := x.pin.chip

variable {x : Stamp T}

lemma active (x : Stamp T) : x.chip.face.isSome = true := by
  unfold chip
  cases e : x.pin.chip.many
  · obtain ⟨_,r⟩ := (x.indiv e).2.2; simp [r]
  · simp [(x.many e).1]

lemma abundant (h : x.chip.many = true) : len _ x.pin.pay = x.chip.bonus :=
  x.pin.slot.length (Chip.full_many h (x.many h).1)

lemma paid (h : x.chip.many = false) : x.chip.face = some (len _ x.pin.pay) := by
  obtain ⟨b,w,v,f⟩ := x.indiv h
  have e := x.pin.slot.length (Chip.full_single h f w)
  simpa [Socket.pay, chip, e, b] using f

end Stamp

variable (T)

omit [Ready t] [Serre.Available] in
lemma root_yield : YieldFull T root 1 := by
  simp [YieldFull, Yield, Layout.out_all, root, Deck.pay_none]

/-- In stamp, `anchor` denotes `Classical.choose (Stock.create (fun i ↦ i.npos) (fun _ ↦ zero_lt_one) (fun _ ↦ rfl) (root_yield T))`. See `FundamentalCurve.Var.Build.roots`, `FundamentalCurve.Var.Build.palette`. -/
def anchor : Stock T root := Classical.choose
  (Stock.create (fun i ↦ i.npos) (fun _ ↦ zero_lt_one) (fun _ ↦ rfl) (root_yield T))

/-- In stamp, `palette` denotes `⟨(anchor T).pay, Stamp T, Stamp.src, fun x ↦ x.pin.pay⟩`. See `FundamentalCurve.Var.Build.rel`, `FundamentalCurve.Var.Build.away`. -/
@[instance_reducible]
def palette : Palette (World R clock) :=
  ⟨(anchor T).pay, Stamp T, Stamp.src, fun x ↦ x.pin.pay⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
