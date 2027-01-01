-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Coin.MarkMeet


/-!
# A badge challenge and its frame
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

variable {J : Type} [Fintype J]

/-- Overlay challenge. -/
structure Round (C : Coin T J) where
  /-- Field of `Round` with type `Machine (palette T)`. See `FundamentalCurve.Var.Build.Round.off`, `FundamentalCurve.Var.Build.Round.one`. -/
  m : Machine (palette T)
  /-- Field of `Round` with type `Shape`. See `FundamentalCurve.Var.Build.Round.off`, `FundamentalCurve.Var.Build.Round.one`. -/
  w : Shape
  /-- Field of `Round` with type `w.pos ↪ m.A.pos`. See `FundamentalCurve.Var.Build.Round.signal`, `FundamentalCurve.Var.Build.Round.place_mark`. -/
  f : w.pos ↪ m.A.pos
  /-- Field of `Round` with type `Equiv.Perm w.pos`. See `FundamentalCurve.Var.Build.Round.fresh_spent`, `FundamentalCurve.Var.Build.Round.fresh_width`. -/
  σ : Equiv.Perm w.pos
  inv : Function.Involutive σ

namespace Round
open Sum Classical

variable {C : Coin T J} (r : Round C)

/-- In round, `cells` denotes `r.m.pins.pos ⊕ r.w.pos × J`. See `FundamentalCurve.Var.Build.Round.off`, `FundamentalCurve.Var.Build.Round.one`. -/
abbrev cells := r.m.pins.pos ⊕ r.w.pos × J
/-- In round, `rows` denotes `r.m.A.pos ⊕ r.cells`. See `FundamentalCurve.Var.Build.Round.good`, `FundamentalCurve.Var.Build.Round.display`. -/
abbrev rows := r.m.A.pos ⊕ r.cells

/-- In round, `thread` denotes `if x.1 = y.1 then C.intra x.2 y.2 else if r.σ x.1 = y.1 then C.cross x.2 y.2 else 0`. See `FundamentalCurve.Var.Build.Round.lace`. -/
def thread (x y : r.w.pos × J) : LProfile G :=
  if x.1 = y.1 then C.intra x.2 y.2
  else if r.σ x.1 = y.1 then C.cross x.2 y.2 else 0

/-- Construction for round used in `FundamentalCurve.Var.Build.Round.frame`. -/
def lace : r.cells → r.cells → LProfile G
  | inr x, inr y => r.thread x y
  | _, _ => 0

/-- Construction for round used in `FundamentalCurve.Var.Build.Round.off`, `FundamentalCurve.Var.Build.Round.one`. -/
def frame : Frame T r.m.A.pos r.cells where
  chip := Sum.elim (pins r.m.pins) (fun j ↦ C.mount j.2 (r.f j.1))
  lace := r.lace
  pure := by
    rintro (_|x) (_|y) <;> try exact T.wave.zero
    rw [lace, thread]; split
    · exact C.pureIn ..
    split
    · exact C.pureCross ..
    exact T.wave.zero
  rev := by
    rintro (_|x) (_|y) <;> rw [lace, lace] <;> try simp
    rw [thread, thread]
    split
    · rename_i h; rw [ite_eq_left h.symm]; exact C.revIn ..
    · rename_i n
      rw [ite_eq_right (Ne.symm n), show r.σ y.1 = x.1 ↔ r.σ x.1 = y.1 from r.inv.eq_iff.trans eq_comm]
      split
      · exact C.revCross ..
      · simp
  diag := by rintro (_|_) <;> simp [lace,thread,C.diag]
  skip := by
    rintro (_|x) (_|y) h <;> try rfl
    change (C.pin x.2).many = true at h
    rw [C.false_pin] at h; cases h

/-- In round, `stage` denotes `flat r.m (C.board.copies r.w)`. See `FundamentalCurve.Var.Build.Round.good`, `FundamentalCurve.Var.Build.Round.display`. -/
@[instance_reducible]
def stage : Board T.d r.rows (r.m.amb ⊗ₒ r.w.pow C.pay) :=
  flat r.m (C.board.copies r.w)

lemma good : r.stage.Good r.frame.plan :=
  flat_fit r.m (Board.Good.pair roots_good (spool_good _)) (C.good.copies _)

lemma bonus :
    r.frame.bonus = (meter T).bonuses r.m.pins * C.scale ^ Fintype.card r.w.pos := by
  rw [Frame.bonus, Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  change (∏ _ : r.w.pos, C.scale) = _
  simp

/-- Row of a chip in slot i. -/
def at_ (i : r.w.pos) (j : J) : r.rows := inr (inr (i,j))

/-- In round, `plain` denotes `bar r.m.pins inl (inr ∘ inl)`. See `FundamentalCurve.Var.Build.Round.base`, `FundamentalCurve.Var.Build.Round.display`. -/
def plain : Rule T.d r.rows :=
  bar r.m.pins inl (inr ∘ inl)

/-- In round, `rsvp` denotes `C.clasp (r.at_ i)`. See `FundamentalCurve.Var.Build.Round.one`, `FundamentalCurve.Var.Build.Round.lace_eq`. -/
def rsvp (i : r.w.pos) := C.clasp (r.at_ i)

/-- In round, `localMark` denotes `r.plain ⊓ C.mark (inl (r.f i)) (r.at_ i)`. See `FundamentalCurve.Var.Build.Round.one`, `FundamentalCurve.Var.Build.Round.display`. -/
def localMark (i : r.w.pos) :=
  r.plain ⊓ C.mark (inl (r.f i)) (r.at_ i)

/-- In round, `connector` denotes `if i = r.σ i then (⊤ : Rule T.d r.rows) else C.bridge (r.at_ i) (r.at_ (r.σ i))`. See `FundamentalCurve.Var.Build.Round.display`, `FundamentalCurve.Var.Build.Round.lace_eq`. -/
def connector (i : r.w.pos) :=
  if i = r.σ i then (⊤ : Rule T.d r.rows)
  else C.bridge (r.at_ i) (r.at_ (r.σ i))

/-- In round, `result` denotes `C.badge.overlay (scene T) r.m r.w r.f r.σ`. See `FundamentalCurve.Var.Build.Round.rank`, `FundamentalCurve.Var.Build.Round.display`. -/
def result : Sb (r.m.amb ⊗ₒ r.w.pow C.pay) :=
  C.badge.overlay (scene T) r.m r.w r.f r.σ

end Round
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
