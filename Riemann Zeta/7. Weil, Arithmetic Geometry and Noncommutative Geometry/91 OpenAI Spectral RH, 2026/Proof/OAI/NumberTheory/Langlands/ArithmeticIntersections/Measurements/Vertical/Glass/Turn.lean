-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Insert
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Pane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Feed

/-!
The gate for translating an endpoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- End in the construction of turn. See `ArithmeticIntersections.Measurements.Vertical.Glass.End.fixed`, `ArithmeticIntersections.Measurements.Vertical.Glass.bound_jump`. -/
inductive End where
 | row
 | power

namespace End

/-- Construction for turn used in `ArithmeticIntersections.Measurements.Vertical.Glass.End.time_eq`, `ArithmeticIntersections.Measurements.Vertical.Glass.End.score_eq`. -/
def low : End → Port → Bool
  | row, r => r.rowFirst
  | power, r => !r.rowFirst

/-- Construction for turn used in `ArithmeticIntersections.Measurements.Vertical.Glass.End.time_eq`, `ArithmeticIntersections.Measurements.Vertical.Glass.slide_ends`. -/
def time : End → Port → ℝ
  | row, r => r.row
  | power, r => r.power

/-- Construction for turn used in `ArithmeticIntersections.Measurements.Vertical.Glass.gauss_jump`, `ArithmeticIntersections.Measurements.Vertical.Glass.slide_ends`. -/
def b : End → Port → ℝ
  | row, r => r.bRow
  | power, r => r.bPower

/-- Construction for turn used in `ArithmeticIntersections.Measurements.Vertical.Glass.End.score_eq`, `ArithmeticIntersections.Measurements.Vertical.Glass.gauss_jump`. -/
def cost : End → Port → ℝ
  | row, r => -r.bRow
  | power, r => r.bPower

theorem time_eq (k : End) (r : Port) : r.time (k.low r) = k.time r := by
  by_cases h : r.row ≤ r.power
  · cases k <;> simp [Port.time,Port.lo,Port.hi,Port.rowFirst,h,time,low]
  have h' := le_of_not_ge h
  cases k <;> simp [Port.time,Port.lo,Port.hi,Port.rowFirst,h,h',time,low]

set_option backward.isDefEq.respectTransparency.types false in
theorem score_eq (k : End) (r : Port) : r.score none (k.low r) = fun x ↦ k.cost r * x := by
  cases k <;> simp only [Port.score,low,Port.inScore,Port.outScore]
  all_goals cases r.rowFirst <;> rfl

/-- Construction for turn used in `ArithmeticIntersections.Measurements.Vertical.Glass.End.trans_tile`, `ArithmeticIntersections.Measurements.Vertical.Glass.End.transPanel`. -/
def transVal : End → Var → Poly p Var → Poly p Var → Poly p Var
  | row, o, D, Q => shearPoly o D Q
  | power, _, _, Q => Q

/-- Construction for turn used in `ArithmeticIntersections.Measurements.Vertical.Glass.End.transStamp`. -/
abbrev transPanel (k : End) (o : Var) (D : Signal p L) (G : Panel s p L) : Panel s p L :=
  { G with val := fun l i y x => k.transVal o (D l) (G.val l i y x) }

/-- In turn, `transStamp` denotes `⟨T.tag, (fun l t i ↦ k.transVal o (D l) (T.val l t i)), T.rack.map (k.transPanel o D)⟩`. See `ArithmeticIntersections.Measurements.Vertical.Glass.End.fixed`, `ArithmeticIntersections.Measurements.Vertical.Glass.End.trans_tile`. -/
abbrev transStamp (k : End) (o : Var) (D : Signal p L) (T : Stamp s p N L) :
    Stamp s p N L :=
  ⟨T.tag, (fun l t i ↦ k.transVal o (D l) (T.val l t i)), T.rack.map (k.transPanel o D)⟩

theorem trans_tile (k : End) (o : Var) (D : Signal p L) (T : Stamp s p N L)
    (l t i y x) :
    (k.transStamp o D T).tile l t i y x = k.transVal o (D l) (T.tile l t i y x) := by
  cases k
  · rw [Stamp.tile,Stamp.tile,transVal,map_mul,Rack.val,Rack.val]
    refine congrArg₂ (· * ·) rfl ?_
    exact ((shearPoly o (D l)).toMonoidHom.map_finprod (Set.toFinite _)).symm
  · rfl

theorem fixed (k : End) (o : Var) (D : Signal p L) (T : Stamp s p N L)
    (h : ∀ l t i, Free o (T.val l t i))
    (hr : ∀ j l i y x, Free o ((T.rack.cell j).val l i y x)) :
    k.transStamp o D T = T := by
  cases k
  · refine congrArg₂ (Stamp.mk T.tag) (funext fun l ↦ funext fun t ↦
      funext fun i ↦ free_fix (h l t i) _) ?_
    refine congrArg (Rack.mk T.rack.board) (funext fun j => ?_)
    exact congrArg (fun v => { T.rack.cell j with val := v }) (funext fun l => funext fun i =>
      funext fun y => funext fun x => free_fix (hr j l i y x) _)
  · rfl

/-- Construction for turn used in `ArithmeticIntersections.Measurements.Vertical.Glass.bound_jump`, `ArithmeticIntersections.Measurements.Vertical.Glass.gauss_jump`. -/
def jump {R : Type} [Semiring R] : End → ℕ → ℕ → R → R
  | row, a,b => binom b a
  | power, a,b => binom a b

end End

/-- Data for turn with fields `k`, `o`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.fed`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.paid`. -/
structure Turn where
  /-- Field of `Turn` with type `End`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.contract`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.old`. -/
  k : End
  /-- Field of `Turn` with type `Var`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.fed`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.paid`. -/
  o : Var
  /-- Field of `Turn` with type `Port`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.fed`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.paid`. -/
  r : Port
  /-- Field of `Turn` with type `ℕ`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.contract`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.seat_sum`. -/
  n : ℕ

namespace Turn

variable (u : Turn)

/-- In turn, `pane` denotes `⟨u.k.low u.r,{u.o},u.n⟩`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.old_eq`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.contract`. -/
def pane : Pane := ⟨u.k.low u.r,{u.o},u.n⟩

/-- In turn, `time` denotes `u.k.time u.r`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.fed`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.one`. -/
def time := u.k.time u.r
/-- In turn, `rate` denotes `u.k.b u.r`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.paid`. -/
def rate := u.k.b u.r

/-- In turn, `one` denotes `.one u.time`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.contract`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.gate`. -/
abbrev one : Gate s p L := .one u.time

/-- In turn, `jump` denotes `u.k.jump (x.a u.o) (x.b u.o)`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.patch`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.script`. -/
def jump {G : Gate s p L} {i} (x : Path G i) {J} : Poly p J → Poly p J :=
  u.k.jump (x.a u.o) (x.b u.o)

/-- Construction for turn used in `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.contract`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.gate`. -/
def patch (D : Signal p L) : Patch (s := s) (p := p) (L := L) u.one :=
  fun l _ _ x ↦ u.jump x (D l)

variable (f : Frame s) (M : Osc p L) (d : Penalty) (q : Caps) (D : Signal p L)

/-- In turn, `gate` denotes `(u.pane.plug f M d q u.one).make (u.patch D)`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.fed`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.paid`. -/
def gate : Gate s p L :=
  (u.pane.plug f M d q u.one).make (u.patch D)

/-- In turn, `script` denotes `fun _ _ i y x ↦ u.jump ((u.pane.plug f M d q u.one).path i y x) (.X ())`. See `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.fed`, `ArithmeticIntersections.Measurements.Vertical.Glass.Turn.paid`. -/
def script : Script (u.gate f M d q D) Unit :=
  fun _ _ i y x ↦ u.jump ((u.pane.plug f M d q u.one).path i y x) (.X ())

end Turn
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
