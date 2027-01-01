-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop

/-!
# Packaged scalar nodes and children
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

/-!
## Nodes with slots (packaged)
-/

section

/-- A node with a spool. -/
structure Hub (R : Arith) extends Node R where
  /-- Field of `Hub` with type `Spool X`. See `ArithmeticIntersections.Mixed.Hub.slot_ofReed`, `ArithmeticIntersections.Mixed.Hub.Covers.refine`. -/
  slot : Spool X

/-- In hub, `hub` denotes `⟨s.node w, s.slot w⟩`. See `ArithmeticIntersections.Mixed.Spindle.Valid.rich`, `ArithmeticIntersections.Mixed.Spindle.Valid.steps`. -/
@[instance_reducible] def Spindle.hub {R : Arith} (s : Spindle R) (w : ℝ) : Hub R :=
  ⟨s.node w, s.slot w⟩

end

/-!
## Children in a scalar diagram
-/

section

open scoped Ac

namespace Hub

variable {R : Arith} (n : Hub R)

/-- Canonical node at an index quotient. -/
@[instance_reducible] def child (i : Ix) : Hub R where
  X := n.X.drop (n.L i)
  L j := (n.X.dropGen (n.L i)).push (n.L (i + j))
  slot F f := (n.X.dropGen (n.L i)).push (n.slot F f)

/-- In hub, `proj` denotes `n.X.dropProj (n.L i)`. See `ArithmeticIntersections.Mixed.Hub.proj_epic`, `ArithmeticIntersections.Mixed.Hub.steps_proj`. -/
abbrev proj (i : Ix) : Mor n.X.obj (n.child i).X.obj :=
  n.X.dropProj (n.L i)

/-- In hub, `projG` denotes `n.X.dropGen (n.L i)`. See `ArithmeticIntersections.Mixed.Hub.ker_projG`, `ArithmeticIntersections.Mixed.Hub.projG_epic`. -/
abbrev projG (i : Ix) : Mor n.X.gen (n.child i).X.gen :=
  n.X.dropGen (n.L i)

open Classical in
/-- Transition between children at comparable indices. -/
def between (i j : Ix) : Mor (n.child i).X.obj (n.child j).X.obj :=
  if h : ∃ f, n.proj i ≫ₐ f = n.proj j then h.choose else 0

end Hub

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
