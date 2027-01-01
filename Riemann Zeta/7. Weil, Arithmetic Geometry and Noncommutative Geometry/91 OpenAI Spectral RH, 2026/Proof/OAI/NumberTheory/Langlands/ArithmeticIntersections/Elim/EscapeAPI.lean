-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalFamily
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Reach

/-!
# Escape property under zone stability (statement)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

variable {O : Arith} {ι : Type}

/-- A limit of hubs. -/
structure HubLimit (U : UFrame ι) (h : ι → Hub O) (k : Hub O) where
  /-- Field of `HubLimit` with type `Arith`. -/
  L : Arith
  /-- Field of `HubLimit` with type `Map k.R L`. -/
  s : Map k.R L
  /-- Field of `HubLimit` with type `ALim U (fun i => (h i).R) s`. -/
  core : ALim U (fun i => (h i).R) s
  /-- Field of `HubLimit` with type `DiagonalFamily core.pass (fun i => (h i).m) k.m`. -/
  diag : DiagonalFamily core.pass (fun i => (h i).m) k.m

/-- Stable under arithmetic ultralimits. -/
def Zone.Stable (Z : Zone O) : Prop :=
  ∀ {ι : Type} (U : UFrame ι) [U.CI] {h : ι → Hub O}, (∀ i, Z (h i)) →
    ∀ k, HubLimit U h k → Z k

/-- Elimination theorem for stable zones. -/
class EscapeAPI : Prop where
  escapes {O : Arith} [Full O] [Trimmed O] (r : Resources O)
      {Z : Zone O} (stable : Z.Stable) : Escapes Z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
