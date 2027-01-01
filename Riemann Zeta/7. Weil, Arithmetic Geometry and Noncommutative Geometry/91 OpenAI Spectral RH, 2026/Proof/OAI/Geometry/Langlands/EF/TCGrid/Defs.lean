-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Word

/-!
# TCGrid: columnwise tensor calculus

Elementary trivalent representability of columns; used for sparse planner
and descriptor tensors in EF.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF

/-- Data for defs with fields `N`, `w`. See `EF.TCGrid.Has.pi`, `EF.TCGrid.Has.tc`. -/
structure TCGrid where
  /-- Field of `TCGrid` with type `ℕ`. See `EF.TCGrid.bitpair`, `EF.TCGrid.seq_col`. -/
  N : ℕ
  /-- Field of `TCGrid` with type `ℕ`. See `EF.TCGrid.large'`, `EF.TCGrid.Col.bin`. -/
  w : ℕ
  large : 1000 ≤ w
  fits : N < 2^w

namespace TCGrid

variable (g : TCGrid) {γ X Y ι : Type} [Bits X] [Bits Y] [Finite ι]

/-- Allowance at step k. -/
def cost (k : ℕ) : ℕ := g.N * (g.w * k)^10

/-- A TC realization on encodings. -/
def Has (enc : γ → X) (k : ℕ) (f : γ → Y) : Prop :=
  ∃ t : X → Y, TC (g.cost k) t ∧ ∀ a, t (enc a) = f a

/-- A column of bounded naturals. -/
structure Col (enc : γ → X) (k : ℕ) (f : γ → ι → ℕ) : Prop where
  card : Nat.card ι ≤ g.N
  bound : ∀ a i, f a i < 2^(g.w*k)
  has : g.Has enc k (fun a i => BitVec.ofNat (g.w*k) (f a i))

end TCGrid
end OAI.Geometry.Langlands.EF
