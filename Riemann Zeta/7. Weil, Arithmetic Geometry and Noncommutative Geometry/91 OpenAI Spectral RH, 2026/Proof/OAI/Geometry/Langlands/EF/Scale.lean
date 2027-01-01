-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Shared scale notation for EF
-/

@[expose] public section

namespace OAI.Geometry.Langlands.EF

/-- Sizes. First `L` is fixed sufficiently large, then `n` tends to infinity. -/
structure Scale where
  /-- Field of `Scale` with type `Nat`. See `EF.Scale.b_eq`, `EF.Tag.Ladder.g_hi`. -/
  L : Nat
  /-- Field of `Scale` with type `Nat`. See `EF.Scale.H_eq`, `EF.Scale.P_eq`. -/
  n : Nat

/-- Binary vector space. -/
abbrev Face (m : ℕ) := Fin m → ZMod 2

namespace Scale

variable (s : Scale)

/-- In scale, `t` denotes `2 ^ s.n`. See `EF.Scale.b_eq`, `EF.Scale.r_eq`. -/
def t : Nat := 2 ^ s.n
theorem t_eq : s.t = 2 ^ s.n := rfl
attribute [irreducible] t

/-- In scale, `b` denotes `s.t ^ s.L`. See `EF.Scale.b_eq`, `EF.Scale.f_eq`. -/
def b : Nat := s.t ^ s.L
theorem b_eq : s.b = s.t ^ s.L := rfl
attribute [irreducible] b

/-- In scale, `h` denotes `s.b ^ 100`. See `EF.Scale.h_eq`, `EF.Scale.r_eq`. -/
def h : Nat := s.b ^ 100
theorem h_eq : s.h = s.b ^ 100 := rfl
attribute [irreducible] h

/-- In scale, `Q` denotes `2 ^ s.n ^ 3`. See `EF.Scale.Q_eq`, `EF.Scale.r_eq`. -/
def Q : Nat := 2 ^ s.n ^ 3
theorem Q_eq : s.Q = 2 ^ s.n ^ 3 := rfl
attribute [irreducible] Q

/-- In scale, `P` denotes `2 ^ s.n ^ 4`. See `EF.Scale.P_eq`, `EF.Assembly.Slot.pkt_val`. -/
def P : Nat := 2 ^ s.n ^ 4
theorem P_eq : s.P = 2 ^ s.n ^ 4 := rfl
attribute [irreducible] P

/-- In scale, `H` denotes `2 ^ s.n ^ 6`. See `EF.Scale.H_eq`, `EF.Scale.card_lane`. -/
def H : Nat := 2 ^ s.n ^ 6
theorem H_eq : s.H = 2 ^ s.n ^ 6 := rfl
attribute [irreducible] H

/-- In scale, `T` denotes `2 ^ s.n ^ 10`. See `EF.Scale.T_eq`, `EF.Scale.e_eq`. -/
def T : Nat := 2 ^ s.n ^ 10
theorem T_eq : s.T = 2 ^ s.n ^ 10 := rfl
attribute [irreducible] T

/-- In scale, `r` denotes `2 ^ s.h * s.Q / s.t`. See `EF.Scale.e_eq`, `EF.Scale.r_eq`. -/
def r : Nat := 2 ^ s.h * s.Q / s.t
theorem r_eq : s.r = 2 ^ s.h * s.Q / s.t := rfl
attribute [irreducible] r

/-- In scale, `e` denotes `s.r * s.T`. See `EF.Scale.e_eq`, `EF.Scale.tiny_eq`. -/
def e : Nat := s.r * s.T
theorem e_eq : s.e = s.r * s.T := rfl
attribute [irreducible] e

/-- In scale, `tiny` denotes `s.e / 2 ^ (i * s.n ^ 2)`. See `EF.Scale.tiny_eq`, `EF.Glue.xv_N`. -/
def tiny (i : Nat) : Nat := s.e / 2 ^ (i * s.n ^ 2)
theorem tiny_eq (i : Nat) : s.tiny i = s.e / 2 ^ (i * s.n ^ 2) := rfl
attribute [irreducible] tiny

/-- In scale, `f` denotes `s.b ^ 40`. See `EF.Scale.f_eq`, `EF.Assembly.Slot.pkt_val`. -/
def f : Nat := s.b ^ 40
theorem f_eq : s.f = s.b ^ 40 := rfl
attribute [irreducible] f

/-- Exponent slot. -/
abbrev Cost := BitVec (s.h ^ 2)

/-- In scale, `exp` denotes `(j.toNat : Int) - 2 ^ (s.h ^ 2 - 1)`. See `EF.Glue.align`, `EF.Glue.combine`. -/
def exp (j : s.Cost) : Int := (j.toNat : Int) - 2 ^ (s.h ^ 2 - 1)

/-- Worker subindex within each of the H lanes. -/
abbrev Core := Fin (s.T / s.H)

/-- XOR symmetry group. -/
abbrev Lane := Face (s.n ^ 6)

theorem card_lane : Nat.card s.Lane = s.H := by
  rw [Nat.card_eq_fintype_card, s.H_eq]
  simp [Lane, Face, ZMod.card]

end Scale

end OAI.Geometry.Langlands.EF
