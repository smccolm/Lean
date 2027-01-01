-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag.Split

/-! Additive accounting on split flags. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry

variable {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Flow α]

/-- Data for account with fields `flag`, `x`. See `ArithmeticIntersections.RowGeometry.Account.debt_le`, `ArithmeticIntersections.RowGeometry.Account.debt_nn`. -/
structure Account (α : Type*) [Lattice α] [OrderBot α] [Ranked α] [Flow α] where
  /-- Field of `Account` with type `Flag α`. See `ArithmeticIntersections.RowGeometry.Account.conclude`, `ArithmeticIntersections.RowGeometry.Account.Good`. -/
  flag : Flag α
  /-- Field of `Account` with type `α`. See `ArithmeticIntersections.RowGeometry.Account.conclude`, `ArithmeticIntersections.RowGeometry.Account.Split.meet`. -/
  x : α
  /-- Field of `Account` with type `α`. See `ArithmeticIntersections.RowGeometry.Account.conclude`, `ArithmeticIntersections.RowGeometry.Account.Split.meet`. -/
  y : α

namespace Account

variable (A : Account α)

/-- In account, `Good` denotes `A.flag.Home A.x ∧ A.flag.Home A.y`. -/
def Good : Prop := A.flag.Home A.x ∧ A.flag.Home A.y

/-- Conditions for account with fields including `flags`, `x`. See `ArithmeticIntersections.RowGeometry.Account.Split.debt`, `ArithmeticIntersections.RowGeometry.Account.Split.meet`. -/
structure Split (A B C : Account α) : Prop where
  flags : A.flag.Split B.flag C.flag
  x : A.x = B.x ⊔ C.x
  y : A.y = B.y ⊔ C.y
  left : B.Good
  right : C.Good

/-- In account, `charge` denotes `rk (A.x ⊓ A.y)`. See `ArithmeticIntersections.RowGeometry.Account.conclude`, `ArithmeticIntersections.RowGeometry.Account.Split.charge`. -/
def charge := rk (A.x ⊓ A.y)

/-- In account, `debt` denotes `gap (A.flag.tri D c) (A.x ⊔ A.y) + gap (A.x ⊓ A.y) (A.flag.tri H c)`. See `ArithmeticIntersections.RowGeometry.Account.debt_le`, `ArithmeticIntersections.RowGeometry.Account.debt_nn`. -/
def debt (D H c : ℝ) :=
  gap (A.flag.tri D c) (A.x ⊔ A.y) + gap (A.x ⊓ A.y) (A.flag.tri H c)

lemma debt_nn (D H c) : 0 ≤ A.debt D H c :=
  add_nonneg (gap_nonneg ..) (gap_nonneg ..)

lemma debt_le {D D' H : ℝ} (pos : 0 < D) (d : D ≤ D') (h : D' ≤ H) (c) :
    A.debt D H c ≤ A.debt D' D' c :=
  add_le_add
    (gap_mono_left (A.flag.tri_mono pos d le_rfl) _)
    (gap_anti_right (A.flag.tri_mono (pos.trans_le d) h le_rfl) _)

lemma conclude {D H c z : ℝ} (upper : A.charge ≤ z)
    (lower : z + A.debt D H c ≤ A.charge) :
    A.charge = z ∧ A.flag.tri D c ≤ A.x ⊔ A.y ∧ A.x ⊓ A.y ≤ A.flag.tri H c := by
  refine ⟨upper.antisymm ((le_add_of_nonneg_right (A.debt_nn ..)).trans lower),?_⟩
  have g : A.debt D H c ≤ 0 := by linarith
  exact ⟨gap_nonpos.mp ((le_add_of_nonneg_right (gap_nonneg ..)).trans g),
    gap_nonpos.mp ((le_add_of_nonneg_left (gap_nonneg ..)).trans g)⟩

namespace Split

variable {A} {B C : Account α} (s : A.Split B C)
include s

lemma meet : A.x ⊓ A.y = (B.x ⊓ B.y) ⊔ (C.x ⊓ C.y) := by
  rw [s.x,s.y]
  exact s.flags.meet s.left.1 s.right.1 s.left.2 s.right.2

lemma charge : A.charge = B.charge + C.charge := by
  rw [Account.charge,s.meet]
  exact s.flags.rank (s.left.1.of_le inf_le_left) (s.right.1.of_le inf_le_left)

lemma debt {D H} (dp : 0 < D) (hp : 0 < H) (c) :
    A.debt D H c ≤ B.debt D H c + C.debt D H c := by
  have join : A.x ⊔ A.y = (B.x ⊔ B.y) ⊔ (C.x ⊔ C.y) := by rw [s.x,s.y]; ac_rfl
  unfold Account.debt
  rw [s.flags.tri dp,s.flags.tri hp,join,s.meet]
  have gap_sup (x y u v : α) :
      gap (x ⊔ y) (u ⊔ v) ≤ gap x u + gap y v :=
    (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)
  exact (add_le_add (gap_sup ..) (gap_sup ..)).trans_eq (by ring)

end Split
end Account
end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry
