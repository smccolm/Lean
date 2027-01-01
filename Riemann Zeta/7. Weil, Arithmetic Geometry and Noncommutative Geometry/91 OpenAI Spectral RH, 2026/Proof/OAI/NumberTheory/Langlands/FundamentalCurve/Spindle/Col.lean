-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pack

/-!
# Column arities
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac

variable {C : Ac}

/-- Arity of an additive column operation. -/
inductive Col where
  | zero
  | one
  | plus (left right : Col)

namespace Col

/-- Positions. -/
@[instance_reducible] def pos : Col → Type
  | .zero => Empty
  | .one => Unit
  | .plus c d => c.pos ⊕ d.pos

instance instFintypePos : (c : Col) → Fintype c.pos
  | .zero => inferInstanceAs (Fintype Empty)
  | .one => inferInstanceAs (Fintype Unit)
  | .plus c d =>
    letI := instFintypePos c
    letI := instFintypePos d
    inferInstanceAs (Fintype (_ ⊕ _))

/-- Construction for col used in `FundamentalCurve.Spindle.Col.af_leg`, `FundamentalCurve.Spindle.Col.af_one`. -/
@[instance_reducible] def eval : Col → C → C
  | .zero, _ => 0
  | .one, X => X
  | .plus c d, X => bip (c.eval X) (d.eval X)

/-- Construction for col used in `FundamentalCurve.Spindle.Col.af_leg`, `FundamentalCurve.Spindle.Col.add_back`. -/
def pack : (c : Col) → (X : C) → Pack X (c.eval X) c.pos
  | .zero, X => Pack.zero X
  | .one, X => Pack.one X
  | .plus c d, X => (c.pack X).plus (d.pack X)

/-- Choose an arity with specified number of positions. -/
theorem exists_pos (ι : Type) [Finite ι] : ∃ c : Col, Nonempty (ι ≃ c.pos) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨c, ⟨g⟩⟩ := ih
    exact ⟨c, ⟨e.symm.trans g⟩⟩
  | h_empty => exact ⟨.zero, ⟨Equiv.equivOfIsEmpty _ Empty⟩⟩
  | h_option ih =>
    obtain ⟨c, ⟨g⟩⟩ := ih
    exact ⟨.plus c .one, ⟨(Equiv.optionCongr g).trans (Equiv.optionEquivSumPUnit _)⟩⟩

/-- In col, `num` denotes `(exists_pos ι).choose`. See `FundamentalCurve.Spindle.Col.lin_copies`, `FundamentalCurve.Spindle.Col.mem_num_repeatCut`. -/
def num (ι : Type) [Finite ι] : Col := (exists_pos ι).choose
/-- In col, `positions` denotes `(exists_pos ι).choose_spec.some`. See `FundamentalCurve.Spindle.Col.lin_copies`, `FundamentalCurve.Spindle.Col.copies`. -/
def positions (ι : Type) [Finite ι] : ι ≃ (num ι).pos := (exists_pos ι).choose_spec.some

/-- In col, `copies` denotes `((num ι).pack X).re (positions ι)`. See `FundamentalCurve.Spindle.Col.lin_copies`, `FundamentalCurve.Spindle.Col.mem_num_repeatCut`. -/
def copies (ι : Type) [Fintype ι] (X : C) : Pack X ((num ι).eval X) ι :=
  ((num ι).pack X).re (positions ι)

end Col
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
