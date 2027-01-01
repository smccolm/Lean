-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module
public import OAI.NumberTheory.Langlands.RibbonBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Valid ribbons in an arithmetic category -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Ribbon
open ArithmeticIntersections
open scoped Ac

variable {R : Arith}

/-- In arith, `bun` denotes `I.obj e`. See `Ribbon.fits_mul`, `Ribbon.fits_unit`. -/
abbrev bun (I : Ribbon R.B) (e : ℝ) : R.Bundle := I.obj e

/-- Coherent neutral ribbons, indexed by energy (negative log rank). -/
structure Valid (I : Ribbon R.B) : Prop where
  neutral (e : ℝ) : (I.bun e).Neutral
  rank (e : ℝ) : (I.bun e).rank = Real.exp (-e)

theorem Valid.exists_rank {I : Ribbon R.B} (h : I.Valid) {a : ℝ} (ha : 0 < a) :
    ∃ A : R.Bundle, A.Neutral ∧ A.rank = a :=
  ⟨I.bun (-Real.log a), h.neutral _, by rw [h.rank, neg_neg, Real.exp_log ha]⟩

/-- In arith, `cancelObjIso` denotes `R.obj.iso (I.cancelIso e)`. -/
def cancelObjIso (I : Ribbon R.B) (e : ℝ) :
    IsoA ((I.bun e).tensor (I.bun (-e))).obj R.unit.obj :=
  R.obj.iso (I.cancelIso e)
