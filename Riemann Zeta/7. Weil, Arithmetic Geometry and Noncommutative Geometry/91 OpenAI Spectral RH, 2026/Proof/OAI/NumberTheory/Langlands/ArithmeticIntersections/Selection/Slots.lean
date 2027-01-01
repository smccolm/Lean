-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid
public import OAI.Combinatorics.Langlands.RatApprox

/-!
# Slots for gridded repetitions

These are the indices of the repetitions `part t` of ordinary labels,
at the finite level. For combining repetitions there are two factors:

* a concatenation factor sized additively in t (eventually, using exact
  rounding),
* a cube for splitting in half.

The two needn't cohere associatively. Each flip on the cube needs to be
compatible with concatenation and with halving across *other* axes.
The concatenation size can absorb encoding one extra bit in order to
construct the halving bijection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open Combinatorics.Langlands

open Filter Topology

namespace Slot

/-- In slots, `copies` denotes `max 1 (scaledNat n t)`. See `ArithmeticIntersections.Selection.Slot.copies_eq`, `ArithmeticIntersections.Selection.Slot.card_small`. -/
def copies (t : Time) (n : ℕ) : ℕ := max 1 (scaledNat n t)

instance (t : Time) (n : ℕ) : NeZero (copies t n) :=
  ⟨(lt_of_lt_of_le zero_lt_one (le_max_left ..)).ne'⟩

theorem copies_eq (t : Time) : ∀ᶠ n in atTop, copies t n = scaledNat n t := by
  filter_upwards [(tendsto_scaledNat t.property.le).eventually_const_lt t.property] with n h
  rw [copies, max_eq_right]
  rw [lt_div_iff₀ (by positivity), zero_mul] at h
  exact_mod_cast h

/-- In slots, `Dim` denotes `Fin n → Bool`. See `ArithmeticIntersections.Selection.Slot.dim_ne`, `ArithmeticIntersections.Selection.Slot.pair_comm`. -/
abbrev Dim (n : ℕ) := Fin n → Bool
/-- In slots, `Bits` denotes `Dim n → Bool`. See `ArithmeticIntersections.Selection.Slot.card_small`, `ArithmeticIntersections.Selection.Slot.flip_apply`. -/
abbrev Bits (n : ℕ) := Dim n → Bool

end Slot

/-- In slots, `Slot` denotes `Fin (Slot.copies t n) × Slot.Bits n`. See `ArithmeticIntersections.Selection.Slot.join_ok`, `ArithmeticIntersections.Selection.Slot.join_map`. -/
abbrev Slot (t : Time) (n : ℕ) := Fin (Slot.copies t n) × Slot.Bits n

namespace Slice

open Slot

/-- In slots, `OK` denotes `copies d.lhs n + copies d.rhs n = copies d.total n`. See `ArithmeticIntersections.Selection.Slice.eventually_OK`, `ArithmeticIntersections.Selection.Slot.join_ok`. -/
def OK (d : Slice) (n : ℕ) : Prop :=
  copies d.lhs n + copies d.rhs n = copies d.total n

theorem eventually_OK (d : Slice) : ∀ᶠ n in atTop, d.OK n := by
  filter_upwards [copies_eq d.lhs, copies_eq d.rhs, copies_eq d.total,
    eventually_scaledNat_add d.lhs.property.le d.rhs.property.le] with n l r tot h
  rwa [OK, l, r, tot, ← d.add, eq_comm]

end Slice

namespace Slot

/-- In slots, `dim` denotes `fun k => i k`. See `ArithmeticIntersections.Selection.Slot.dim_ne`, `ArithmeticIntersections.Selection.Slot.pair_comm`. -/
def dim (i : Axis) (n : ℕ) : Dim n := fun k => i k

theorem dim_ne {i j} (h : i ≠ j) : ∀ᶠ n in atTop, dim i n ≠ dim j n := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  filter_upwards [eventually_gt_atTop k] with n hn
  exact fun eq => hk (congrFun eq ⟨k,hn⟩)

section
variable {t : Time} {n : ℕ}

/-- Construction for slots used in `ArithmeticIntersections.Selection.Slot.flip_half`, `ArithmeticIntersections.Selection.Slot.pair_comm`. -/
def flip (i : Axis) (t : Time) (n : ℕ) : Slot t n ≃ Slot t n :=
  Function.Involutive.toPerm
    (fun x => (x.1, Function.update x.2 (dim i n) (!x.2 (dim i n)))) (by
      intro x
      simp)

/-- Construction for slots used in `ArithmeticIntersections.Selection.Slot.pair_comm`, `ArithmeticIntersections.Selection.Slot.pair_flip`. -/
def pair (p : Dim n) :
    Slot t n ⊕ Slot t n ≃ Slot t n ⊕ Slot t n :=
  let e := Equiv.boolProdEquivSum (Slot t n)
  e.symm.trans <| (Function.Involutive.toPerm (α := Bool × Slot t n)
    (fun x => (x.2.2 p, x.2.1, Function.update x.2.2 p x.1)) (by
      intro x; simp)).trans e

/-- Construction for slots used in `ArithmeticIntersections.Selection.Slot.combine`. -/
def twist (n : ℕ) : (d : Slice) →
    Slot d.lhs n ⊕ Slot d.rhs n ≃ Slot d.lhs n ⊕ Slot d.rhs n
  | .plus .. => Equiv.refl _
  | .half i _ => pair (dim i n)

/-- Construction for slots used in `ArithmeticIntersections.Selection.Slot.flip_concat`, `ArithmeticIntersections.Selection.Slot.combine`. -/
def concat (d : Slice) (ok : d.OK n) :
    Slot d.lhs n ⊕ Slot d.rhs n ≃ Slot d.total n :=
  (Equiv.sumProdDistrib ..).symm.trans
    ((finSumFinEquiv.trans (finCongr ok)).prodCongr (Equiv.refl _))

/-- In slots, `combine` denotes `(twist n d).trans (concat d ok)`. See `ArithmeticIntersections.Selection.Slot.join_ok`, `ArithmeticIntersections.Selection.Slot.flip_half`. -/
def combine (d : Slice) (ok : d.OK n) :
    Slot d.lhs n ⊕ Slot d.rhs n ≃ Slot d.total n :=
  (twist n d).trans (concat d ok)

theorem flip_concat (i : Axis) (d : Slice) (ok : d.OK n) (x) :
    flip i _ _ (concat d ok x) =
      concat d ok (x.map (flip i _ _) (flip i _ _)) := by cases x <;> rfl

theorem flip_apply (i : Axis) (x : Slot t n) :
    flip i _ _ x = (x.1, Function.update x.2 (dim i n) (!x.2 (dim i n))) := rfl

theorem pair_flip (i : Axis) (x : Slot t n ⊕ Slot t n) :
    (pair (dim i n) x).map (flip i _ _) (flip i _ _) = pair (dim i n) x.swap := by
  rcases x with x | x <;> cases hb : x.2 (dim i n) <;>
    simp [pair, hb, flip_apply]

theorem pair_comm (i : Axis) {p : Dim n} (hp : p ≠ dim i n)
    (x : Slot t n ⊕ Slot t n) :
    (pair p x).map (flip i _ _) (flip i _ _) =
      pair p (x.map (flip i _ _) (flip i _ _)) := by
  rcases x with x | x <;> cases hb : x.2 p <;>
    simp [pair, hb, flip_apply, hp, hp.symm, Function.update_comm hp]

theorem flip_half (i : Axis) (t : Time) (ok : (Slice.half i t).OK n)
    (x : Slot t.half n ⊕ Slot t.half n) :
    flip i t n (combine (.half i t) ok x) =
      combine (.half i t) ok x.swap := by
  rw [combine, Equiv.trans_apply, Equiv.trans_apply, flip_concat i _ ok]
  exact congrArg (concat _ ok) (pair_flip i x)

end

theorem flip_combine (i : Axis) (d : Slice) (h : d.axis ≠ some i) :
    ∀ᶠ n in atTop, ∀ (ok : d.OK n) (x),
      flip i _ _ (combine d ok x) =
        combine d ok (x.map (flip i _ _) (flip i _ _)) := by
  simp_rw [combine, Equiv.trans_apply, flip_concat]
  cases d with
  | plus => exact Eventually.of_forall fun _ _ _ => rfl
  | half j t =>
    have hne : j ≠ i := by rintro rfl; exact h rfl
    filter_upwards [dim_ne hne] with n hn ok x
    exact congrArg (concat _ ok) (pair_comm i hn x)

end Slot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
