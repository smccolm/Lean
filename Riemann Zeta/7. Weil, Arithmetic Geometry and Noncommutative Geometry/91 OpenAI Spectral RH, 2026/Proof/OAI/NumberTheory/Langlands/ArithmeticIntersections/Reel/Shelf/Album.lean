-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Blur
public import OAI.NumberTheory.Langlands.BLPush
public import OAI.NumberTheory.Langlands.BL.BLBT

/-!
# A literal shelf in formal bundles

Notation for interpreting a shelf in a local model. Here the
diagrams act on bounded lattices via actual bounded arrows.
We need valuation and thin-continuity calculations even in a
preliminary form with respect to any chosen (possibly non-faithful)
real length giving the correct rank to these bundles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf

open scoped Ac

variable {p : ℕ} [Fact p.Prime] {C : Ac.{0}} [Abel C] [Tau C]
  (d : Shelf p (BF C)) {X Y : Block}

/-- In album, `obj` denotes `(d a).obj X`. See `ArithmeticIntersections.Reel.Shelf.ReadyFor.win`, `ArithmeticIntersections.Reel.Shelf.ReadyFor.bound`. -/
abbrev obj (a : PosReal) (X : Block) : FB C :=
  (d a).obj X

/-- In album, `arrow` denotes `(d a).map M`. See `ArithmeticIntersections.Reel.Shelf.ReadyFor.bound`, `ArithmeticIntersections.Reel.Shelf.ReadyFor.sends`. -/
abbrev arrow (a : PosReal) (M : Ink X Y (QpBar p)) :
    Mor (bd C (d.obj a X)) (bd C (d.obj a Y)) :=
  (d a).map M

/-- Ready with respect to a given length. -/
abbrev ReadyFor (ℓ : Length C ℝ) : Prop :=
  d.Law (fun X => ℓ (win 1 X)) BF.Bound

/-- In album, `Ready` denotes `d.ReadyFor (len C)`. -/
abbrev Ready [Measured C] : Prop :=
  d.ReadyFor (len C)

/-- A frame transported from the origin, represented here by a push with
a low enough floor to make it redundant. `c` in unscaled units. -/
def imprint (a : PosReal) (F : Twist p X Y) (c : ℝ) : BL (d.obj a Y) :=
  BF.push (d.arrow a F.hom) (.base _) ((BL.base _).move (-(a * c)))

/-- In album, `carrier` denotes `d.obj r.a r.block`. See `ArithmeticIntersections.Reel.Shelf.ReadyFor.gap_dry`, `ArithmeticIntersections.Reel.Shelf.ReadyFor.gap_blur`. -/
abbrev carrier (r : Request p) : FB C := d.obj r.a r.block

/-- In album, `dry` denotes `d.imprint r.a (r.frame x) r.cost`. See `ArithmeticIntersections.Reel.Shelf.ReadyFor.gap_dry`, `ArithmeticIntersections.Reel.Shelf.ReadyFor.gap_blur`. -/
def dry (r : Request p) (x : r.f.Space) : BL (d.carrier r) :=
  d.imprint r.a (r.frame x) r.cost

variable {d} {ℓ : Length C ℝ}

namespace ReadyFor

variable (h : d.ReadyFor ℓ)
include h

lemma win (a : PosReal) (X : Block) :
    ℓ (Langlands.win 1 (d.obj a X)) = X.rank :=
  h.rank_eq a X

lemma bound (a : PosReal) {M : Ink X Y (QpBar p)} {c}
    (m : M.Small) (b : M.Bound c) :
    BF.Bound (d.arrow a M) (a * c) :=
  h.cost_bound a m b

variable {F : Twist p X Y} {c : ℝ}

/-- Construction for album used in `ArithmeticIntersections.Reel.Shelf.ReadyFor.widen`, `ArithmeticIntersections.Reel.Shelf.ReadyFor.act_mem`. -/
def turn (a : PosReal) (g : F.Good) :
    IsoA (bd C (d.obj a X)) (bd C (d.obj a Y)) where
  hom := d.arrow a F.hom
  inv := d.arrow a F.inv
  hom_inv := by
    unfold arrow
    rw [← (h.law a).seq g.small g.inv_small]
    refine Eq.trans ?_ ((h.law a).id _)
    exact (h.law a).congr (g.small.seq g.inv_small) g.left
  inv_hom := by
    unfold arrow
    rw [← (h.law a).seq g.inv_small g.small]
    refine Eq.trans ?_ ((h.law a).id _)
    exact (h.law a).congr (g.inv_small.seq g.small) g.right

lemma turn_seq (a : PosReal) {Z} {G : Twist p Y Z} (g : F.Good) (k : G.Good) :
    h.turn a (g.seq k) = (h.turn a g).trans (h.turn a k) :=
  IsoA.ext ((h.law a).seq g.small k.small)

open BL BF

lemma act_mem (a : PosReal) (g : F.Good) (b : F.Bound c) :
    act (h.turn a g) (base _) ∈ Set.Icc ((base _).move (-(a * c))) ((base _).move (a * c)) := by
  constructor
  · apply (le_act ..).mpr
    have u := ((bound_iff ..).mp (h.bound a g.inv_small b.inv)).move (-(a * c))
    rwa [move_move, add_neg_cancel, move_zero] at u
  · exact (act_le ..).mpr ((bound_iff ..).mp (h.bound a g.small b.hom))

lemma imprint_eq (a : PosReal) (g : F.Good) (b : F.Bound c) :
    d.imprint a F c = act (h.turn a g) (base _) :=
  le_antisymm
    ((push_le ..).mpr ⟨sends_act (h.turn a g) _, (h.act_mem a g b).1⟩)
    ((act_le ..).mpr (sends_push _ _ _))

lemma imprint_mem (a : PosReal) (g : F.Good) (b : F.Bound c) :
    d.imprint a F c ∈ Set.Icc ((base _).move (-(a * c))) ((base _).move (a * c)) := by
  rw [h.imprint_eq _ g b]
  exact h.act_mem _ g b

end ReadyFor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf
