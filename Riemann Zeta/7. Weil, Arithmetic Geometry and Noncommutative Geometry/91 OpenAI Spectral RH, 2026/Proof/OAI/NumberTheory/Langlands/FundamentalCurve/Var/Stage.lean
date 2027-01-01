-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Alg
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.TensorCoherence
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# The A stage

Basic algebraic objects for variation (P2).

* `Stage`: one neutral slot in category C per noise value, equipped with a
  prescribed joint subspace for pairing slots. Words `Ctx Noise` hold
  independent copies (noise values fixed!). Also an arbitrary passive
  amplifier from category N. Each room has its own domain of regular cuts
  with a Hermitian degree.
* `Matching w`: perfect matching of the slots of w, built up pair-by-pair.
* `Roster w E ι`: register `ι` of sectors in passive amplifier `E`;
  for each sector a matching and a passive factor. Defines a carrier in
  the room (`w`, `E`). Euler inequalities hold on such carriers if the
  roster is `Split`; `Matching.mean` gives exact slopes, even horizontally.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

/-- Parameter `x` in the pivot matrix `[[x,1/2],[1/2,y]]`. -/
abbrev Noise := ↥(Set.Icc (7/8 : ℝ) (9/8))

/-- Data for stage with fields including `amp`, `slot`. See `FundamentalCurve.Var.Stage.left`, `FundamentalCurve.Var.Stage.right`. -/
structure Stage (M : ModeAlg) (N C : Ac.{0}) [Tensor N] [Abel C] [Tensor C] where
  /-- Field of `Stage` with type `TFun N C`. See `FundamentalCurve.Var.Stage.Horizons.finite`, `FundamentalCurve.Mirror.produce`. -/
  amp : TFun N C
  /-- Field of `Stage` with type `Noise → C`. See `FundamentalCurve.Var.Stage.Horizons.finite`, `FundamentalCurve.AlignCal.matched`. -/
  slot : Noise → C
  /-- Field of `Stage` with type `∀ x y, Sb (slot x ⊗ₒ slot y)`. See `FundamentalCurve.Var.Stage.matched`. -/
  pair : ∀ x y, Sb (slot x ⊗ₒ slot y)
  /-- Field of `Stage` with type `∀ (w : Ctx Noise) (E : N), Sb (w.eval slot ⊗ₒ amp E) → Prop`. See `FundamentalCurve.Var.Stage.left`, `FundamentalCurve.Var.Stage.right`. -/
  Regular : ∀ (w : Ctx Noise) (E : N), Sb (w.eval slot ⊗ₒ amp E) → Prop
  /-- Degree matrix; used on regular cuts. -/
  g : ∀ (w : Ctx Noise) (E : N), Sb (w.eval slot ⊗ₒ amp E) → M.Sq w.pos

variable {M : ModeAlg} {N C : Ac.{0}}
variable {w w' : Ctx Noise} {E F : N}

namespace Stage

variable [Tensor N] [Abel C] [Tensor C] (S : Stage M N C)

/-- In stage, `room` denotes `w.eval S.slot ⊗ₒ S.amp E`. See `FundamentalCurve.Var.Stage.left`, `FundamentalCurve.Var.Stage.right`. -/
abbrev room (w : Ctx Noise) (E : N) : C :=
  w.eval S.slot ⊗ₒ S.amp E

/-- In stage, `move` denotes `w.eval S.slot ◁ₐ S.amp.map f`. See `FundamentalCurve.AlignCal.flow`, `FundamentalCurve.Spindle.Tied.image`. -/
def move (w : Ctx Noise) (f : Mor E F) : Mor (S.room w E) (S.room w F) :=
  w.eval S.slot ◁ₐ S.amp.map f

/-- In stage, `join` denotes `(tInterchange ..).trans ((IsoA.refl _).tensor (S.amp.mul E F))`. See `FundamentalCurve.Spindle.Socket.join`, `FundamentalCurve.Var.Terrace.manor_join`. -/
def join (w w' : Ctx Noise) (E F : N) :
    IsoA (S.room w E ⊗ₒ S.room w' F) (S.room (w.pair w') (E ⊗ₒ F)) :=
  (tInterchange ..).trans ((IsoA.refl _).tensor (S.amp.mul E F))

/-- In stage, `reindex` denotes `(e.coh S.slot).tensor (.refl _)`. See `FundamentalCurve.AlignCal.widen_rect`. -/
def reindex (e : w.Iso w') (E : N) : IsoA (S.room w E) (S.room w' E) :=
  (e.coh S.slot).tensor (.refl _)

end Stage

/-- Matching in the construction of stage. See `FundamentalCurve.Var.Badge.patch_eq`, `FundamentalCurve.Var.Matching.J_mul`. -/
inductive Matching : Ctx Noise → Type
  | unit : Matching .one
  | pair (x y : Noise) : Matching (.pair (.leaf x) (.leaf y))
  | join {w w' : Ctx Noise} (l : Matching w) (r : Matching w') : Matching (w.pair w')
  | reindex {w w' : Ctx Noise} (m : Matching w) (e : w.Iso w') : Matching w'

namespace Matching

/-- Construction for stage used in `FundamentalCurve.Var.Stage.matched`. -/
def eval [Abel C] [Tensor C] (slot : Noise → C)
    (success : ∀ x y, Sb (slot x ⊗ₒ slot y)) (m : Matching w) : Sb (w.eval slot) :=
  Matching.rec
    (motive := fun w _ => Sb (w.eval slot))
    ⊤ success
    (fun _ _ l r => l.tensor r)
    (fun _ e l => (e.coh slot).hom.push l)
    m

/-- In stage, `det` denotes `x.val * y.val - 1/4`. See `FundamentalCurve.Var.Matching.yield_pair`, `FundamentalCurve.Var.Matching.det_one_pair`. -/
def det (x y : Noise) : ℝ := x.val * y.val - 1/4

variable (M) in
/-- In stage, `pairMean` denotes `(-M.a / det x y) • Matrix.fromBlocks (y.val • 1) ((-1/2 : ℝ) • 1) ((-1/2 : ℝ) • 1) (x.val • 1)`. See `FundamentalCurve.Var.Matching.mean`. -/
def pairMean (x y : Noise) : M.Sq (Unit ⊕ Unit) :=
  (-M.a / det x y) •
    Matrix.fromBlocks (y.val • 1) ((-1/2 : ℝ) • 1) ((-1/2 : ℝ) • 1) (x.val • 1)

variable (M) in
/-- Construction for stage used in `FundamentalCurve.Var.Matching.mean_center`, `FundamentalCurve.Var.Matching.price_center`. -/
def mean (m : Matching w) : M.Sq w.pos :=
  Matching.rec
    (motive := fun w _ => M.Sq w.pos)
    0 (pairMean M)
    (fun _ _ l r => Matrix.fromBlocks l 0 0 r)
    (fun _ e l => l.submatrix e.equiv.symm e.equiv.symm)
    m

end Matching

/-- Data for stage with fields `mat`, `p`. See `FundamentalCurve.Var.Arc.width`, `FundamentalCurve.Var.Arc.flag_le`. -/
structure Roster (w : Ctx Noise) (E : N) (ι : Type) where
  /-- Field of `Roster` with type `ι → Matching w`. See `FundamentalCurve.Spindle.sizeSector`, `FundamentalCurve.Var.Arc.width_flag`. -/
  mat : ι → Matching w
  /-- Field of `Roster` with type `ι → N`. See `FundamentalCurve.Mirror.root_exit`, `FundamentalCurve.Mirror.Mantle.feed`. -/
  p : ι → N
  /-- Field of `Roster` with type `∀ i, Mor (p i) E`. See `FundamentalCurve.Var.Arc.width_flag`, `FundamentalCurve.Var.Arc.width_runner`. -/
  enter : ∀ i, Mor (p i) E

variable {ι : Type}

namespace Roster

/-- Predicate for stage used in `FundamentalCurve.Var.Roster.Split.apart`, `FundamentalCurve.Var.Arc.width`. -/
def Split (r : Roster w E ι) : Prop :=
  ∃ π : (i : ι) → Mor E (r.p i), (∀ i, r.enter i ≫ₐ π i = aid _) ∧
    ∀ {i j}, i ≠ j → r.enter i ≫ₐ π j = 0

/-- Construction for stage used in `FundamentalCurve.Mirror.Sheet.tensor`. -/
def tensor [Tensor N] {κ : Type} (r : Roster w E ι) (s : Roster w' F κ) :
    Roster (w.pair w') (E ⊗ₒ F) (ι × κ) where
  mat i := (r.mat i.1).join (s.mat i.2)
  p i := r.p i.1 ⊗ₒ s.p i.2
  enter i := r.enter i.1 ⊗ₐ s.enter i.2

/-- Construction for stage used in `FundamentalCurve.Mirror.Sheet.amp`. -/
def amp [Tensor N] (r : Roster w E ι) (F : N) : Roster w (E ⊗ₒ F) ι where
  mat := r.mat
  p i := r.p i ⊗ₒ F
  enter i := r.enter i ▷ₐ F

end Roster

namespace Stage

variable [Tensor N] [Abel C] [Tensor C] (S : Stage M N C)

/-- In stage, `matched` denotes `m.eval S.slot S.pair`. See `FundamentalCurve.AlignCal.matched`, `FundamentalCurve.Spindle.sizeSector`. -/
def matched (m : Matching w) : Sb (w.eval S.slot) :=
  m.eval S.slot S.pair

/-- In stage, `sector` denotes `(S.matched (r.mat i)).tensor (S.amp.map (r.enter i)).range`. See `FundamentalCurve.Spindle.sizeSector`, `FundamentalCurve.Spindle.sizeSectorCol`. -/
def sector (r : Roster w E ι) (i : ι) : Sb (S.room w E) :=
  (S.matched (r.mat i)).tensor (S.amp.map (r.enter i)).range

/-- In stage, `carrier` denotes `Finset.univ.sup (S.sector r)`. See `FundamentalCurve.Var.Stage.CutIn.top`, `FundamentalCurve.Var.Stage.Horizons.net_carrier`. -/
def carrier [Fintype ι] (r : Roster w E ι) : Sb (S.room w E) :=
  Finset.univ.sup (S.sector r)

/-- Uncentered Euler coefficient (raw, not divided by total rank). -/
def euler [Measured C] [Fintype ι] (r : Roster w E ι) (X Y : M.Sq w.pos) : ℝ :=
  ∑ i, (len C).sb (S.sector r i) * M.cost ((r.mat i).mean M) X Y

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
