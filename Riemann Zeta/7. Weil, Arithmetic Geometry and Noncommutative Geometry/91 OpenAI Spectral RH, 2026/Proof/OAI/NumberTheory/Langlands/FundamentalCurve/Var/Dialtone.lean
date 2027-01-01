-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Shuttle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Word
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Fresh
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Oracle

/-!
# Single-session base slots
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

open AlignCal

/-- Data for dialtone with fields `s`, `leaf`. See `FundamentalCurve.Var.Dialtone.dini`, `FundamentalCurve.Var.Dialtone.left`. -/
structure Dialtone (g : Gallery D) where
  /-- Field of `Dialtone` with type `Noise → Session g Unit`. See `FundamentalCurve.Var.Dialtone.sees`, `FundamentalCurve.Var.Dialtone.read_half`. -/
  s : Noise → Session g Unit
  leaf (x) : (s x).Sees (g.star (.leaf x))

lemma Dialtone.exists [SurfaceTheorem] (g : Gallery D)
    (vary : ∀ r, 0 < r → ∃ E : N, len N E = r) :
    Nonempty (Dialtone g) :=
  ⟨fun x => (g.star (.leaf x)).fresh vary,fun _ => .self _⟩

namespace Dialtone
variable (R : Dialtone g)

/-- In dialtone, `source` denotes `(D.S.rel (R.s x).scene).obj`. See `FundamentalCurve.Var.Dialtone.half_wire`, `FundamentalCurve.Var.Dialtone.len_source`. -/
abbrev source (x) := (D.S.rel (R.s x).scene).obj

/-- In dialtone, `slot` denotes `R.source x ⊗ₒ D.B.coin`. See `FundamentalCurve.Var.Dialtone.dini`, `FundamentalCurve.Var.Dialtone.left`. -/
abbrev slot (x) := R.source x ⊗ₒ D.B.coin

/-- Construction for dialtone used in `FundamentalCurve.Var.Dialtone.read_half`, `FundamentalCurve.Var.Dialtone.dot`. -/
@[instance_reducible]
def slotPack (x) : Pack (R.s x) D.B.coin (R.slot x) where
  load := (D.S.rel (R.s x).scene).incl ▷ₐ _
  monic := Mor.Monic.tensor (Sb.incl_monic _) (IsoA.refl _).hom_monic
  range := by rw [Mor.range_tensor,Sb.range_incl,Mor.range_aid]

lemma len_source (x) : len N (R.source x) = 1 := (R.s x).total

lemma len_slot (x) : len N (R.slot x) = 1 :=
  (R.slotPack x).len_eq.trans D.badge.one

/-- Construction for dialtone used in `FundamentalCurve.Var.Dialtone.read_wire`, `FundamentalCurve.Var.Dialtone.pair`. -/
abbrev pack (w : Ctx Noise) :
    Pack (Session.word w R.s) (D.purse w) (w.eval R.slot) :=
  Pack.word w (A := fun _ => D.B.coin) R.slotPack

lemma sees (w : Ctx Noise) : (Session.word w R.s).Sees (g.star w) := by
  induction w using Ctx.induction with
  | one => rintro _ ⟨i,_⟩; exact Empty.elim i
  | leaf => exact R.leaf _
  | pair w v l r =>
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact l.left _ ⟨i,rfl⟩
    | inr i => exact r.right _ ⟨i,rfl⟩

/-- In dialtone, `pair` denotes `(R.pack (Badge.twins x y)).read (g.star _) (D.pattern (.pair x y))`. See `FundamentalCurve.Var.Dialtone.left`, `FundamentalCurve.Var.Dialtone.valid`. -/
def pair (x y : Noise) :=
  (R.pack (Badge.twins x y)).read (g.star _) (D.pattern (.pair x y))

variable (H : House g V C)
variable {s t : Shape}

/-- The same rule across all labellings. -/
abbrev Script (D : Arc M N) (s : Shape) (E : N) :=
  Rule (D.Mat s) (s.pow D.B.coin ⊗ₒ E)

/-- In dialtone, `narrow` denotes `fun x => ((R.pack ⟨s,x⟩).amp E).read (g.star _) T`. See `FundamentalCurve.Var.Dialtone.dini`, `FundamentalCurve.Var.Dialtone.low_play`. -/
def narrow (T : Script D s E) : Families R.slot s E :=
  fun x => ((R.pack ⟨s,x⟩).amp E).read (g.star _) T

/-- In dialtone, `wide` denotes `fun x => (H.hall ⟨s,x⟩ E).view (g.star _) T`. See `FundamentalCurve.Var.Dialtone.dini`, `FundamentalCurve.Var.Dialtone.wide_duet`. -/
def wide (T : Script D s E) : Families H.slot s (H.amp E) :=
  fun x => (H.hall ⟨s,x⟩ E).view (g.star _) T

/-- Construction for dialtone used in `FundamentalCurve.Var.Dialtone.left`, `FundamentalCurve.Var.Dialtone.turn`. -/
@[instance_reducible]
def oracle : Oracle H.theater where
  slot := R.slot
  pair := R.pair
  Plays s E p q := ∃ T : Script D s E, D.Formula T ∧ p = R.narrow T ∧ q = wide H T

lemma low_play {T : Script D s E} (t : D.Formula T) :
    ∃ q, (R.oracle H).Plays s E (R.narrow T) q :=
  ⟨_,T,t,rfl,rfl⟩

end Dialtone
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
