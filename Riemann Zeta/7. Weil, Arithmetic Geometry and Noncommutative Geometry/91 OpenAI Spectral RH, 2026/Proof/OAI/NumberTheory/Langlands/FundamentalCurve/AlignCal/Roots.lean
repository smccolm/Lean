-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage
public import OAI.NumberTheory.Langlands.BiproDefs

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section
open scoped Ac


open Var

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] {σ : Type}

/-- Presentation of an A roster. Keeps each sector separate at the API. -/
structure Roots (S : Stage M N C) (w : Ctx Noise) (X : σ → C) where
  /-- Field of `Roots` with type `σ → N`. See `FundamentalCurve.AlignCal.Roots.incl`, `FundamentalCurve.AlignCal.Roots.proj`. -/
  tail : σ → N
  /-- Field of `Roots` with type `σ → Matching w`. See `FundamentalCurve.Mirror.Shuttle.cost`, `FundamentalCurve.AlignCal.Ink.promote`. -/
  mat : σ → Matching w
  /-- Field of `Roots` with type `∀ i, Mor (X i) (S.room w (tail i))`. See `FundamentalCurve.AlignCal.Roots.incl`, `FundamentalCurve.AlignCal.Roots.proj`. -/
  enter : ∀ i, Mor (X i) (S.room w (tail i))

namespace Roots

variable {S : Stage M N C} {w : Ctx Noise} {X : σ → C}

/-- Conditions for roots with fields `monic`, `range`. See `FundamentalCurve.AlignCal.Roots.Valid.after`, `FundamentalCurve.AlignCal.Roots.Valid.boost`. -/
structure Valid (r : Roots S w X) : Prop where
  monic (i : σ) : (r.enter i).Monic
  range (i : σ) : (r.enter i).range = (S.matched (r.mat i)).tensor ⊤

variable [Finite σ]

/-- In roots, `roster` denotes `⟨r.mat, r.tail, bipro.incl _⟩`. See `FundamentalCurve.AlignCal.Roots.Valid.push_face`, `FundamentalCurve.AlignCal.Roots.Valid.incl_map_range`. -/
def roster (r : Roots S w X) : Roster w (bipro r.tail) σ :=
  ⟨r.mat, r.tail, bipro.incl _⟩

/-- In roots, `map` denotes `bipro.desc (fun i => r.enter i ≫ₐ S.move w (bipro.incl _ i))`. See `FundamentalCurve.AlignCal.Roots.incl`, `FundamentalCurve.AlignCal.Roots.proj`. -/
def map (r : Roots S w X) : Mor (bipro X) (S.room w (bipro r.tail)) :=
  bipro.desc (fun i => r.enter i ≫ₐ S.move w (bipro.incl _ i))

/-- In roots, `Regular` denotes `S.Regular w _ (r.map.push U)`. See `FundamentalCurve.Mirror.Shuttle.semi`, `FundamentalCurve.AlignCal.Ink.promote`. -/
def Regular (r : Roots S w X) (U : Sb (bipro X)) : Prop :=
  S.Regular w _ (r.map.push U)

/-- In roots, `g` denotes `S.g w _ (r.map.push U)`. See `FundamentalCurve.Mirror.Shuttle.semi`, `FundamentalCurve.AlignCal.Ink.promote`. -/
def g (r : Roots S w X) (U : Sb (bipro X)) :=
  S.g w _ (r.map.push U)

end Roots
end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
