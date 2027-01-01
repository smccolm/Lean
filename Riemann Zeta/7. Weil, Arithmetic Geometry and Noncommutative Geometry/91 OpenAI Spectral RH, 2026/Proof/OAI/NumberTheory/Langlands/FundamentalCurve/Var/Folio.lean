-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter
public import OAI.NumberTheory.Langlands.Charges

/-!
# Reading a masked exit

Given an individual probe plug in a metered scene, the extra
relation can be restricted by a finite list of tests:
on disjoint payout bands, require its image on that band
to land in a specified target on the original scene.
`Folio` packages such lists. `run` executes the tests.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

/-- A list of targets labelled by bands (lo,hi]. -/
abbrev Folio (α : Type) := List ((ℝ × ℝ) × α)

namespace Folio
variable {α β : Type}

/-- Predicate for folio used in `FundamentalCurve.Var.Folio.lay`, `FundamentalCurve.Var.Folio.Fits.mono`. -/
def Fits (J : Folio α) (w : ℝ) : Prop :=
  (∀ j ∈ J, 0 ≤ j.1.1 ∧ j.1.1 ≤ j.1.2 ∧ j.1.2 ≤ w) ∧
  J.Pairwise fun j k => Disjoint (Set.Ioc j.1.1 j.1.2) (Set.Ioc k.1.1 k.1.2)

/-- In folio, `label` denotes `J.map fun j => (j.1, f j.2)`. See `FundamentalCurve.Var.Folio.Fits.label`, `FundamentalCurve.Var.Folio.fees_label`. -/
def label (J : Folio α) (f : α → β) : Folio β :=
  J.map fun j => (j.1, f j.2)

/-- In folio, `fees` denotes `J.map fun j => ((j.1.2-j.1.1).toNNReal, j.2)`. See `FundamentalCurve.Var.Folio.lay`, `FundamentalCurve.Var.Folio.fees_cons`. -/
def fees (J : Folio α) : CutTilt α :=
  J.map fun j => ((j.1.2-j.1.1).toNNReal, j.2)

end Folio

variable {N : Ac.{0}} [Abel N] [Tensor N]
  {M : ModeAlg} {P : Palette N}
  {A : Shape} {X E : N}

/-- Exit rule: the band image should land in target U. -/
def covers {Y : N} (U : Sb (X ⊗ₒ E)) (x : Check Y) : Sb (X ⊗ₒ E ⊗ₒ Y) :=
  (X ◁ₐ (E ◁ₐ x.map)).pull (wing U ⊤)

/-- Carry a free spectator E (symmetric variant of `wing`). -/
def sail {Y : N} (U : Sb (X ⊗ₒ Y)) (E : N) : Sb (X ⊗ₒ E ⊗ₒ Y) :=
  flipWing (wing U ⊤)

namespace Meter
variable (L : Meter M P) (S : Scene P)

/-- In folio, `run` denotes `J.foldr (fun j T => T ⊓ covers j.2 (L.window p.stamp j.1.1 j.1.2)) (sail (S.link m (.leaf p)) E)`. See `FundamentalCurve.Var.Arc.test_apply`, `FundamentalCurve.Var.Spool.thread_run`. -/
def run (m : Machine P) (p : Plug P m.A)
    (J : Folio (Sb (m.amb ⊗ₒ E))) : Sb (m.amb ⊗ₒ E ⊗ₒ p.cash) :=
  J.foldr
    (fun j T => T ⊓ covers j.2 (L.window p.stamp j.1.1 j.1.2))
    (sail (S.link m (.leaf p)) E)

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
