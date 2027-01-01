-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-! The tile leasing interface for calibration. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror


open scoped Ac

namespace Press

variable {N : Ac} [Tensor N]

/-- Data for lease with fields `q`, `emits`. See `FundamentalCurve.Mirror.Press.Lease.all_q`, `FundamentalCurve.Mirror.Press.Lease.paste_q`. -/
structure Lease (τ L : Type) (X : N) where
  /-- Field of `Lease` with type `L → ℤ`. See `FundamentalCurve.Mirror.Press.Lease.all_q`, `FundamentalCurve.Mirror.Press.Lease.paste_q`. -/
  q : L → ℤ
  /-- Field of `Lease` with type `L → ℤ → (τ → Mor X X) → Prop`. See `FundamentalCurve.Mirror.Press.Lease.all_emits`, `FundamentalCurve.Mirror.Press.Lease.paste_emits`. -/
  emits : L → ℤ → (τ → Mor X X) → Prop

variable {τ L K : Type} {X Y : N}

/-- Construction for lease used in `FundamentalCurve.Mirror.Press.Lease.paste`. -/
def Lease.idle (τ L : Type) (X : N) : Lease τ L X where
  q _ := 0
  emits _ d f := d = 0 ∧ f = (fun _ => aid X)

/-- Construction for lease used in `FundamentalCurve.Mirror.Press.Capsule.rate`. -/
def Lease.pull (a : Lease τ L X) (p : K → L) : Lease τ K X where
  q x := a.q (p x)
  emits x := a.emits (p x)

/-- Construction for lease used in `FundamentalCurve.Mirror.Press.Lease.paste`. -/
def Lease.tensor (a : Lease τ L X) (b : Lease τ L Y) :
    Lease τ L (X ⊗ₒ Y) where
  q x := a.q x + b.q x
  emits x d f := ∃ m n g h, a.emits x m g ∧ b.emits x n h ∧ d = m+n ∧ f = fun t => g t ⊗ₐ h t

/-- Leaseability. -/
abbrev Signs (τ : Type) (N : Ac) :=
  ∀ {L : Type} [AddCommGroup L] {X : N}, Lease τ L X → Prop

/-- Conditions for lease with fields `zero`, `idle`. See `FundamentalCurve.Mirror.Press.Capsule.relay`, `FundamentalCurve.Mirror.Press.Capsule.payment`. -/
structure Signs.Closed (p : Signs τ N) : Prop where
  zero {L : Type} [AddCommGroup L] {X : N} {a : Lease τ L X} :
    p a → a.emits 0 0 (fun _ => aid X)
  idle (L : Type) [AddCommGroup L] (X : N) : p (Lease.idle τ L X)
  pull {L K : Type} [AddCommGroup L] [AddCommGroup K] {X : N} {a : Lease τ L X} :
    p a → ∀ v : K →+ L, p (a.pull v)
  tensor {L : Type} [AddCommGroup L] {X Y : N} {a : Lease τ L X} {b : Lease τ L Y} : p a → p b → p (a.tensor b)

end Press

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
