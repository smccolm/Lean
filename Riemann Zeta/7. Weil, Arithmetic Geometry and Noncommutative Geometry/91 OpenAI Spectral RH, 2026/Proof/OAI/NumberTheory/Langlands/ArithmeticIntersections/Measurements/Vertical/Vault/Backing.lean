-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Core
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers

/-!
# The kit-backed reserve

An acceptance witness identifies the template extractor with a kernel
for a kit, at fixed caps. Its variables are interpreted as live signals
of the required grades. Definitions; proofs in
separate files.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

namespace Vault

open Template

variable [Finite L] {c : LocalScene p N}
variable {d : Cap c.s p N L}

/-- Data for backing. Stamp, oscillator caps, gauges that turn the oscillator
endpoint bundles into the template's auxiliary slots, and installed signals. -/
structure Backing (c : LocalScene p N) (d : Cap c.s p N L) where
  /-- Field of `Backing` with type `Kit c.s p N L`. See `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.Cert.uses`, `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.agrees_pair`. -/
  K : Kit c.s p N L
  /-- Field of `Backing` with type `L → d.tag.Val → c.s.ι → Poly p Var`. See `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.Cert.uses`, `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.agrees_pair`. -/
  stampVal : L → d.tag.Val → c.s.ι → Poly p Var
  /-- Field of `Backing` with type `Caps`. See `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.kernel`. -/
  caps : Caps
  /-- Field of `Backing` with type `Gauge c.budget (c.frame.lhs K.osc noPenalty caps) (.ofSlots d.input)`. See `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.kernel`. -/
  src : Gauge c.budget (c.frame.lhs K.osc noPenalty caps) (.ofSlots d.input)
  /-- Field of `Backing` with type `Gauge c.budget (c.frame.rhs K.osc noPenalty caps) (.ofSlots d.output)`. See `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.kernel`. -/
  dst : Gauge c.budget (c.frame.rhs K.osc noPenalty caps) (.ofSlots d.output)
  /-- Field of `Backing` with type `d.Var → Signal p L`. See `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.agrees_pair`, `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.subst`. -/
  actual : d.Var → Signal p L

namespace Backing

variable (e : Backing c d)

/-- In backing, `stamp` denotes `⟨d.tag, e.stampVal, .nil⟩`. -/
abbrev stamp : Stamp c.s p N L := ⟨d.tag, e.stampVal, .nil⟩

/-- In backing, `subst` denotes `MvPolynomial.bind₁ (fun j => e.actual j l)`. See `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.Cert.uses`, `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.Agrees`. -/
abbrev subst (l : L) : Poly p d.Var →ₐ[QpBar p] Poly p Var :=
  MvPolynomial.bind₁ (fun j => e.actual j l)

/-- Construction for backing used in `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.kernel_add`, `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.agrees_pair`. -/
abbrev kernel (l : L) (i : c.s.ι)
    (b : (Bundle.ofSlots d.output).Row i) (a : (Bundle.ofSlots d.input).Row i)
    (P : Poly p Var) : QpBar p :=
  e.dst.factor i b * e.src.factor i a *
  c.frame.kernel e.K.osc e.caps l i (e.dst.row i b) (e.src.row i a) P

/-- Plug-and-extract = actual signal substitution and gauged kernel on the stamp.
All polynomials at once since decks vary with the component index. -/
def Agrees (z : d.Signal) : Prop :=
  ∀ l t i b a P, d.get l t i b a (d.plug z P) =
    e.kernel l i b a (e.stampVal l t i * e.subst l P)

/-- Conditions for backing with fields including `good`, `legal`. See `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.Cert.uses`, `ArithmeticIntersections.Measurements.Vertical.Vault.Backing.agrees_pair`. -/
structure Cert (z : d.Signal) (cash fund : Probe c.D.data L) : Prop where
  good : e.K.Good
  legal : e.stamp.Legal e.K.osc
  live : ∀ j, e.K.Live 0 (e.actual j)
  supply : ∀ j, Supply c 1 e.K (0,0) (e.actual j) (d.weight j)
  agrees : e.Agrees z
  bound : total c cash e.K e.stamp ≤ fund

end Backing

/-- In backing, `reserve` denotes `∃ e : Backing c d, e.Cert z cash fund`. -/
def reserve (c : LocalScene p N) : Reserve c.frame c.reader where
  accept d z cash fund := ∃ e : Backing c d, e.Cert z cash fund

end Vault

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
