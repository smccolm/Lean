-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.PulseScene

/-!
# Lattice observations

`Watch Λ A` is just an observation function on a finite register.

* `Bits` supplies the binary activation needed for the initial,
  individual scalar pieces. Independent generator bits suffice.
* `Peak` uses pointwise control in place of the log moment condition.
  Any finite observation satisfies this for some thresholds.
* `Even` is an exact finite translation symmetry; e.g., if
  uniform modulo the denominator lattice.
* `Fed` is bits plus rich monitoring for the installation induction.
  `Wide` asks also for the Galois recolorings (horizontality).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period

variable {ι κ E : Type} [Fintype ι] [DecidableEq ι]

/-- Data for watch with fields `read`. See `ArithmeticShtukas.Pulse.Scene.Fed`, `ArithmeticShtukas.Pulse.Watch.Bit`. -/
@[ext]
structure Watch (Λ : Period ι) (A : Lab finiteKit) where
  /-- Field of `Watch` with type `A → Λ.rat`. See `ArithmeticShtukas.Pulse.Watch.Bit`, `ArithmeticShtukas.Pulse.Watch.Peak`. -/
  read : A → Λ.rat

variable {Λ : Period ι} {A A' : Lab finiteKit}
variable [Field E] [NumberField E]

namespace Watch

variable (z : Watch Λ A)

/-- Predicate for watch used in `ArithmeticShtukas.Pulse.Watch.Bits`. -/
def Bit (g : Λ.rat) : Prop :=
  ∃ f : A → A, Function.Involutive f ∧
    ∀ a, z.read a - z.read (f a) = g ∨ z.read a - z.read (f a) = -g

/-- In watch, `Bits` denotes `AddSubgroup.closure {g : Λ.rat | z.Bit g} = ⊤`. See `ArithmeticShtukas.Pulse.Scene.FedAt`. -/
def Bits : Prop :=
  AddSubgroup.closure {g : Λ.rat | z.Bit g} = ⊤

/-- In watch, `Peak` denotes `∃ e : E →+* ℂ, ∀ a i, ‖e (L.coord (z.read a) i)‖ ≤ Real.exp (B i)`. See `ArithmeticShtukas.Pulse.Scene.Size`. -/
def Peak (L : Lines ι E) (B : ι → ℝ) : Prop :=
  ∃ e : E →+* ℂ, ∀ a i, ‖e (L.coord (z.read a) i)‖ ≤ Real.exp (B i)

/-- In watch, `phys` denotes `Λ.phys (z.read a)`. See `ArithmeticShtukas.Pulse.Watch.Bound`. -/
def phys (a : A) : ι → ℝ := Λ.phys (z.read a)

/-- In watch, `Bound` denotes `∀ a, ‖z.phys a‖ ≤ R`. -/
def Bound (R : ℝ) : Prop := ∀ a, ‖z.phys a‖ ≤ R

/-- In watch, `view` denotes `digit _ _ ⟨place ℚ_[p] (z.read a), (z.read a).property p⟩`. See `ArithmeticShtukas.Pulse.Watch.Even`, `ArithmeticShtukas.Pulse.Scene.plays`. -/
def view {p : ℕ} [Fact p.Prime] (b : GL ι ℚ_[p]) (a : A) : Rel (Λ.fin p) b :=
  digit _ _ ⟨place ℚ_[p] (z.read a), (z.read a).property p⟩

/-- In watch, `Even` denotes `∀ d, ∃ f : Equiv.Perm A, ∀ a, z.view b (f a) = z.view b a + d`. See `ArithmeticShtukas.Pulse.Scene.Even`, `ArithmeticShtukas.Pulse.Scene.MonitorAt`. -/
def Even {p : ℕ} [Fact p.Prime] (b : GL ι ℚ_[p]) : Prop :=
  ∀ d, ∃ f : Equiv.Perm A, ∀ a, z.view b (f a) = z.view b a + d

/-- In watch, `join` denotes `⟨fun a => z.read a.1 + z'.read a.2⟩`. -/
def join (z' : Watch Λ A') : Watch Λ (A.prod A') :=
  ⟨fun a => z.read a.1 + z'.read a.2⟩

/-- In watch, `pull` denotes `⟨z.read ∘ f⟩`. -/
def pull (f : A' → A) : Watch Λ A' := ⟨z.read ∘ f⟩

end Watch

namespace Scene

variable (s : Scene ι E κ) [IsGalois ℚ E] [Fintype κ]
  (z : Watch s.Λ A)

/-- In watch, `Size` denotes `1 ≤ D ∧ ∃ B : ι → ℝ, z.Peak s.L B ∧ ∀ i, s.L.avg B i ≤ D + s.L.avg s.S.mass i`. -/
def Size (D : ℝ) : Prop :=
  1 ≤ D ∧ ∃ B : ι → ℝ, z.Peak s.L B ∧
    ∀ i, s.L.avg B i ≤ D + s.L.avg s.S.mass i

/-- In watch, `MonitorAt` denotes `s.Good v ∧ ∃ b, s.Large v b r ∧ z.Even b`. See `ArithmeticShtukas.Pulse.Scene.FedAt`, `ArithmeticShtukas.Pulse.Scene.Monitor`. -/
def MonitorAt (r : ℝ) {p : Nat.Primes} (v : AbovePrime E p) : Prop :=
  s.Good v ∧ ∃ b, s.Large v b r ∧ z.Even b

/-- Predicate for watch used in `ArithmeticShtukas.Pulse.Scene.Fed`, `ArithmeticShtukas.Pulse.Scene.WideAt`. -/
def FedAt (r : ℝ) : Prop :=
  z.Bits ∧ ∀ g : Gal(E/ℚ), ∃ (p : Nat.Primes) (v : AbovePrime E p),
    v.val.arFrob ℚ = g ∧ s.MonitorAt z r v

/-- In watch, `WideAt` denotes `∀ σ, (s.recolor σ).FedAt z r`. See `ArithmeticShtukas.Pulse.Scene.Wide`. -/
def WideAt (r : ℝ) : Prop :=
  ∀ σ, (s.recolor σ).FedAt z r

/-- In watch, `Monitor` denotes `s.MonitorAt z 0 v`. -/
abbrev Monitor {p : Nat.Primes} (v : AbovePrime E p) := s.MonitorAt z 0 v
/-- In watch, `Fed` denotes `s.FedAt z 0`. -/
abbrev Fed := s.FedAt z 0
/-- In watch, `Wide` denotes `s.WideAt z 0`. -/
abbrev Wide := s.WideAt z 0

end Scene

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
