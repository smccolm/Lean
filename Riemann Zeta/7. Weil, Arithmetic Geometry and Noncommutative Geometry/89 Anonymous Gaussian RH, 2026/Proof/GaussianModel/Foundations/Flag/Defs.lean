-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.LinearAlgebra.Lattice

noncomputable section
namespace GaussianFoundations
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]

/-- Conditions for flag with fields `finite`, `univ`, `tail`, `memLp`. See `Flag.isLaw`. -/
structure Flag.IsLaw (Y : ℝ → α) (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  univ : μ.real univ = rk (⊤ : α)
  tail (t : ℝ) : μ.real (Ici t) = rk (Y t)
  memLp : MemLp (fun x => x) 2 μ

variable (α) in
/-- Structure for flag with fields `step`, `antitone'`, `exists_law`. See `Flag.isLaw`. -/
structure Flag where
  /-- Field of `Flag` used by `Flag.law`. -/
  step : ℝ → α
  antitone' : Antitone step
  exists_law : ∃ μ, Flag.IsLaw step μ

namespace Flag

instance : FunLike (Flag α) ℝ α where
  coe := step
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

@[ext] theorem ext {y z : Flag α} (h : ∀ t, y t = z t) : y = z := DFunLike.ext _ _ h
@[simp] theorem coe_mk (Y : ℝ → α) (h h') : ⇑(mk Y h h') = Y := rfl
theorem antitone (y : Flag α) : Antitone y := y.antitone'
@[gcongr] theorem step_le (y : Flag α) {s t : ℝ} (h : s ≤ t) : y t ≤ y s := y.antitone h

instance : PartialOrder (Flag α) := .lift (fun y => (y : ℝ → α)) DFunLike.coe_injective

theorem le_def {y z : Flag α} : y ≤ z ↔ ∀ t, y t ≤ z t := .rfl

variable (y z : Flag α)

/-- `y.exists_law.choose`, as used in `Flag.law_Ici`, `Flag.law_univ`. -/
def law : Measure ℝ := y.exists_law.choose

theorem isLaw : IsLaw y y.law := y.exists_law.choose_spec
instance : IsFiniteMeasure y.law := y.isLaw.finite
@[simp] theorem law_univ : y.law.real univ = rk (⊤ : α) := y.isLaw.univ
@[simp] theorem law_Ici (t : ℝ) : y.law.real (Ici t) = rk (y t) := y.isLaw.tail t
theorem memLp : MemLp (fun x => x) 2 y.law := y.isLaw.memLp
@[fun_prop] theorem integrable : Integrable (fun x => x) y.law := y.memLp.integrable one_le_two
@[fun_prop] theorem integrable_sq : Integrable (fun x => x ^ 2) y.law := y.memLp.integrable_sq

/-- `∫ x, x ∂y.law`, as used in `Flag.mean_add`, `Flag.mean_sup`. -/
def mean : ℝ := ∫ x, x ∂y.law

/-- Conditions for flag with fields `fst`, `quadrant`. See `Flag.isJoint`. -/
structure IsJoint (μ : Measure (ℝ × ℝ)) : Prop where
  fst : μ.map Prod.fst = y.law
  quadrant (s t : ℝ) : μ.real (Ici s ×ˢ Ici t) = rk (y s ⊓ z t)

/-- `Classical.epsilon (IsJoint y z)`, as used in `Flag.joint_eq`, `Flag.joint_or`. -/
def joint : Measure (ℝ × ℝ) := Classical.epsilon (IsJoint y z)

/-- `∫ p, p.1 * p.2 ∂joint y z`, as used in `Flag.pair_le`, `Flag.pair_ind`. -/
def pair : ℝ := ∫ p, p.1 * p.2 ∂joint y z

instance : Norm (Flag α) := ⟨fun y => √(∫ x, x ^ 2 ∂y.law)⟩

/-- `√(∫ p, (p.1 - p.2) ^ 2 ∂joint y z)`, as used in `Flag.d2_sq`, `Flag.d2_eq`. -/
def d2 : ℝ := √(∫ p, (p.1 - p.2) ^ 2 ∂joint y z)

/-- `∀ᵐ x ∂y.law, x ∈ S`, as used in `Flag.LawSupportedIn.map`. -/
def LawSupportedIn (S : Set ℝ) : Prop := ∀ᵐ x ∂y.law, x ∈ S

/-- Conditions for flag with fields `bot`, `top`, `inf`, `sup`. See `Flag.In.add`. -/
structure IsLat (P : α → Prop) : Prop where
  bot : P ⊥
  top : P ⊤
  inf {a b} : P a → P b → P (a ⊓ b)
  sup {a b} : P a → P b → P (a ⊔ b)

/-- `∀ t, P (y t)`, as used in `Flag.Near.isIn`, `Flag.Euclid.isIn`. -/
def In (P : α → Prop) : Prop := ∀ t, P (y t)

variable (α β) in
/-- Structure for flag with fields including `toFun`, `mono'`, `bot'`, `top'`. See `Flag.Map.bot`. -/
structure Map where
  /-- Field of `Map` with values in `α → β`. -/
  toFun : α → β
  mono' : Monotone toFun
  bot' : toFun ⊥ = ⊥
  top' : toFun ⊤ = ⊤
  bound' : ∃ C : ℝ, ∀ a b, a ≤ b → rk (toFun b) - rk (toFun a) ≤ C * (rk b - rk a)

instance : FunLike (Map α β) α β where
  coe := Map.toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

end Flag
end GaussianFoundations
