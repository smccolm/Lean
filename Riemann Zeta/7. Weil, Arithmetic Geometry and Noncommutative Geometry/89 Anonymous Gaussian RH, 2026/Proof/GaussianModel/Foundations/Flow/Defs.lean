-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations
open Filter Topology

/-- Structure for flow with fields including `carrier`, `pos`, `pos_mul`, `abs_pos_sub_le`. See `Flow.pos_one`. -/
structure Flow : Type 1 where
  /-- Field of `Flow` used by `Flow.pos_one`, `Flow.pos_inv`. -/
  carrier : Type
  [group : Group carrier]
  [metric : MetricSpace carrier]
  [proper : ProperSpace carrier]
  [left : IsIsometricSMul carrier carrier]
  [right : IsIsometricSMul carrierᵐᵒᵖ carrier]
  /-- Field of `Flow` used by `Flow.pos_one`, `Flow.pos_inv`. -/
  pos : carrier → ℝ
  pos_mul : ∀ z z', pos (z * z') = pos z + pos z'
  abs_pos_sub_le : ∀ z z', |pos z - pos z'| ≤ dist z z'
  isCompact_ker : IsCompact {z | pos z = 0}
  /-- Field of `Flow` used by `Flow.real_neg`, `Flow.real_sub`. -/
  real : ℝ → carrier
  real_add : ∀ s t, real (s + t) = real s * real t
  pos_real : ∀ t, pos (real t) = t
  real_comm : ∀ t z, real t * z = z * real t
  dist_real : ∀ s t, dist (real s) (real t) = |s - t|

namespace Flow

instance : CoeSort Flow Type := ⟨carrier⟩
attribute [coe] carrier
attribute [instance] group metric proper left right
attribute [simp] pos_mul pos_real dist_real

variable (Z : Flow)

theorem dist_mul_mul_le (a b a' b' : Z) : dist (a * b) (a' * b') ≤ dist a a' + dist b b' := by
  simpa using dist_triangle (a * b) (a' * b) (a' * b')

instance : IsUniformGroup Z where
  uniformContinuous_div := (LipschitzWith.of_dist_le_mul (K := 2) fun p q : Z × Z => by
    have := Z.dist_mul_mul_le p.1 p.2⁻¹ q.1 q.2⁻¹
    rw [dist_inv_inv] at this
    rw [div_eq_mul_inv, div_eq_mul_inv, Prod.dist_eq]
    push_cast
    linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)] :
    LipschitzWith 2 fun p : Z × Z => p.1 / p.2).uniformContinuous

instance : IsTopologicalGroup Z := inferInstance

/-- Construction for flow used in `Flow.ker`, `Flow.preQuotient`. -/
def posHom : Z →* Multiplicative ℝ := .mk' (fun z => .ofAdd (Z.pos z)) Z.pos_mul

/-- In the treatment of flow, `realHom` denotes `.mk' (fun t => Z.real t.toAdd) fun _ _ => Z.real_add _ _`. -/
def realHom : Multiplicative ℝ →* Z := .mk' (fun t => Z.real t.toAdd) fun _ _ => Z.real_add _ _

@[simp] theorem pos_one : Z.pos 1 = 0 := map_one Z.posHom
@[simp] theorem pos_inv (z : Z) : Z.pos z⁻¹ = -Z.pos z := map_inv Z.posHom z
@[simp] theorem pos_div (z z' : Z) : Z.pos (z / z') = Z.pos z - Z.pos z' := map_div Z.posHom z z'
@[simp] theorem pos_pow (z : Z) (n : ℕ) : Z.pos (z ^ n) = n * Z.pos z := by
  rw [← nsmul_eq_mul]; exact map_pow Z.posHom z n
@[simp] theorem pos_zpow (z : Z) (n : ℤ) : Z.pos (z ^ n) = n * Z.pos z := by
  rw [← zsmul_eq_mul]; exact map_zpow Z.posHom z n

@[simp] theorem real_zero : Z.real 0 = 1 := map_one Z.realHom
theorem real_neg (t : ℝ) : Z.real (-t) = (Z.real t)⁻¹ := map_inv Z.realHom (.ofAdd t)
theorem real_sub (s t : ℝ) : Z.real (s - t) = Z.real s / Z.real t := map_div Z.realHom (.ofAdd s) (.ofAdd t)
theorem real_nat_mul (n : ℕ) (t : ℝ) : Z.real (n * t) = Z.real t ^ n := by
  rw [← nsmul_eq_mul]; exact map_pow Z.realHom (.ofAdd t) n

theorem lipschitz_pos : LipschitzWith 1 Z.pos := .mk_one Z.abs_pos_sub_le
theorem isometry_real : Isometry Z.real := .of_dist_eq Z.dist_real
@[fun_prop] theorem continuous_pos : Continuous Z.pos := Z.lipschitz_pos.continuous
@[fun_prop] theorem continuous_real : Continuous Z.real := Z.isometry_real.continuous

/-- `Real.exp (Z.pos z)`, as used in `Flow.exp_pos`, `Flow.exp_one`. -/
def exp (z : Z) : ℝ := Real.exp (Z.pos z)

theorem exp_pos (z : Z) : 0 < Z.exp z := Real.exp_pos _
@[simp] theorem exp_one : Z.exp 1 = 1 := by simp [exp]
@[simp] theorem exp_mul (z z' : Z) : Z.exp (z * z') = Z.exp z * Z.exp z' := by simp [exp, Real.exp_add]
@[simp] theorem exp_inv (z : Z) : Z.exp z⁻¹ = (Z.exp z)⁻¹ := by simp [exp, Real.exp_neg]
@[simp] theorem exp_real (t : ℝ) : Z.exp (Z.real t) = Real.exp t := by simp [exp]
@[fun_prop] theorem continuous_exp : Continuous Z.exp := Z.continuous_pos.rexp

/-- `Z.posHom.ker`, as used in `Flow.mem_ker`, `Flow.exists_lift`. -/
def ker : Subgroup Z := Z.posHom.ker

@[simp] theorem mem_ker {z : Z} : z ∈ Z.ker ↔ Z.pos z = 0 := Iff.rfl
instance : Z.ker.Normal := Z.posHom.normal_ker
instance : CompactSpace Z.ker := isCompact_iff_compactSpace.1 Z.isCompact_ker

/-- Construction for flow used in `Flow.pos_phase`, `Flow.phase_apply`. -/
def phase : Z →* Z := .mk' (fun z => Z.real (-Z.pos z) * z) fun z z' => by
  rw [pos_mul, neg_add, real_add, mul_assoc, mul_assoc, ← mul_assoc z, ← Z.real_comm _ z, mul_assoc]

theorem phase_apply (z : Z) : Z.phase z = Z.real (-Z.pos z) * z := rfl
@[simp] theorem pos_phase (z : Z) : Z.pos (Z.phase z) = 0 := by simp [phase_apply]
@[simp] theorem real_mul_phase (z : Z) : Z.real (Z.pos z) * Z.phase z = z := by simp [phase_apply, real_neg]
@[fun_prop] theorem continuous_phase : Continuous Z.phase := by
  change Continuous fun z => Z.real (-Z.pos z) * z
  fun_prop

/-- `∃ V ∈ 𝓝 (1 : Z), ∀ S : Subgroup Z, (S : Set Z) ⊆ V → S = ⊥`, as used in `Flow.lie_of_open`, `Flow.Lie.exists_finset`. -/
def Lie : Prop := ∃ V ∈ 𝓝 (1 : Z), ∀ S : Subgroup Z, (S : Set Z) ⊆ V → S = ⊥

/-- Structure for flow with fields `surjective'`, `pos_map'`, `map_real'`. See `Flow.Hom.pos_map`. -/
structure Hom (Z Z' : Flow) extends Z →ₜ* Z' where
  surjective' : Function.Surjective toFun
  pos_map' : ∀ z, Z'.pos (toFun z) = Z.pos z
  map_real' : ∀ t, toFun (Z.real t) = Z'.real t

namespace Hom
variable {Z} {Z' Z'' : Flow}

instance : FunLike (Hom Z Z') Z Z' where
  coe f := f.toFun
  coe_injective := by rintro ⟨f, _⟩ ⟨g, _⟩ h; obtain rfl : f = g := DFunLike.coe_injective h; rfl

instance : MonoidHomClass (Hom Z Z') Z Z' where
  map_one f := f.map_one'
  map_mul f := f.map_mul'

instance : ContinuousMapClass (Hom Z Z') Z Z' where
  map_continuous f := f.continuous_toFun

variable (f : Hom Z Z')

theorem surjective : Function.Surjective f := f.surjective'
@[simp] theorem pos_map (z : Z) : Z'.pos (f z) = Z.pos z := f.pos_map' z
@[simp] theorem exp_map (z : Z) : Z'.exp (f z) = Z.exp z := by simp [exp]
@[simp] theorem map_real (t : ℝ) : f (Z.real t) = Z'.real t := f.map_real' t

variable (Z) in
/-- Construction for flow used in `Flow.Hom.id_apply`. -/
def id : Hom Z Z := ⟨.id Z, Function.surjective_id, fun _ => rfl, fun _ => rfl⟩

/-- Construction for flow used in `Flow.Hom.comp_apply`, `Ideles.Onto.trans`. -/
def comp (g : Hom Z' Z'') (f : Hom Z Z') : Hom Z Z'' :=
  ⟨g.1.comp f.1, g.surjective.comp f.surjective, fun z => (g.pos_map _).trans (f.pos_map z),
    fun t => (congrArg g (f.map_real t)).trans (g.map_real t)⟩

@[simp] theorem id_apply (z : Z) : id Z z = z := rfl
@[simp] theorem comp_apply (g : Hom Z' Z'') (z : Z) : g.comp f z = g (f z) := rfl

end Hom
end Flow
end GaussianFoundations
