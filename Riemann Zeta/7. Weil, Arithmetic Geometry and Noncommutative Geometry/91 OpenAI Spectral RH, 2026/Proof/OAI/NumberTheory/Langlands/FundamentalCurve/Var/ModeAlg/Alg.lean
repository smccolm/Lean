-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.VolumeDefs

/-!
# A test algebra

The probes at one position run through the whole real mode algebra, not
only the scalar blocks. Matrices on probe coordinates below are *blocks*
(over this algebra), not real-coordinate matrices. A real probe list has
its ordinary second moment and a smaller moment obtained by taking
`M.square`s.

The norm on entries is the Frobenius norm. On block matrices see
`MatrixDefs`. `M.Mat` is an alias of `↥M.A` with its own instances
for performance; use `x.val` to unbundle.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Matrix

/-- Concrete real mode algebra and the volume coefficient `a`. -/
structure ModeAlg where
  /-- Field of `ModeAlg` with type `ℕ`. See `FundamentalCurve.Var.ModeAlg.det_eq`, `FundamentalCurve.Var.ModeAlg.PD.diag`. -/
  n : ℕ
  n_pos : 0 < n
  /-- Field of `ModeAlg` with type `StarSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)`. See `FundamentalCurve.Var.ModeAlg.Mat.val_mk`, `FundamentalCurve.Var.ModeAlg.herm_strip`. -/
  A : StarSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)
  /-- Field of `ModeAlg` with type `ℝ`. See `FundamentalCurve.Var.ModeAlg.a_pos`, `FundamentalCurve.Var.ModeAlg.slope`. -/
  a : ℝ
  one_le : 1 ≤ a

namespace ModeAlg

variable (M : ModeAlg)

/-- Opaque at instance transparency. -/
def Mat := ↥M.A

namespace Mat

open scoped Analysis.Langlands.Frobenius

instance : NormedRing M.Mat := inferInstanceAs (NormedRing M.A)
instance : NormedAlgebra ℝ M.Mat := inferInstanceAs (NormedAlgebra ℝ M.A)
instance : StarRing M.Mat := inferInstanceAs (StarRing M.A)
instance : NormedStarGroup M.Mat := ⟨fun x =>
  (norm_star (show M.A from x).val).le⟩
instance : StarModule ℝ M.Mat := inferInstanceAs (StarModule ℝ M.A)
instance : FiniteDimensional ℝ M.Mat :=
  inferInstanceAs (FiniteDimensional ℝ M.A.toSubmodule)

variable {M}

/-- In alg, `val` denotes `(show M.A from x).val`. See `FundamentalCurve.Var.ModeAlg.Mat.val_add`, `FundamentalCurve.Var.ModeAlg.Mat.val_mul`. -/
def val (x : M.Mat) := (show M.A from x).val

lemma property (x : M.Mat) : x.val ∈ M.A := (show M.A from x).property

lemma val_injective : Function.Injective (@val M) := Subtype.val_injective

@[ext] lemma ext {x y : M.Mat} (h : x.val = y.val) : x = y := val_injective h

variable (x y : M.Mat)

@[simp] lemma val_zero : (0 : M.Mat).val = 0 := rfl
@[simp] lemma val_one : (1 : M.Mat).val = 1 := rfl
@[simp] lemma val_add : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_neg : (-x).val = -x.val := rfl
@[simp] lemma val_sub : (x - y).val = x.val - y.val := rfl
@[simp] lemma val_mul : (x * y).val = x.val * y.val := rfl
@[simp] lemma val_smul (r : ℝ) : (r • x).val = r • x.val := rfl
@[simp] lemma val_star : (star x).val = star x.val := rfl

@[simp] lemma val_mk (a) (h : a ∈ M.A) : (⟨a,h⟩ : M.Mat).val = a := rfl

@[simp] lemma norm_val : ‖x.val‖ = ‖x‖ := rfl

variable (M) in
/-- Construction for alg used in `FundamentalCurve.Var.ModeAlg.Mat.valHom_apply`. -/
def valHom : M.Mat →⋆ₐ[ℝ] Matrix (Fin M.n) (Fin M.n) ℂ where
  toFun := val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp] lemma valHom_apply : valHom M x = x.val := rfl

@[simp] lemma val_sum {ι : Type*} (s : Finset ι) (f : ι → M.Mat) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (valHom M) _ _

@[fun_prop] lemma continuous_val : Continuous (@val M) :=
  continuous_subtype_val (p := fun x => x ∈ M.A)

instance : CoeOut M.Mat (Matrix (Fin M.n) (Fin M.n) ℂ) := ⟨val⟩

end Mat

/-- In alg, `Probe` denotes `ι → M.Mat`. See `FundamentalCurve.Var.ModeAlg.rod_of`, `FundamentalCurve.Var.ModeAlg.psd_iff`. -/
abbrev Probe (ι : Type) := ι → M.Mat
/-- In alg, `Rect` denotes `Matrix ι κ M.Mat`. See `FundamentalCurve.Var.ModeAlg.grow`, `FundamentalCurve.Var.ModeAlg.slope`. -/
abbrev Rect (ι κ : Type) := Matrix ι κ M.Mat
/-- In alg, `Sq` denotes `Matrix ι ι M.Mat`. See `FundamentalCurve.Var.ModeAlg.east`, `FundamentalCurve.Var.ModeAlg.grow`. -/
abbrev Sq (ι : Type) := Matrix ι ι M.Mat

lemma a_pos : 0 < M.a := lt_of_lt_of_le zero_lt_one M.one_le

variable {ι κ : Type}

/-- Oblivious to block structure: ordinary complex matrix. -/
def flat (X : M.Rect ι κ) :
    Matrix (ι × Fin M.n) (κ × Fin M.n) ℂ :=
  MatrixVolume.flat (X.map fun q => q.val)

open scoped ComplexOrder

/-- In alg, `PSD` denotes `(M.flat X).PosSemidef`. See `FundamentalCurve.Var.ModeAlg.slope`, `FundamentalCurve.Var.ModeAlg.PD.add`. -/
def PSD (X : M.Sq ι) : Prop :=
  (M.flat X).PosSemidef
/-- In alg, `PD` denotes `(M.flat X).PosDef`. See `FundamentalCurve.Var.ModeAlg.grow`, `FundamentalCurve.Var.ModeAlg.PD.add`. -/
def PD (X : M.Sq ι) : Prop :=
  (M.flat X).PosDef

/-- In alg, `dyad` denotes `of fun i j => x i * star (y j)`. See `FundamentalCurve.Var.ModeAlg.dyad_col`, `FundamentalCurve.Var.ModeAlg.dyad_self`. -/
def dyad (x y : M.Probe ι) : M.Sq ι :=
  of fun i j => x i * star (y j)

/-- Elementary Hermitian test (`[x]` in manuscript). -/
def square (x : M.Probe ι) := M.dyad x x

/-- Normalized real trace. -/
def theta : M.Mat →ₗ[ℝ] ℝ where
  toFun x := MatrixVolume.theta x.val
  map_add' := by simp [MatrixVolume.theta, add_div]
  map_smul' t x := by simp [MatrixVolume.theta, mul_div_assoc]

/-- Square of normalized Frobenius norm. -/
def normSq (x : M.Mat) := M.theta (star x * x)

variable [Fintype ι]

/-- Construction for alg used in `FundamentalCurve.Var.ModeAlg.tr_one`, `FundamentalCurve.Var.ModeAlg.tr_star`. -/
def tr : M.Sq ι →ₗ[ℝ] ℝ where
  toFun X := M.theta X.trace
  map_add' := by simp
  map_smul' := by simp

/-- Pairing of chart matrix `g` with test. -/
def eval (g : M.Sq ι) : M.Sq ι →ₗ[ℝ] ℝ where
  toFun X := M.tr (g * X)
  map_add' := by simp [mul_add]
  map_smul' := by simp [mul_smul_comm]

/-- Matrix-valued polarization. -/
def mix (g : M.Sq ι) (x y : M.Probe ι) : M.Mat :=
  ∑ i, ∑ j, star (x i) * g i j * y j

/-- Interference correction. The second term uses the *square norm*,
not just the square of the real trace. On squares it is
`M.a⁻¹ * M.normSq (M.mix g x y)` if g is Hermitian. -/
def cost (g X Y : M.Sq ι) :=
  M.eval g X * M.eval g Y - M.a⁻¹ * M.tr (g * X * g * Y)

end ModeAlg
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
