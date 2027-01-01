-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Alg

/-!
# Operations over a mode algebra

Use `OAI.Analysis.Langlands.Frobenius` and `BlockNorm` for norm instances.
Mat: usual Frobenius norm of ambient complex matrix. Rect/Sq: entries sup.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius

variable (M : ModeAlg) {ι κ τ : Type}


namespace BlockNorm

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Construction for matrix defs used in `FundamentalCurve.Var.Arc.lip`, `FundamentalCurve.Var.Arc.fare_lip`. -/
scoped instance normedAddCommGroup : NormedAddCommGroup (M.Rect ι κ) where
  __ := Matrix.normedAddCommGroup
  toUniformSpace :=
    { (Matrix.normedAddCommGroup :
          NormedAddCommGroup (M.Rect ι κ)).toMetricSpace.toUniformSpace with
      toTopologicalSpace := inferInstance }

/-- In matrix defs, `normedSpace` denotes `Matrix.normedSpace`. See `FundamentalCurve.Var.Arc.smooth_sheet`, `FundamentalCurve.Var.ModeAlg.smooth_tr`. -/
scoped instance normedSpace : NormedSpace ℝ (M.Rect ι κ) :=
  Matrix.normedSpace

end BlockNorm

/-- Unbundle block entries. `M.flat X` is `MatrixVolume.flat (M.strip X)`. -/
def strip (X : M.Rect ι κ) : MatrixVolume.Rect M.n ι κ := X.map (·.val)

/-- Hermitian subspace. Mostly use unbundled `X.IsHermitian`. -/
def herm (ι : Type) : Submodule ℝ (M.Sq ι) where
  carrier := {X | X.IsHermitian}
  zero_mem' := isHermitian_zero
  add_mem' := IsHermitian.add
  smul_mem' _ _ h := IsHermitian.smul h (by rfl)

/-- Single basis probe. -/
def basis (i : ι) : M.Probe ι :=
  open Classical in fun j => if j = i then 1 else 0

/-- In matrix defs, `ofCols` denotes `of fun i j => x j i`. See `FundamentalCurve.Var.ModeAlg.mul_ofCols`, `FundamentalCurve.Var.ModeAlg.sum_square`. -/
def ofCols (x : κ → M.Probe ι) : M.Rect ι κ := of fun i j => x j i

/-- In matrix defs, `col` denotes `M.ofCols (fun _ => x)`. See `FundamentalCurve.Var.ModeAlg.rod_of`, `FundamentalCurve.Var.ModeAlg.dyad_col`. -/
def col (x : M.Probe ι) : M.Rect ι Unit := M.ofCols (fun _ => x)

/-- Coordinate map. `X * M.entry f` restricts columns along `f`. -/
def entry (f : ι → κ) : M.Rect κ ι := M.ofCols (fun i => M.basis (f i))

/-- In matrix defs, `twin` denotes `of fun _ _ => x`. See `FundamentalCurve.Var.ModeAlg.pd_twin`, `FundamentalCurve.Var.ModeAlg.tr_twin`. -/
def twin (x : M.Mat) : M.Sq Unit := of fun _ _ => x

/-- Construction for matrix defs used in `FundamentalCurve.Var.ModeAlg.east`, `FundamentalCurve.Var.ModeAlg.west`. -/
def sandwich [Fintype κ] (F : M.Rect ι κ) : M.Sq κ →ₗ[ℝ] M.Sq ι where
  toFun X := F * X * Fᴴ
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- Inverse (zero if singular). -/
def inv [Fintype ι] (X : M.Sq ι) : M.Sq ι :=
  open Classical in Ring.inverse X

/-- Volume spread factor on positive definite argument. Elsewhere uses real part
of determinant and real power convention. -/
def det [Fintype ι] (X : M.Sq ι) : ℝ :=
  open Classical in (M.flat X).det.re ^ (M.a / M.n)

/-- In matrix defs, `attach` denotes `fromBlocks D B Bᴴ C`. See `FundamentalCurve.Var.ModeAlg.slope`, `FundamentalCurve.Var.ModeAlg.PD.left`. -/
def attach (D : M.Sq ι) (B : M.Rect ι κ) (C : M.Sq κ) : M.Sq (ι ⊕ κ) :=
  fromBlocks D B Bᴴ C

/-- In matrix defs, `schur` denotes `D - B * M.inv C * Bᴴ`. See `FundamentalCurve.Var.ModeAlg.PD.schur`, `FundamentalCurve.Var.ModeAlg.schur_eq`. -/
def schur [Fintype κ] (D : M.Sq ι) (B : M.Rect ι κ) (C : M.Sq κ) : M.Sq ι :=
  D - B * M.inv C * Bᴴ

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
