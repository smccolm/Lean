-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Graded
public import OAI.Combinatorics.Langlands.Pi

/-! Elementary operations on charts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
namespace Chart

open scoped Matrix.Norms.Elementwise

variable {L : Type*} [CompleteLattice L] {ι : Type} [Fintype ι]

/-- Construction for chart ops used in `FundamentalCurve.Entangle.Chart.Closed.pi`, `FundamentalCurve.Entangle.Seal.pi`. -/
def pi {I : Type*} [Fintype I] {M : I → Type*} [∀ i, CompleteLattice (M i)]
    (c : ∀ i, Chart (M i) ι) : Chart (∀ i, M i) ι where
  reg x := ∀ i, (c i).reg (x i)
  deg x := ∑ i, (c i).deg (x i)
  reg_bot := fun i => (c i).reg_bot
  reg_top := fun i => (c i).reg_top
  reg_sup h k i := (c i).reg_sup (h i) (k i)
  reg_inf h k i := (c i).reg_inf (h i) (k i)
  deg_bot := by simp [deg_bot]
  deg_sym h X := by
    simp only [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (c i).deg_sym (h i) X
  bounded X hx := by
    choose C hC using (fun i => (c i).bounded X hx)
    refine ⟨∑ i, C i, fun x h => ?_⟩
    rw [LinearMap.sum_apply]
    exact Finset.sum_le_sum fun i _ => hC i _ (h i)
  supermod X hx x y h k := by
    simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (c i).supermod X hx (h i) (k i)

variable [Ranked L] [CutOK L] (c : Chart L ι)

/-- Construction for chart ops used in `FundamentalCurve.Entangle.Chart.Closed.slice`, `FundamentalCurve.Entangle.Seal.slice`. -/
def slice {x y : L} (h : x ≤ y) (hx : c.reg x) (hy : c.reg y) :
    Chart (RankIcc h) ι where
  reg z := c.reg z.val
  deg z := c.deg z.val - c.deg x
  reg_bot := hx
  reg_top := hy
  reg_sup h k := c.reg_sup h k
  reg_inf h k := c.reg_inf h k
  deg_bot := sub_self _
  deg_sym h X := by simp [c.deg_sym h, c.deg_sym hx]
  bounded X hX := by
    obtain ⟨C,hC⟩ := c.bounded X hX
    exact ⟨C - c.deg x X, fun _ h => sub_le_sub (hC _ h) le_rfl⟩
  supermod X hX u v hu hv := by
    simp only [LinearMap.sub_apply]
    rw [sub_add_sub_comm, sub_add_sub_comm _ (c.deg x X)]
    exact sub_le_sub (c.supermod X hX hu hv) le_rfl

/-- Add a linear multiple of rank. -/
def shift (g : Test ι →ₗ[ℝ] ℝ) (hs : ∀ X, g (sym X) = g X) :
    Chart L ι where
  reg := c.reg
  deg x := c.deg x + rk x • g
  reg_bot := c.reg_bot
  reg_top := c.reg_top
  reg_sup := c.reg_sup
  reg_inf := c.reg_inf
  deg_bot := by simp [deg_bot]
  deg_sym hx X := by simp [hs, c.deg_sym hx]
  bounded X hX := by
    obtain ⟨C,hC⟩ := c.bounded X hX
    refine ⟨C + rk (⊤:L) * |g X|, fun x hx => ?_⟩
    exact add_le_add (hC x hx)
      ((mul_le_mul_of_nonneg_left (le_abs_self _) (rk_nonneg x)).trans
        (mul_le_mul_of_nonneg_right (rk_mono le_top) (abs_nonneg _)))
  supermod X hX u v hu hv := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination c.supermod X hX hu hv - g X * rk_sup_add_rk_inf u v

/-- Construction for chart ops used in `FundamentalCurve.Entangle.Chart.Closed.center`, `FundamentalCurve.Spindle.ax_center`. -/
def center : Chart L ι :=
  c.shift (-((rk (⊤:L))⁻¹ • c.deg ⊤)) (by simp [c.deg_sym c.reg_top])

variable {n : ℕ}

/-- In chart ops, `cell` denotes `c.slice (G.le i) (h _) (h _)`. See `FundamentalCurve.Entangle.Chart.Closed.cell`, `FundamentalCurve.Entangle.Chart.centerGrade_deg`. -/
def cell (G : FlagChain L n) (h : c.IsGrade G) (i : Fin n) :
    Chart (G.Cell i) ι :=
  c.slice (G.le i) (h _) (h _)

/-- In chart ops, `grade` denotes `pi (c.cell G h)`. See `FundamentalCurve.Entangle.Chart.grade_w`, `FundamentalCurve.Entangle.Chart.Closed.grade`. -/
def grade (G : FlagChain L n) (h : c.IsGrade G) :=
  pi (c.cell G h)

/-- In chart ops, `centerGrade` denotes `pi (fun i => (c.cell G h i).center)`. See `FundamentalCurve.Entangle.Chart.centerGrade_d`, `FundamentalCurve.Entangle.Chart.Good.state_r_eq`. -/
def centerGrade (G : FlagChain L n) (h : c.IsGrade G) :=
  pi (fun i => (c.cell G h i).center)
