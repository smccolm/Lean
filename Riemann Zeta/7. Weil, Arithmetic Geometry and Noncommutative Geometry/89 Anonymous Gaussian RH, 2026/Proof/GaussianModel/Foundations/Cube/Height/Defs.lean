-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology

/-- `AddMonoidAlgebra R ℝ`, as used in `Cube.le_up`, `Cube.sh_add`. -/
abbrev RealShiftAlgebra (R : Type) [Ring R] := AddMonoidAlgebra R ℝ

/-- `AddMonoidAlgebra.single e 1`, as used in `Cube.sh_add`, `Cube.sh_zero`. -/
def sh (R : Type) [Ring R] (e : ℝ) : RealShiftAlgebra R := AddMonoidAlgebra.single e 1

/-- Construction for height used in `Cube.gauge_map`, `Cube.gauge_mono`. -/
abbrev ConstFun (J Λ : Type) := ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι κ Λ → (κ → J) → ℝ

variable {R J : Type} [Ring R]

/-- Conditions for height with fields including `sh_mem`, `bounded`, `nonneg`, `left`. See `Cube.IsLength.le`. -/
structure IsLength (O : Subring (RealShiftAlgebra R)) (ρ : ConstFun J R) (ℓ : ConstFun J (RealShiftAlgebra R)) : Prop where
  sh_mem (e : ℝ) : 0 ≤ e → sh R e ∈ O
  bounded (x : RealShiftAlgebra R) : ∃ e, sh R e * x ∈ O
  nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (RealShiftAlgebra R)) (C : κ → J) : 0 ≤ ℓ m C
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (a : Matrix ι' ι (RealShiftAlgebra R))
    (m : Matrix ι κ (RealShiftAlgebra R)) (C : κ → J) : (∀ i j, a i j ∈ O) → ℓ (a * m) C ≤ ℓ m C
  submod {ι ι' ι'' κ : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype κ]
    (m : Matrix ι κ (RealShiftAlgebra R)) (m' : Matrix ι' κ (RealShiftAlgebra R)) (n : Matrix ι'' κ (RealShiftAlgebra R)) (C : κ → J) :
    ℓ (fromRows m (fromRows m' n)) C + ℓ n C ≤ ℓ (fromRows m n) C + ℓ (fromRows m' n) C
  right {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (m : Matrix ι κ (RealShiftAlgebra R)) (n : Matrix ι' κ (RealShiftAlgebra R)) (a : Matrix κ κ' (RealShiftAlgebra R)) (C : κ → J)
    (C' : κ' → J) : (∀ k k', a k k' = 0 ∨ C k = C' k' ∧ ∃ e, 0 ≤ e ∧ a k k' = sh R e) →
    ℓ (fromRows (m * a) (n * a)) C' - ℓ (n * a) C' ≤ ℓ (fromRows m n) C - ℓ n C
  steep {κ : Type} [Fintype κ] [DecidableEq κ] (C : κ → J) (b : ℝ) : 0 ≤ b →
    ℓ (sh R (-b) • (1 : Matrix κ κ (RealShiftAlgebra R))) C = b * ρ (1 : Matrix κ κ R) C
  slope {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (C : κ → J) :
    Tendsto (fun b : ℝ => ℓ (f.map (AddMonoidAlgebra.single (-b))) C / b) atTop (𝓝 (ρ f C))

/-- Structure for height with fields `ℓ`, `isLength`, `linear`, `defect`. See `Cube.Lengths.Bd.exact`. -/
structure Lengths {P : Type} [Fintype P] (O : Option P → Subring (RealShiftAlgebra R)) (ρ : ConstFun J R) where
  /-- Field of `Lengths` used by `Cube.Lengths.Bd`, `Cube.Lengths.vol`. -/
  ℓ : Option P → ConstFun J (RealShiftAlgebra R)
  isLength (p : Option P) : IsLength (O p) ρ (ℓ p)
  linear {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (C : κ → J) (b : ℝ) : 0 ≤ b →
    ℓ none (f.map (AddMonoidAlgebra.single (-b))) C = b * ρ f C
  defect {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (RealShiftAlgebra R)) (C : κ → J) :
    ∑ p, (ℓ none m C - ℓ (some p) m C) ≤ 0

end GaussianFoundations.Cube
