-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cost
open Filter Matrix

/-- Structure for cost complexity measures with fields including `U`, `N`, `tendsto`, `I`. See `Cost.Coeffs.ev`. -/
structure Coeffs (K A : Type) [Field K] [Ring A] where
  /-- Field of `Coeffs` used by `Cost.Coeffs.ev`, `Cost.Coeffs.N_idx`. -/
  U : Ultrafilter ℕ
  /-- Field of `Coeffs` used by `Cost.Coeffs.N_idx`, `Cost.Sizes.same`. -/
  N : ℕ → ℕ
  tendsto : Tendsto N U atTop
  /-- Field of `Coeffs` used by `Cost.Coeffs.val_zero`, `Cost.Coeffs.exists_idx`. -/
  I : ℕ → Type
  [fin : ∀ n, Fintype (I n)]
  [dec : ∀ n, DecidableEq (I n)]
  card : ∃ L : ℕ, ∀ᶠ n in U, 1 ≤ Fintype.card (I n) ∧ Fintype.card (I n) ≤ N n ^ L
  /-- Field of `Coeffs` used by `Cost.Coeffs.val_zero`, `Cost.Coeffs.rep_eq`. -/
  val : A → ∀ n, Matrix (I n) (I n) K
  val_one : ∀ᶠ n in U, val 1 n = 1
  val_add : ∀ a b, ∀ᶠ n in U, val (a + b) n = val a n + val b n
  val_mul : ∀ a b, ∀ᶠ n in U, val (a * b) n = val a n * val b n

attribute [instance] Coeffs.fin Coeffs.dec

variable {K A : Type} [Field K] [Ring A]

/-- Predicate for cost complexity measures used in `Cost.Coeffs.Small.tiny`, `Cube.small`. -/
def Coeffs.Small (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) (a : A) (b : ℝ) : Prop :=
  ∀ b' > b, ∀ᶠ n in Φ.U, ∀ i j, v (Φ.val a n i j) ≤ Real.exp (b' * Φ.N n)

/-- `∀ a, ∃ b, Φ.Small v a b`, as used in `Cost.Coeffs.bounded_zero`, `Cube.CubeVolumes.orders`. -/
def Coeffs.Bounded (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) : Prop := ∀ a, ∃ b, Φ.Small v a b

/-- Conditions for cost complexity measures with fields `nonempty`, `bounded`, `integral`. See `Cube.covers`. -/
structure Coeffs.Covers (Φ : Coeffs K A) {P : Type} [Fintype P] (v : P → AbsoluteValue K ℝ) :
    Prop where
  nonempty : Nonempty P
  bounded : ∀ p, Φ.Bounded (v p)
  integral : ∃ O : Subring K, (∀ x ∈ O, x ≠ 0 → 1 ≤ ∏ p, v p x) ∧
    ∀ a, ∀ᶠ n in Φ.U, ∀ i j, Φ.val a n i j ∈ O

variable (K) in
open Classical in
/-- `AbsoluteValue.trivial`, as used in `Cost.sz_zero`, `Cost.zero_apply`. -/
def zero : AbsoluteValue K ℝ := AbsoluteValue.trivial

section Gates
variable {s : Type} [DecidableEq s]

/-- `(s → Bool) × (s → Bool)`, as used in `Cost.Sizes.same`, `Cost.Coeffs.le_any`. -/
abbrev State (s : Type) := (s → Bool) × (s → Bool)

/-- Construction for cost complexity measures used in `Cost.Gam`, `Cost.swap`. -/
def swapPerm (Z : Finset s) : Equiv.Perm (State s) :=
  Function.Involutive.toPerm
    (fun x => (fun i => if i ∈ Z then x.2 i else x.1 i, fun i => if i ∈ Z then x.1 i else x.2 i))
    (fun x => by ext i <;> by_cases h : i ∈ Z <;> simp [h])

variable (s) in
/-- Construction for cost complexity measures used in `Cost.Sizes.same`, `Cost.Coeffs.le_any`. -/
def Gam : Subgroup (Equiv.Perm (State s)) :=
  Subgroup.closure ({γ | ∃ g h : Equiv.Perm (s → Bool), γ = g.prodCongr h} ∪ Set.range swapPerm)

/-- `⟨g.prodCongr h, Subgroup.subset_closure (.inl ⟨g, h, rfl⟩)⟩`, as used in `Cost.Coeffs.local_of_intLoc`, `Cube.CubeVolumes.loc_one`. -/
def loc (g h : Equiv.Perm (s → Bool)) : Gam s :=
  ⟨g.prodCongr h, Subgroup.subset_closure (.inl ⟨g, h, rfl⟩)⟩

/-- `⟨swapPerm Z, Subgroup.subset_closure (.inr ⟨Z, rfl⟩)⟩`, as used in `Cube.CubeVolumes.swap_mul`, `Cube.CubeVolumes.swap_empty`. -/
def swap (Z : Finset s) : Gam s := ⟨swapPerm Z, Subgroup.subset_closure (.inr ⟨Z, rfl⟩)⟩

variable (A s) in
/-- `MonoidAlgebra A (Gam s × Multiplicative ℝ)`, as used in `Cost.Sizes.same`, `Cost.Coeffs.le_any`. -/
abbrev Lam := MonoidAlgebra A (Gam s × Multiplicative ℝ)

/-- `MonoidAlgebra.single (γ, .ofAdd e) a`, as used in `Cost.Coeffs.rep_term`, `Cost.Sizes.compare`. -/
def term (a : A) (γ : Gam s) (e : ℝ) : Lam A s := MonoidAlgebra.single (γ, .ofAdd e) a

variable (A s) in
/-- `term 1 1 e`, as used in `Cost.Coeffs.rep_shift`, `Cost.Sizes.within_shift`. -/
def shift (e : ℝ) : Lam A s := term 1 1 e

variable (s) in
/-- Construction for cost complexity measures used in `Cost.Coeffs.intLoc_le`, `Cost.Coeffs.tiny_of_int`. -/
def Coeffs.int (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) (ε : ℝ) : Subring (Lam A s) :=
  Subring.closure {x | ∃ a γ e, Φ.Small v a (e / ε) ∧ x = term a γ e}

variable (s) in
/-- Construction for cost complexity measures used in `Cost.Coeffs.intLoc_le`, `Cost.Coeffs.local_of_intLoc`. -/
def Coeffs.intLoc (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) (ε : ℝ) : Subring (Lam A s) :=
  Subring.closure {x | ∃ a g h e, Φ.Small v a (e / ε) ∧ x = term a (loc g h) e}

variable (A) in
/-- Construction for cost complexity measures used in `Cost.Sizes.complexity_mergeRow_le`, `Cost.Sizes.same`. -/
def mergeRow (Z : Finset s) (a : ℝ) : Matrix Unit Bool (Lam A s) :=
  .of fun _ b => if b then term 1 (swap Z) a else 1

end Gates

/-- `∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι κ Λ → ℝ`, as used in `Cost.IsComplexityMeasure.mono'`, `Cube.CubeVolumes.Δ_le`. -/
abbrev MatFun (Λ : Type) := ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι κ Λ → ℝ

/-- Conditions for cost complexity measures with fields including `nonneg`, `one`, `left`, `right`. See `Cost.IsComplexityMeasure.mono'`. -/
structure IsComplexityMeasure {s : Type} [DecidableEq s] (O O' : Subring (Lam A s)) (c : MatFun (Lam A s)) :
    Prop where
  nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) : 0 ≤ c m
  one : c (1 : Matrix Unit Unit (Lam A s)) ≤ 1
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (f : Matrix ι' ι (Lam A s))
    (m : Matrix ι κ (Lam A s)) : (∀ i j, f i j ∈ O) → c (f * m) ≤ c m
  right {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ (Lam A s))
    (a : Matrix κ κ' (Lam A s)) : (∀ i j, a i j ∈ O') → c (m * a) ≤ c m
  tri {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (x : Matrix ι κ' (Lam A s)) (b : Matrix ι' κ' (Lam A s)) :
    c (fromBlocks a 0 0 b) ≤ c (fromBlocks a x 0 b)
  add {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (b : Matrix ι' κ' (Lam A s)) : c (fromBlocks a 0 0 b) ≤ c a + c b
  unit {ι κ : Type} [Fintype ι] [Fintype κ] (z : Matrix ι κ (Lam A s)) : 0 < c z →
    1 + c z ≤ c (fromBlocks (1 : Matrix Unit Unit (Lam A s)) 0 0 z)
  smul {ι κ : Type} [Fintype ι] [Fintype κ] (e : ℝ) (m : Matrix ι κ (Lam A s)) :
    c (shift A s e • m) = Real.exp (-e) * c m
  copies {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (r : ℕ) (hr : 0 < r)
    (a : Matrix ι κ (Lam A s)) (z : Matrix ι' κ' (Lam A s)) :
    c (fromBlocks (blockDiagonal fun _ : Fin r => shift A s (Real.log r) • a) 0 0 z) =
      c (fromBlocks a 0 0 z)

variable (K) in
/-- Structure for cost complexity measures with fields including `cost`, `isComplexityMeasure₂Cost`, `product`, `compare`. See `Cost.nonempty_complexityMeasureFamily`. -/
structure ComplexityMeasureFamily where
  /-- Field of `ComplexityMeasureFamily` used by `Cube.CubeVolumes.cost_one_le_constant`, `Cube.CubeVolumes.cost_one_le_maxRank_one`. -/
  cost {A : Type} [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s] (j : ℕ)
    (v : AbsoluteValue K ℝ) (ε : ℝ) : MatFun (Lam A s)
  isComplexityMeasure₂Cost {A : Type} [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s] (j : ℕ)
    (v : AbsoluteValue K ℝ) (ε : ℝ) : Φ.Bounded v → 0 < ε →
    IsComplexityMeasure (Φ.int s v ε) (Φ.intLoc s v ε) (cost Φ s j v ε)
  product {A : Type} [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s] (j : ℕ)
    {P : Type} [Fintype P] (v : P → AbsoluteValue K ℝ) (ε : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (m : Matrix ι κ (Lam A s)) : Φ.Covers v → 0 < ε →
    Fintype.card P * cost Φ s j (zero K) 1 m ≤ ∑ p, cost Φ s j (v p) ε m
  compare {A : Type} [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s] (j : ℕ)
    (v : AbsoluteValue K ℝ) (ε : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (m : Matrix ι κ (Lam A s)) (b : ι → ℝ) : Φ.Bounded v → 0 < ε → (∀ i, 0 ≤ b i) →
    (∀ i k, m i k ∈ AddSubgroup.closure {x | ∃ a γ e, Φ.Small v a (b i) ∧ x = term a γ e}) →
    cost Φ s j v ε m ≤ cost Φ s j (zero K) 1 (.of fun i k => shift A s (-(ε * b i)) * m i k)
  same {A A' : Type} [Ring A] [Ring A'] (Φ : Coeffs K A) (Φ' : Coeffs K A') {s s' : Type}
    [Fintype s] [DecidableEq s] [Fintype s'] [DecidableEq s'] (j j' : ℕ) (Z : Finset s)
    (Z' : Finset s') {n : Type} [Fintype n] [DecidableEq n] (a : n → ℝ) :
    Φ.U = Φ'.U → Φ.N = Φ'.N → Z.card * 4 ^ j' = Z'.card * 4 ^ j →
    cost Φ s j (zero K) 1 (blockDiagonal fun i => mergeRow A Z (a i)) ≤
      cost Φ' s' j' (zero K) 1 (blockDiagonal fun i => mergeRow A' Z' (a i))
  upper : ∃ C : ℝ, ∀ {A : Type} [Ring A] (Φ : Coeffs K A) (j : ℕ) (a : ℝ), 0 ≤ a →
    cost Φ Unit j (zero K) 1 (mergeRow A {()} a) ≤ 1 + C / 2 ^ j * Real.exp (-(2 ^ j * a))
  lower : ∀ {A : Type} [Ring A] (Φ : Coeffs K A), ∃ (L n : ℕ) (γ : Fin n → Gam (Fin L)),
    1 < cost Φ (Fin L) 0 (zero K) 1 (.of fun (_ : Unit) i => term 1 (γ i) 0)

end GaussianFoundations.Cost
