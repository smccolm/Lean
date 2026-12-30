-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.Defs

noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology GaussianFoundations.Cost

variable {K A s : Type} [Field K] [Ring A] [DecidableEq s]

variable (A s) in
/-- `Subring.closure {x | ∃ a g h e, x = term a (loc g h) e}`, as used in `Cube.Space.Spot.clear`, `Cube.Space.shift_local`. -/
def locals : Subring (Lam A s) := Subring.closure {x | ∃ a g h e, x = term a (loc g h) e}

variable (A s) in
/-- `Subring.closure {x | ∃ γ e, x = term 1 γ e}`, as used in `Cube.Space.term_short`, `Cube.Space.Lat.def_sum`. -/
def shorts : Subring (Lam A s) := Subring.closure {x | ∃ γ e, x = term 1 γ e}

/-- Predicate for volumes used in `Cube.Space.full_rows`, `Cube.CubeVolumes.zoom_eq`. -/
def Full {ι κ : Type} [Fintype κ] (m : Matrix ι κ (Lam A s)) : Prop :=
  ∃ a : Matrix κ ι (Lam A s), (∀ k i, a k i ∈ locals A s) ∧ (∀ i, (m * a) i i = 1) ∧
    ∀ i j, i ≠ j → (m * a) i j = 0

/-- Conditions for volumes with fields including `one`, `left`, `right`, `tri`. See `Cube.CubeVolumes.Scales.isVolume`. -/
structure IsVolume (O O' : Subring (Lam A s)) (vol : MatFun (Lam A s)) : Prop where
  one : vol (1 : Matrix Unit Unit (Lam A s)) = 0
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (f : Matrix ι' ι (Lam A s))
    (m : Matrix ι κ (Lam A s)) : Fintype.card ι' = Fintype.card ι → (∀ i j, f i j ∈ O) → Full m →
    Full (f * m) → vol (f * m) ≤ vol m
  right {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ (Lam A s))
    (a : Matrix κ κ' (Lam A s)) : (∀ i j, a i j ∈ O') → Full m → Full (m * a) → vol (m * a) ≤ vol m
  tri {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (x : Matrix ι κ' (Lam A s)) (b : Matrix ι' κ' (Lam A s)) :
    Full a → Full b → Full (fromBlocks a x 0 b) → vol a + vol b ≤ vol (fromBlocks a x 0 b)
  add {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (b : Matrix ι' κ' (Lam A s)) : Full a → Full b →
    vol (fromBlocks a 0 0 b) = vol a + vol b
  rows {ι κ : Type} [Fintype ι] [Fintype κ] (d : ι → ℝ) (m : Matrix ι κ (Lam A s)) : Full m →
    vol (.of fun i k => shift A s (d i) * m i k) = vol m - ∑ i, d i

variable (s) in
/-- Structure for volumes with fields including `vol`, `volAt`, `isVolume`, `isVolumeAt`. See `Cube.Space.Lat.is`. -/
structure Volumes (Φ : Coeffs K A) {P : Type} [Fintype P] (v : P → AbsoluteValue K ℝ)
    (C D : ℝ) where
  /-- Field of `Volumes` used by `Cube.Space.Lat.exists_cube`, `Cube.Space.Lat.latticeVolume_merge`. -/
  vol : MatFun (Lam A s)
  /-- Field of `Volumes` used by `Cube.Space.Model.place`. -/
  volAt : P → ℝ → MatFun (Lam A s)
  isVolume : IsVolume (Φ.int s (zero K) 1) (Φ.intLoc s (zero K) 1) vol
  isVolumeAt (p : P) (ε : ℝ) : 0 < ε → IsVolume (Φ.int s (v p) ε) (Φ.intLoc s (v p) ε) (volAt p ε)
  tail (x : s) (a : ℝ) : 0 ≤ a → vol (mergeRow A {x} a) ≤ C * Real.exp (-a)
  euclid (Z : Finset s) : ∫ a in Set.Ioi 0, vol (mergeRow A Z a) = D * Z.card
  le_mean {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) (ε : ℝ) : 0 < ε →
    Full m → Fintype.card P * vol m ≤ ∑ p, volAt p ε m
  short {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) (p : P) (ε : ℝ) : 0 < ε →
    Full m → (∀ i k, m i k ∈ shorts A s) → volAt p ε m = vol m
  tendsto {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) (p : P) : Full m →
    Tendsto (fun ε => volAt p ε m) (𝓝[>] 0) (𝓝 (vol m))

variable (K) in
/-- Predicate for volumes used in `Cube.hasVolumes`. -/
def HasVolumes : Prop :=
  ∀ (U : Ultrafilter ℕ) (N : ℕ → ℕ), ∃ C D : ℝ, 0 < D ∧
    ∀ (A : Type) [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s]
      (P : Type) [Fintype P] (v : P → AbsoluteValue K ℝ), Φ.U = U → Φ.N = N → Φ.Covers v →
      (∃ l : ℕ, Fintype.card s = 4 ^ l) → Nonempty (Volumes s Φ v C D)

end GaussianFoundations.Cube
