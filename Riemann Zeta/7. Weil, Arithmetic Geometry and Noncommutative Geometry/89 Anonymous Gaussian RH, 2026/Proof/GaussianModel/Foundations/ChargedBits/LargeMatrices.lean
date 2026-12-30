-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.Code

noncomputable section
namespace GaussianFoundations
open NumberField IsDedekindDomain Filter Nat
variable (K : Type) [Field K] [NumberField K]

/-- `Option (HeightOneSpectrum (𝓞 K))`, as used in `Spot.abs_one`, `Spot.abs_neg`. -/
abbrev Spot := Option (HeightOneSpectrum (𝓞 K))

variable {K} {ι κ μ : ℕ → Type}

/-- Construction for large matrices used in `Spot.abs_one`, `Spot.abs_neg`. -/
def Spot.abs : Spot K → K → ℝ
  | some p, x => NumberField.HeightOneSpectrum.adicAbv K p x
  | none, x => house x ^ Module.finrank ℚ K

namespace Spot
variable (v : Spot K) (x y : K)

theorem abs_nonneg : 0 ≤ v.abs x := by cases v; exacts [pow_nonneg (house_nonneg x) _, AbsoluteValue.nonneg _ _]
@[simp] theorem abs_zero : v.abs 0 = 0 := by cases v <;> simp [abs, house, Module.finrank_pos.ne']
@[simp] theorem abs_one : v.abs 1 = 1 := by cases v <;> simp [abs, house]
@[simp] theorem abs_neg : v.abs (-x) = v.abs x := by cases v <;> simp [abs, house]

theorem abs_mul_le : v.abs (x * y) ≤ v.abs x * v.abs y := by
  cases v
  · simp only [abs, ← mul_pow]; exact pow_le_pow_left₀ (house_nonneg _) (house_mul_le x y) _
  · simp [abs]

theorem abs_sum_le {α : Type} (s : Finset α) (x : α → K) {c d : ℝ} (hs : s.card ≤ Real.exp c) (h : ∀ a ∈ s, v.abs (x a) ≤ Real.exp d) :
    v.abs (∑ a ∈ s, x a) ≤ Real.exp (Finsupp.single none (Module.finrank ℚ K : ℝ) v * c + d) := by
  cases v with
  | some p =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, Finsupp.single_eq_of_ne, zero_mul, zero_add]
    exact Finset.sum_induction _ (fun x => abs (some p) x ≤ Real.exp d)
      (fun a b ha hb => (NumberField.HeightOneSpectrum.adicAbv_add_le_max K p a b).trans (max_le ha hb)) (by simp [Real.exp_nonneg]) h
  | none =>
    obtain rfl | ne := s.eq_empty_or_nonempty
    · simp [Real.exp_nonneg]
    obtain ⟨a, ha, m⟩ := s.exists_max_image (fun a => house (x a)) ne
    have : house (∑ a ∈ s, x a) ≤ Real.exp c * house (x a) :=
      (house_sum_le_sum_house ..).trans ((s.sum_le_card_nsmul _ _ m).trans (by rw [nsmul_eq_mul]; gcongr; exact house_nonneg _))
    refine (pow_le_pow_left₀ (house_nonneg _) this _).trans ?_
    rw [mul_pow, Real.exp_add, Finsupp.single_eq_same, Real.exp_nat_mul]; gcongr; exact h a ha

end Spot

/-- Predicate for large matrices used in `Admissible.neg`, `Admissible.add`. -/
def Admissible (a : ∀ n, Matrix (ι n) (κ n) K) : Prop := ∃ D : Spot K →₀ ℝ, ∀ v n i j, Spot.abs v (a n i j) ≤ Real.exp (D v * n !)

/-- Predicate for large matrices used in `Cube.small`, `Cube.sizeLe_onSite`. -/
def SizeLe (a : ∀ n, Matrix (ι n) (κ n) K) (D : Spot K →₀ ℝ) : Prop :=
  ∀ v, ∀ c > D v, ∀ᶠ n in atTop, ∀ i j, Spot.abs v (a n i j) ≤ Real.exp (c * n !)

namespace Admissible
variable {a b : ∀ n, Matrix (ι n) (κ n) K}

theorem of_zero_one (h : ∀ n i j, a n i j = 0 ∨ a n i j = 1) : Admissible a :=
  ⟨0, fun v n i j => by obtain h | h := h n i j <;> simp [h]⟩

theorem neg (h : Admissible a) : Admissible (-a) := by simpa [Admissible] using h

theorem add (ha : Admissible a) (hb : Admissible b) : Admissible (a + b) := by
  obtain ⟨⟨D, hD⟩, E, hE⟩ := And.intro ha hb
  refine ⟨.single none (Module.finrank ℚ K) + D ⊔ E, fun v n i j => ?_⟩
  have : (1 : ℝ) ≤ n ! := mod_cast n.factorial_pos
  simpa [add_mul] using v.abs_sum_le .univ ![a n i j, b n i j] (c := n !) (d := (D ⊔ E) v * n !)
    (by simp; linarith [Real.add_one_le_exp n !])
    (by simpa using ⟨(hD v n i j).trans (by gcongr; simp), (hE v n i j).trans (by gcongr; simp)⟩)

theorem mul [∀ n, Fintype (κ n)] {b : ∀ n, Matrix (κ n) (μ n) K} (ha : Admissible a) (hb : Admissible b) (c : ℝ)
    (h : ∀ n, Fintype.card (κ n) ≤ Real.exp (c * n !)) : Admissible fun n => a n * b n := by
  obtain ⟨⟨D, hD⟩, E, hE⟩ := And.intro ha hb
  refine ⟨c • .single none (Module.finrank ℚ K) + (D + E), fun v n i j => ?_⟩
  refine (v.abs_sum_le .univ _ (h n) (d := D v * n ! + E v * n !) fun k _ => (v.abs_mul_le _ _).trans ?_).trans (le_of_eq ?_)
  · rw [Real.exp_add]; exact mul_le_mul (hD ..) (hE ..) (v.abs_nonneg _) (Real.exp_nonneg _)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring_nf

end Admissible

variable (K)

/-- Construction for large matrices used in `Theta.act_mem`, `Theta.op_apply`. -/
def Large : Subring (∀ n, Matrix (Fin n !) (Fin n !) K) where
  carrier := {a | Admissible a}
  zero_mem' := .of_zero_one (by simp)
  one_mem' := .of_zero_one fun n i j => by rw [Pi.one_apply, Matrix.one_apply]; split <;> simp
  neg_mem' := .neg
  add_mem' := .add
  mul_mem' ha hb := ha.mul hb 1 fun n => by simp; linarith [Real.add_one_le_exp n !]

/-- Structure for large matrices with fields including `site`, `act`, `graph`, `mem_graph`. See `Theta.op_mul`. -/
structure LargeMatrices (L : Lin) [Sited L] [Degrees L] extends PrimeDivisors L (Spot K) where
  /-- Field of `LargeMatrices` used by `Theta.op_mem`, `Theta.act_mem`. -/
  site : Site
  /-- Field of `LargeMatrices` used by `Theta.act_mem`, `Theta.Jet.finsum_act`. -/
  act : Large K →+* AddMonoid.End L.M
  /-- Field of `LargeMatrices` used by `Theta.class_plot`, `Theta.class_image`. -/
  graph : Large K → L.Sub (Unit ⊕ Unit)
  mem_graph (a x) : x ∈ graph a ↔ act a (x (.inl ())) = x (.inr ())
  on_graph (a) : On {site} (graph a)
  bdl_graph (a) : Bdl (graph a)
  act_congr {a b : Large K} : (∀ᶠ n in atTop, a.1 n = b.1 n) → act a = act b
  deg_graph {a : Large K} {D : Spot K →₀ ℝ} : SizeLe a.1 D →
    deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ div D) (graph a) = 0

end GaussianFoundations
