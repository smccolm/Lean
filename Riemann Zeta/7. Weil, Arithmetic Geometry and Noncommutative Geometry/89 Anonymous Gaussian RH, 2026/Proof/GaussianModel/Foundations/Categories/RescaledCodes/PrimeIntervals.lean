-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.Ideals
import GaussianModel.Foundations.CodesAndCurves.CodesAnyClasses

noncomputable section
namespace GaussianFoundations.Cat
open Filter Topology Function Bridge
variable {Z : Flow} (π : AnyPrimes Z) {P Q : Type}

/-- Conditions for prime intervals with fields `nonneg`, `le_one`, `once`. See `Cat.exists_scattered`. -/
structure Scattered (V : Q → ℕ → DivisorGroup P) : Prop where
  nonneg (q n) : 0 ≤ V q n
  le_one (q n) : dd (V q n) ≤ 1
  once {q n q' n' p} : 0 < (V q n).1 p → 0 < (V q' n').1 p → q = q' ∧ n = n'

theorem exists_windows (I : Type) [Countable I] : ∃ a > 0, ∃ (t : I → ℝ) (s : I → Finset π.P), Tendsto t cofinite atTop ∧ Pairwise (Disjoint on s) ∧
    ∀ i, (∀ p ∈ s i, |Z.pos (π.cls p) - t i| ≤ 1) ∧ a ≤ ∑ p ∈ s i, Z.pos (π.cls p) / Z.exp (π.cls p) := by
  obtain ⟨a, a0, h⟩ := π.mertens
  obtain ⟨f, inj⟩ := exists_injective_nat I
  choose next le s h using frequently_atTop.1 h
  let T (n : ℕ) : ℝ := n.rec 0 fun _ T => next T + 3
  have low (n : ℕ) : n ≤ T n := n.rec (by simp [T]) fun n l => show _ ≤ next (T n) + 3 by push_cast; linarith [le (T n)]
  have mono : Monotone T := monotone_nat_of_le_succ fun n => show _ ≤ next (T n) + 3 by linarith [le (T n)]
  refine ⟨a, a0, fun i => next (T (f i)), fun i => s (T (f i)), tendsto_atTop_mono (fun _ => (low _).trans (le _))
    (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite)), ?_, fun _ => h _⟩
  refine ((pairwise_disjoint_on (s ∘ T)).2 fun m n l => Finset.disjoint_left.2 fun p hm hn => ?_).comp_of_injective inj
  linarith [(abs_le.1 ((h _).1 p hm)).2, (abs_le.1 ((h _).1 p hn)).1, le (T n), show next (T m) + 3 ≤ _ from mono l]

theorem exists_scattered {r : ℕ → ℝ} (r0 : ∀ m, 0 < r m) : ∃ a > 0, ∃ (N : ℕ → Finset Z) (t : ℤ × ℕ → ℕ → ℝ) (V : (ℤ × ℕ) × Z → ℕ → DivisorGroup π.P),
    Scattered V ∧ (∀ m, ∀ σ ∈ N m, Z.pos σ ∈ Set.Icc (-1) 1) ∧ (∀ i, Tendsto (t i) (hyperfilter ℕ) atTop) ∧ (∀ i n, ∑ σ ∈ N i.2, dd (V (i, σ) n) = 1) ∧
      ∀ q n p, 0 < (V q n).1 p → a * (V q n).1 p ≤ Z.pos (π.cls p) / Z.exp (π.cls p) ∧ dist ((π.cls p)⁻¹ * Z.real (t q.1 n)) q.2 < r q.1.2 := by
  classical
  obtain ⟨a, a0, t, s, far, apart, h⟩ := exists_windows π ((ℤ × ℕ) × ℕ)
  choose near heavy using h
  choose c N cell using fun m => Probe.exists_cells (Z.isCompact_setOf_pos_mem_Icc (-1) 1) (r0 m)
  have cell k p (m : p ∈ s k) := cell k.1.2 ((π.cls p)⁻¹ * Z.real (t k)) (by simpa [Z.pos_mul, Z.pos_real, and_comm, add_comm] using abs_le.1 (near k p m))
  let w p := Z.pos (π.cls p) / Z.exp (π.cls p)
  have w0 p : 0 < w p := div_pos (π.pos_pos p) (Z.exp_pos _)
  have T0 k : 0 < ∑ p ∈ s k, w p := a0.trans_le (heavy k)
  let part (q : (ℤ × ℕ) × Z) n := {p ∈ s (q.1, n) | c q.1.2 ((π.cls p)⁻¹ * Z.real (t (q.1, n))) = q.2}
  let V q n : DivisorGroup π.P := ⟨Set.indicator (part q n) fun p => w p / ∑ p ∈ s (q.1, n), w p, (part q n).finite_toSet.subset Set.support_indicator_subset⟩
  have deg q n : dd (V q n) = ∑ p ∈ part q n, w p / ∑ p ∈ s (q.1, n), w p := (finsum_mem_def ..).symm.trans (finsum_mem_coe_finset ..)
  have total k : ∑ p ∈ s k, w p / ∑ p ∈ s k, w p = 1 := by rw [← Finset.sum_div, div_self (T0 k).ne']
  have val q n p : (V q n).1 p = Set.indicator (part q n) (fun p => w p / ∑ p ∈ s (q.1, n), w p) p := rfl
  have mem {q n} {p : π.P} (h : 0 < (V q n).1 p) := Finset.mem_filter.1 (Set.mem_of_indicator_ne_zero (val q n p ▸ h).ne')
  refine ⟨a, a0, fun m => {σ ∈ N m | Z.pos σ ∈ Set.Icc (-1) 1}, fun i n => t (i, n), V,
    ⟨fun q n => Set.indicator_nonneg fun p _ => (div_pos (w0 p) (T0 _)).le, fun q n => ?_, fun {q n q' n' p} h h' => ?_⟩, by simp +contextual,
    fun i => (far.comp (Prod.mk_right_injective i).tendsto_cofinite).mono_left hyperfilter_le_cofinite, fun i n => ?_, fun q n p h => ⟨?_, ?_⟩⟩
  · rw [deg, ← total (q.1, n)]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun p _ _ => (div_pos (w0 p) (T0 _)).le
  · obtain ⟨e, rfl⟩ := Prod.mk_inj.1 (apart.eq (Finset.not_disjoint_iff.2 ⟨p, (mem h).1, (mem h').1⟩))
    exact ⟨Prod.ext e (by rw [← (mem h).2, ← (mem h').2, e]), rfl⟩
  · simp only [deg]
    exact (Finset.sum_fiberwise_of_maps_to (fun p m => Finset.mem_filter.2 ⟨(cell _ p m).1, (cell _ p m).2.1⟩) _).trans (total (i, n))
  · rw [val, Set.indicator_of_mem (Finset.mem_filter.2 (mem h) : p ∈ part q n), mul_div, div_le_iff₀' (T0 _)]
    exact mul_le_mul_of_nonneg_right (heavy _) (w0 p).le
  · exact (mem h).2 ▸ (cell _ p (mem h).1).2.2

end GaussianFoundations.Cat
