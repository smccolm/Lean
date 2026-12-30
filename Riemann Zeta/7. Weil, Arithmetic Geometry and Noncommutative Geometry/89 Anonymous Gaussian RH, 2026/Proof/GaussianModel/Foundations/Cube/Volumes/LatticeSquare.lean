-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Volumes.Rank
import GaussianModel.Foundations.Cube.RankSpaces.RankLattices
import GaussianModel.Foundations.Flag.TriangleInequality

noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix Topology MeasureTheory Set GaussianFoundations.Cost

variable {A s : Type} [Ring A] [DecidableEq s] {O O' : Subring (Lam A s)} {r : MatFun (Lam A s)}

/-- `r (mergeRow A Z a) - 1`, as used in `Cube.CubeVolumes.IsRank.gap_empty`, `Cube.CubeVolumes.IsRank.gap_nonneg`. -/
def gap (r : MatFun (Lam A s)) (Z : Finset s) (a : ℝ) : ℝ := r (mergeRow A Z a) - 1

/-- `∫ a in Ioi 0, gap r Z a`, as used in `Cube.CubeVolumes.IsRank.Δ_symmDiff`, `Cube.CubeVolumes.Δ_le`. -/
def Δ (r : MatFun (Lam A s)) (Z : Finset s) : ℝ := ∫ a in Ioi 0, gap r Z a

theorem IsRank.gap_nonneg (h : IsRank O O' r) (Z a) : 0 ≤ gap r Z a := sub_nonneg.2 (h.one_le_mergeRow Z a)

theorem IsRank.antitone_gap (h : IsRank O O' r) (Z) : Antitone (gap r Z) :=
  fun _ _ l => sub_le_sub_right (h.antitone_mergeRow Z l) 1

theorem IsRank.gap_empty (h : IsRank O O' r) {a : ℝ} (ha : 0 ≤ a) : gap r ∅ a = 0 :=
  le_antisymm ((h.antitone_gap ∅ ha).trans <| sub_nonpos.2 <| h.one ▸ h.le id (fun _ => ()) (by simp [mergeRow]))
    (h.gap_nonneg ..)

theorem IsRank.exists_lattices [Fintype s] (h : IsRank O O' r) :
    ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : RankLattice α) (X : Finset s → ℝ → α),
      ∀ Z Z' a b, 0 ≤ a → 0 ≤ b → rk (X Z a ⊔ X Z' b) = Real.exp (-b) * (gap r (symmDiff Z' Z) (a - b) + 1) := by
  have mem (γ) {a : ℝ} (ha : 0 ≤ a) : term 1 γ a ∈ O := by
    simpa using mul_mem (h.orders.le (h.orders.shift ha)) (h.orders.gate γ)
  obtain ⟨α, _, _, _, φ, H⟩ := Space.exists_rankLattice (O'.comap O.subtype) (fun _ _ _ _ m => r (m.map O.subtype))
    (fun f m => by rw [Matrix.map_mul]; exact h.left _ _ fun i j => (f i j).2)
    (fun m a ha => by rw [Matrix.map_mul]; exact h.right _ _ ha)
    (fun a x b => by rw [fromBlocks_map, Matrix.map_zero _ (map_zero _)]; exact h.tri ..)
    (fun a b => by simp [fromBlocks_map, h.add]) fun Z : Finset s => ⟨_, mem (Cost.swap Z) le_rfl⟩
  let x (Z : Finset s) (a : ℝ) : O := ⟨_, mem (Cost.swap Z) (abs_nonneg a)⟩
  refine ⟨α, _, _, ‹_›, fun Z a => φ (x Z a), fun Z Z' a b ha hb => ?_⟩
  have ok (Z a) : ∃ j, ∃ c ∈ O'.comap O.subtype, x Z a = ⟨_, mem (Cost.swap j) le_rfl⟩ * c :=
    ⟨Z, ⟨_, mem 1 (abs_nonneg a)⟩, h.orders.shift (abs_nonneg a), Subtype.ext (by simp [x])⟩
  refine Eq.trans (by simp) ((H Bool (fun k => if k then x Z a else x Z' b) (Bool.forall_bool.2 ⟨ok .., ok ..⟩)).trans ?_)
  rw [gap, sub_add_cancel, ← h.smul]
  refine le_antisymm ?_ ?_ <;>
    exact (h.le id id (by simp [x, mergeRow, Matrix.mul_apply, shift, swap_mul, abs_of_nonneg, ha, hb])).trans
      (h.left (.of fun _ _ : Unit => term 1 (Cost.swap Z') 0) _ fun _ _ => h.orders.gate _)

theorem exists_flag {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {X : ℝ → α}
    (anti : AntitoneOn X (Ioi 0)) (h : ∀ a, 0 ≤ a → rk (X a) = Real.exp (-a)) :
    ∃ y : Flag α, ∀ t, y t = if 0 < t then X t else ⊤ := by
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun x => .ofReal (Real.exp (-x))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal (integrableOn_exp_neg_Ioi 0).2
  have val {S} (m : MeasurableSet S) : μ.real S = ∫ x in S ∩ Ioi 0, Real.exp (-x) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Real.exp_nonneg _) (by fun_prop), Measure.real,
      withDensity_apply _ m, Measure.restrict_restrict m]
  have top : 1 ≤ rk (⊤ : α) := by simpa [h] using Flag.rk_le_top (X 0)
  refine ⟨⟨fun t => if 0 < t then X t else ⊤, fun a b l => ?_, (rk (⊤ : α) - 1).toNNReal • .dirac 0 + μ,
    inferInstance, ?_, fun t => ?_, ?_⟩, fun _ => rfl⟩
  · by_cases ha : 0 < a
    · simpa [ha, ha.trans_le l] using anti ha (ha.trans_le l) l
    · simp [ha]
  · rw [measureReal_add_apply, val .univ, univ_inter, integral_exp_neg_Ioi_zero]; simp [top]
  · rw [measureReal_add_apply, val measurableSet_Ici]
    split_ifs with ht
    · rw [inter_eq_left.2 (Ici_subset_Ioi.2 ht), integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]
      simp [h t ht.le, Measure.real, ht]
    · rw [inter_eq_right.2 (Ioi_subset_Ici (not_lt.1 ht)), integral_exp_neg_Ioi_zero]
      simp [top, Measure.real, not_lt.1 ht]
  · rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (Integrable.smul_measure_nnreal (integrable_dirac (by simp))).add_measure ?_
    rw [integrable_withDensity_iff (by fun_prop) (by simp)]
    have := Real.GammaIntegral_convergent (s := 2 + 1) (by norm_num)
    simpa [Real.exp_nonneg, mul_comm, IntegrableOn] using this

theorem IsRank.Δ_symmDiff [Fintype s] (h : IsRank O O' r) (Z Z' : Finset s) :
    Δ r (symmDiff Z Z') ≤ Δ r Z + Δ r Z' := by
  obtain ⟨α, _, _, _, X, H⟩ := h.exists_lattices
  have rank (Z a) (ha : 0 ≤ a) : rk (X Z a) = Real.exp (-a) := by simpa [h.gap_empty] using H Z Z a a ha ha
  have ex (Z Z' a b) (ha : 0 ≤ a) (hb : 0 ≤ b) : exc (X Z a) (X Z' b) = Real.exp (-b) * gap r (symmDiff Z' Z) (a - b) := by
    rw [exc, H _ _ _ _ ha hb, rank _ _ hb]; ring
  choose y hy using fun Z => exists_flag (X := X Z) (fun a ha b hb l => excess_eq_zero₂.1 <| by
    rw [ex _ _ _ _ (le_of_lt hb) (le_of_lt ha)]; simp [h.gap_empty, l]) (rank Z)
  have one (Z Z') {a : ℝ} (ha : 0 < a) :
      ∫ p, max (p.1 - p.2 - a) 0 ∂(y Z).joint (y Z') = gap r (symmDiff Z' Z) a := by
    rw [← (Flag.integrates_excess_shift ..).eq, ← one_mul (gap ..), ← integral_exp_neg_Ioi_zero, ← integral_mul_const,
      ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : 0 < t
    · simp [hy, ht, add_pos ht ha, ex _ _ _ _ (add_pos ht ha).le ht.le]
    · simp [hy, ht, exc]
  have d (Z Z') : (y Z).d2 (y Z') ^ 2 = 4 * Δ r (symmDiff Z Z') := by
    rw [Flag.d2_sq_eq_integral, (Flag.integral_sq_eq (by fun_prop) (Flag.memLp_sub ..)).2,
      setIntegral_congr_fun (g := fun a => 2 * gap r (symmDiff Z Z') a) measurableSet_Ioi, integral_const_mul, Δ]
    · ring
    intro a ha
    have := one Z' Z ha
    rw [Flag.integral_swap] at this
    simp only [neg_sub, this, one Z Z' ha, symmDiff_comm Z']; ring
  have := Flag.quadrilateral (y ∅) (y Z) (y (symmDiff Z Z')) (y Z')
  simp only [d, ← Finset.bot_eq_empty, bot_symmDiff, symmDiff_bot, symmDiff_symmDiff_cancel_left,
    symmDiff_symmDiff_cancel_right] at this
  linarith

end GaussianFoundations.Cube.CubeVolumes
