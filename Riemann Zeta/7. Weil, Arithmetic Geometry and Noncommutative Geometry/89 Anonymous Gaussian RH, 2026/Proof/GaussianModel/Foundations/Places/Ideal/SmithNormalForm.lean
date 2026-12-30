-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Ideal.Basic

noncomputable section
namespace GaussianFoundations.Places
open Filter Topology Set MeasureTheory
variable {Λ : Type} [Limits Λ] (x y : Λ) {s t : ℝ}

theorem exists_maximiser (t : ℝ) : ∃ J : IdealMonoid₂ Λ, 0 < t → ∀ z, col (x ⊓ z) - t * col z ≤ col (x ⊓ J.rep) - t * col J.rep := by
  by_cases p : 0 < t
  swap; exact ⟨0, fun h => (p h).elim⟩
  let R := range fun z : Λ => (col z, col (x ⊓ z))
  have c : IsClosed R := IsSeqClosed.isClosed fun u a h l => by
    choose z e using h
    obtain rfl := funext e
    obtain ⟨y, h, k⟩ := Limits.exists_limit (z := z) (q := fun _ => x) l.fst_nhds fun _ => l.snd_nhds
    exact ⟨y, Prod.ext h (k 0)⟩
  have k (m : ℝ) : IsCompact (R ∩ {a | m ≤ a.2 - t * a.1}) :=
    (isCompact_Icc (a := (0, 0)) (b := ((col x - m) / t, col x))).of_isClosed_subset (c.inter (isClosed_le (by fun_prop) (by fun_prop))) <| by
      rintro _ ⟨⟨z, rfl⟩, h : m ≤ col _ - t * col z⟩
      exact ⟨⟨col_nonneg _, col_nonneg _⟩, (le_div_iff₀' p).2 (by linarith [col_inf_le_left x z]), col_inf_le_left ..⟩
  obtain ⟨a, ⟨ha, a0⟩, m⟩ := (k 0).exists_isMaxOn (f := fun a => a.2 - t * a.1) ⟨_, ⟨0, rfl⟩, by simp⟩ (by fun_prop)
  have m z : col (x ⊓ z) - t * col z ≤ a.2 - t * a.1 := (le_total _ 0).elim (·.trans a0) fun h => m (a := (_, _)) ⟨⟨z, rfl⟩, h⟩
  obtain ⟨_, ⟨⟨z, rfl⟩, hz : _ ≤ col _ - t * col z⟩, l⟩ := (k (a.2 - t * a.1)).exists_isMinOn ⟨a, ha, by simp⟩ continuousOn_fst
  have b : Below z z := below_iff.2 <| l (a := (_, _)) ⟨⟨z ⊓ z, rfl⟩, by
    have := m (z ⊔ z)
    rw [col_sup] at this; simp only [mem_ofPred_eq]; linarith [supermodular x z z]⟩
  exact ⟨.mk b, fun _ w => by rw [IdealMonoid₂.col_congr (IdealMonoid₂.rep_mk b), IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_mk b)]; exact (m w).trans hz⟩

/-- `(exists_maximiser x t).choose`, as used in `Places.level_max`, `Places.col_level`. -/
def level (t : ℝ) : IdealMonoid₂ Λ := (exists_maximiser x t).choose

theorem level_max (h : 0 < t) (z) : col (x ⊓ z) - t * col z ≤ col (x ⊓ (level x t).rep) - t * col (level x t).rep :=
  (exists_maximiser x t).choose_spec h z

theorem level_anti (p : 0 < s) (h : s ≤ t) : level x t ≤ level x s := by
  obtain rfl | h := h.eq_or_lt
  · rfl
  have a := level_max x p ((level x t).rep ⊔ (level x s).rep)
  rw [col_sup] at a
  refine below_iff.2 (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  linarith [level_max x (p.trans h) ((level x t).rep ⊓ (level x s).rep), supermodular x (level x t).rep (level x s).rep]

theorem col_level (h : 1 < t) : col (level x t).rep = 0 := by
  have := level_max x (one_pos.trans h) 0
  simp only [col_inf_zero, col_zero] at this
  nlinarith [col_inf_le_right x (level x t).rep, col_nonneg (level x t).rep]

theorem norm_sub_level (h : 0 < t) (z) : col ((x - (level x t).rep) ⊓ z) ≤ t * col z := by
  have := level_max x h ((level x t).rep + z)
  rw [col_add] at this; rw [col_sub_inf]; linarith

theorem col_sub_inf_sub (J : IdealMonoid₂ Λ) :
    col ((x - J.rep) ⊓ (y - J.rep)) = col (x ⊓ y) - (col (x ⊓ J.rep) + col (y ⊓ J.rep) - col (J.rep ⊓ (x ⊔ y))) := by
  have := abs_nonpos_iff.1 ((col_sup_sub x y J.rep).trans J.below)
  simp only [col_sub, col_sup] at this
  linarith [col_comm J.rep (x ⊔ y)]

theorem layer (n : ∀ z, col (x ⊓ z) ≤ t * col z) (D : IdealMonoid₂ Λ) :
    |col (x ⊓ y) - col ((x - D.rep) ⊓ (y - D.rep)) - t * col (y ⊓ D.rep)| ≤ t * col D.rep - col (x ⊓ D.rep) := by
  have a := n (D.rep - y)
  have b := n (y ⊓ D.rep)
  rw [col_comm, col_sub_inf, col_sub, add_comm, col_comm _ y] at a
  rw [← Lattices.inf_assoc, col_comm] at b
  rw [col_sub_inf_sub, abs_le]
  constructor <;> linarith [col_inf_sup_le D.rep x y, supermodular D.rep x y, col_comm x D.rep, col_comm y D.rep, n D.rep]

theorem col_sub_sub_inf (J D : IdealMonoid₂ Λ) : col ((x - J.rep - D.rep) ⊓ y) = col ((x - (J + D).rep) ⊓ y) := by
  have a := IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_add J D) (x - y)
  simp only [col_sub_inf, add_comm y, add_assoc] at a ⊢
  linarith [IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_add J D) x]

theorem eq_of_layers {R u : ℝ → ℝ} (h : ∀ s t, 0 < s → s ≤ t → |R t - R s| ≤ (t - s) * (u s - u t)) (p : 0 < s) (l : s ≤ t) : R t = R s := by
  have (n : ℕ) : |R t - R s| ≤ (t - s) * (u s - u t) * (1 / 2) ^ n := by
    induction n generalizing s t with
    | zero => simpa using h s t p l
    | succ n ih =>
      exact (abs_sub_le _ (R ((s + t) / 2)) _).trans ((add_le_add (ih (by linarith) (by linarith)) (ih p (by linarith))).trans_eq (by ring))
  simpa [sub_eq_zero] using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _) this

theorem integrable_level {b : ℝ} (h : 0 ≤ s) : IntegrableOn (fun t => col (y ⊓ (level x t).rep)) (Ioc s b) :=
  .of_bound (by simp) (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
    fun _ a _ _ l => Below.col_inf_le (level_anti x (h.trans_lt a.1) l) y).aestronglyMeasurable (col y)
    (.of_forall fun _ => (Real.norm_of_nonneg (col_nonneg _)).trans_le (col_inf_le_left ..))

theorem col_inf_eq_integral : col (y ⊓ x) = ∫ t in Ioc 0 1, col (y ⊓ (level x t).rep) := by
  let g t := col (y ⊓ (level x t).rep)
  let H t := col ((x - (level x t).rep) ⊓ (y - (level x t).rep))
  have i {s t} (p : 0 ≤ s) (l : s ≤ t) : IntervalIntegrable g volume s t := (intervalIntegrable_iff_integrableOn_Ioc_of_le l).2 (integrable_level x y p)
  have m {s t} (p : 0 < s) (l : s ≤ t) : g t ≤ g s := Below.col_inf_le (level_anti x p l) y
  have k {s} := eq_of_layers (s := s) (t := 2) (R := fun t => H t + t * g t - ∫ u in 0..t, g u) (u := fun t => col (level x t).rep + g t) fun s t p l => by
    obtain ⟨D, e⟩ := IdealMonoid₂.le_iff.1 (level_anti x p l)
    have a := layer _ (y - (level x t).rep) (norm_sub_level x (p.trans_le l)) D
    rw [col_sub_sub_inf, col_comm _ (y - _ - _), col_sub_sub_inf, col_comm (y - (_ + D).rep), col_sub_inf y _ D.rep, col_sub_inf x _ D.rep] at a
    simp only [← IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_add _ D), ← e] at a
    have d : col D.rep = col (level x s).rep - col (level x t).rep := by rw [e, IdealMonoid₂.col_rep_add]; ring
    have b := intervalIntegral.integral_mono_on l (i p.le l) intervalIntegrable_const fun u h => m p h.1
    have c := intervalIntegral.integral_mono_on l intervalIntegrable_const (i p.le l) fun u h => m (p.trans_le h.1) h.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at b c
    rw [← intervalIntegral.integral_add_adjacent_intervals (i le_rfl p.le) (i p.le l), abs_le]
    rw [abs_le, d] at a
    have := level_max x p (level x t).rep
    simp only [H, g] at b c ⊢
    constructor <;> linarith
  have z {t} (h : 1 < t) (q : Λ) : col (q ⊓ (level x t).rep) = 0 := le_antisymm ((col_inf_le_right ..).trans_eq (col_level x h)) (col_nonneg _)
  have e : H 2 + 2 * g 2 - ∫ u in 0..2, g u = col (y ⊓ x) - ∫ u in Ioc 0 1, g u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (i le_rfl zero_le_one) (i zero_le_one one_le_two),
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le one_le_two,
      setIntegral_eq_zero_of_forall_eq_zero (t := Ioc 1 2) fun t h => z h.1 y]
    simp [H, g, col_sub_inf_sub, col_comm (level x 2).rep, z, col_comm x y]
  rw [← sub_eq_zero, ← abs_nonpos_iff, ← e]
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun s => 2 * s * col y) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioc_mem_nhdsGT two_pos] with s ⟨p, l⟩
  have a : H s ≤ _ := norm_sub_level x p _
  have b := intervalIntegral.integral_mono_on p.le (i le_rfl p.le) intervalIntegrable_const fun u _ => col_inf_le_left y _
  have c : 0 ≤ ∫ u in 0..s, g u := intervalIntegral.integral_nonneg p.le fun _ _ => col_nonneg _
  rw [intervalIntegral.integral_const, smul_eq_mul] at b
  rw [col_sub] at a
  rw [k p l, abs_le]
  have : 0 ≤ H s := col_nonneg _
  have : 0 ≤ s * g s := mul_nonneg p.le (col_nonneg _)
  simp only [g] at *
  constructor <;> linarith

/-- Predicate for smith normal form used in `Places.Affine.add`, `Places.Affine.mul`. -/
def Affine (Ψ : Λ → ℝ) : Prop := ∀ x, IntegrableOn (fun t => Ψ (level x t).rep) (Ioc 0 1) ∧ Ψ x = ∫ t in Ioc 0 1, Ψ (level x t).rep

namespace Affine
variable {Ψ Ψ' : Λ → ℝ}

theorem right (y : Λ) : Affine fun x => col (y ⊓ x) := fun x => ⟨integrable_level x y le_rfl, col_inf_eq_integral x y⟩
theorem const (c : ℝ) : Affine fun _ : Λ => c := fun _ => by simp
theorem congr (h : Affine Ψ) (e : ∀ x, Ψ' x = Ψ x) : Affine Ψ' := funext e ▸ h

theorem add (h : Affine Ψ) (k : Affine Ψ') : Affine fun x => Ψ x + Ψ' x := fun x =>
  ⟨(h x).1.add (k x).1, by rw [integral_add (h x).1 (k x).1, ← (h x).2, ← (k x).2]⟩

theorem mul (h : Affine Ψ) (c : ℝ) : Affine fun x => c * Ψ x := fun x => ⟨(h x).1.const_mul c, by rw [integral_const_mul, ← (h x).2]⟩

end Affine
end GaussianFoundations.Places
