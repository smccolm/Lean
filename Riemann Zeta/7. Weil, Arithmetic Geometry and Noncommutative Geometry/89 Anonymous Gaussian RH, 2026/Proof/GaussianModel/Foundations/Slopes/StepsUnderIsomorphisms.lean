-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.HarderNarasimhanSteps

noncomputable section
namespace GaussianFoundations.HarderNarasimhanLattice
open Filter Topology MeasureTheory Set
variable {α β γ : Type*} [Lattice α] [Lattice β] [Lattice γ] {P : α → Prop} {r d : α → ℝ} {P' : β → Prop} {r' d' : β → ℝ}
  {a b x : α} {a' b' : β} {t w C : ℝ} (S : HarderNarasimhanLattice P r d) (T : HarderNarasimhanLattice P' r' d') {φ : α → β}

theorem eq_of_family [S.IsComplete] {z : ℝ → α} {F : ℝ → ℝ} (h : Pair P a b) (p : ∀ t, Pair P a (z t)) (l : ∀ t, z t ≤ b)
    (up : ∀ w, S.h0 a b w ≤ F w) (low : ∀ t, F (-t) ≤ d (z t) - d a - t * (r (z t) - r a))
    (c : ∀ t, Tendsto (fun s => r (z s)) (𝓝[≤] t) (𝓝 (r (z t)))) : (∀ w, S.h0 a b w = F w) ∧ ∀ t, S.step a b t = z t := by
  have k t := S.le_h0 h (p t).2 (p t).3 (l t)
  refine ⟨neg_surjective.forall.2 fun t => by linarith [up (-t), low t, k t (-t)], fun t => ?_⟩
  have q : Pair P (z t) (S.step a b t) := ⟨(p t).2, S.step_mem h t, S.le_step_of_max h (p t).2 (p t).3 (l t) ((up _).trans (low t))⟩
  have e : r (S.step a b t) = r (z t) := (S.mono q.1 q.2 q.3).antisymm' <|
    ge_of_tendsto ((c t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)) <| eventually_nhdsWithin_of_forall fun s (hs : s < t) => by
      nlinarith [up (-s), low s, k s (-t), S.h0_step h t, S.le_h0 h q.2 (S.le_step h t) (S.step_le h t) (-s)]
  exact (S.eq_of_le q e.le (by linear_combination up (-t) + low t - S.h0_step h t + t * e)).symm

/-- Conditions for steps under isomorphisms with fields including `source`, `target`, `nonneg`, `rank_eq`. See `HarderNarasimhanLattice.Scales.toAlike`. -/
structure Alike (S : HarderNarasimhanLattice P r d) (T : HarderNarasimhanLattice P' r' d') (a b : α) (a' b' : β) (C : ℝ) : Prop where
  source : Pair P a b
  target : Pair P' a' b'
  nonneg : 0 ≤ C
  rank_eq : r' b' - r' a' = C * (r b - r a)
  degree_eq : d' b' - d' a' = C * (d b - d a)
  h0_eq (w : ℝ) : T.h0 a' b' w = C * S.h0 a b w

/-- Structure for steps under isomorphisms with fields `apply`. See `HarderNarasimhanLattice.Scales.comp`. -/
structure Scales (S : HarderNarasimhanLattice P r d) (T : HarderNarasimhanLattice P' r' d') (a b : α) (φ : α → β) (C : ℝ) : Prop extends Alike S T a b (φ a) (φ b) C where
  apply (x : α) : P x → a ≤ x → x ≤ b →
    P' (φ x) ∧ φ a ≤ φ x ∧ φ x ≤ φ b ∧ r' (φ x) - r' (φ a) = C * (r x - r a) ∧ d' (φ x) - d' (φ a) = C * (d x - d a)

variable {S T}

namespace Alike
variable (k : Alike S T a b a' b' C)
include k

theorem h1_eq (w : ℝ) : T.h1 a' b' w = C * S.h1 a b w := by rw [h1, h1, k.h0_eq, k.rank_eq, k.degree_eq]; ring

theorem le (H : S.Le a b t) : T.Le a' b' t := by rw [T.le_iff k.target, k.h0_eq, H.h0_eq k.source (by simp), mul_zero]
theorem ge (H : S.QuotientSlopesGe a b t) : T.QuotientSlopesGe a' b' t := by rw [T.ge_iff k.target, k.h1_eq, H.h1_eq k.source (by simp), mul_zero]

theorem symm (n : C ≠ 0) : Alike T S a' b' a b C⁻¹ :=
  ⟨k.target, k.source, inv_nonneg.2 k.nonneg, by simp [k.rank_eq, n], by simp [k.degree_eq, n], by simp [k.h0_eq, n]⟩

theorem trans {P'' : γ → Prop} {r'' d'' : γ → ℝ} {U : HarderNarasimhanLattice P'' r'' d''} {a'' b'' C'} (k' : Alike T U a' b' a'' b'' C') :
    Alike S U a b a'' b'' (C' * C) :=
  ⟨k.source, k'.target, mul_nonneg k'.nonneg k.nonneg, by rw [k'.rank_eq, k.rank_eq, mul_assoc], by rw [k'.degree_eq, k.degree_eq, mul_assoc],
    fun w => by rw [k'.h0_eq, k.h0_eq, mul_assoc]⟩

variable [S.IsComplete] [T.IsComplete]

theorem rank_step (t : ℝ) : r' (T.step a' b' t) - r' a' = C * (r (S.step a b t) - r a) := by
  have A : HasSubgradient (T.h0 a' b') fun w => C * (r (S.step a b (-w)) - r a) := fun w v => by
    simp only [k.h0_eq]; linarith [mul_le_mul_of_nonneg_left (S.exists_subgradient k.source w v) k.nonneg]
  have B := T.exists_subgradient k.target
  simp only [← S.law_Ici k.source, ← T.law_Ici k.target] at A B ⊢
  simpa using (B.le A ((tendsto_real_Ici _ (-t)).const_mul C)).antisymm (A.le B (tendsto_real_Ici _ (-t)))

theorem law_eq : T.law a' b' = ENNReal.ofReal C • S.law a b :=
  Measure.ext_of_Ici _ _ fun t => by
    rw [Measure.smul_apply, ← ofReal_measureReal, ← ofReal_measureReal, T.law_Ici k.target, S.law_Ici k.source, k.rank_step,
      ENNReal.ofReal_mul k.nonneg, smul_eq_mul]

theorem step_eq_of {z : β} (hz : P' z) (l : a' ≤ z) (l' : z ≤ b') (hr : r' z - r' a' = C * (r (S.step a b t) - r a))
    (hd : d' z - d' a' = C * (d (S.step a b t) - d a)) : T.step a' b' t = z := by
  have e : T.h0 a' b' (-t) = d' z - d' a' - t * (r' z - r' a') := by rw [hr, hd, k.h0_eq, S.h0_step k.source]; ring
  refine (T.eq_of_le ⟨hz, T.step_mem k.target t, T.le_step_of_max k.target hz l l' e.le⟩ (by linarith [k.rank_step t]) ?_).symm
  rw [T.h0_step k.target, hr, k.rank_step] at e; linarith

end Alike

theorem Mor.alike {f g} (m : Mor S T f g) (h : Pair P a b) (h' : Pair P' a' b') (hb : f b ⊔ a' = b') (ha : b ⊓ g a' = a)
    (hd : d' b' - d' a' ≤ d b - d a) : Alike S T a b a' b' 1 := by
  have h1 := m.rank h.2 h'.1
  have h2 := m.degree h.2 h'.1
  rw [ha, hb] at h1 h2
  exact ⟨h, h', zero_le_one, by linarith, by linarith, fun w => by
    rw [one_mul, m.h0_eq h h' (m.gc.l_le (ha ▸ inf_le_right)) hb (by linarith) hd ha]⟩

namespace Scales

theorem step_eq [S.IsComplete] [T.IsComplete] (k : Scales S T a b φ C) (t : ℝ) : T.step (φ a) (φ b) t = φ (S.step a b t) :=
  let ⟨h1, h2, h3, h4, h5⟩ := k.apply _ (S.step_mem k.source t) (S.le_step k.source t) (S.step_le k.source t)
  k.step_eq_of h1 h2 h3 h4 h5

theorem comp {P'' : γ → Prop} {r'' d'' : γ → ℝ} {U : HarderNarasimhanLattice P'' r'' d''} {ψ C'} (k : Scales S T a b φ C) (k' : Scales T U (φ a) (φ b) ψ C') :
    Scales S U a b (fun x => ψ (φ x)) (C' * C) := by
  refine ⟨k.toAlike.trans k'.toAlike, fun x hx l l' => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := k.apply x hx l l'
  simpa only [h4, h5, mul_assoc] using k'.apply _ h1 h2 h3

variable (h : Pair P a b) (hC : 0 ≤ C) (H : ∀ x, P x → a ≤ x → x ≤ b →
  P' (φ x) ∧ φ a ≤ φ x ∧ φ x ≤ φ b ∧ r' (φ x) - r' (φ a) = C * (r x - r a) ∧ d' (φ x) - d' (φ a) = C * (d x - d a))
include h hC H

theorem of_h0 (up : ∀ w, T.h0 (φ a) (φ b) w ≤ C * S.h0 a b w) : Scales S T a b φ C := by
  obtain ⟨h1, h2, -, h4, h5⟩ := H b h.2 h.3 le_rfl
  have h' : Pair P' (φ a) (φ b) := ⟨(H a h.1 le_rfl h.3).1, h1, h2⟩
  refine ⟨⟨h, h', hC, h4, h5, fun w => (up w).antisymm (S.mul_h0_le T h h' hC fun x hx l l' => ?_)⟩, H⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := H x hx l l'
  exact ⟨_, h1, h2, h3, by rw [h4, h5]; linarith⟩

theorem of_h1 (up : ∀ w, T.h1 (φ a) (φ b) w ≤ C * S.h1 a b w) : Scales S T a b φ C := of_h0 h hC H fun w => by
  obtain ⟨-, -, -, h4, h5⟩ := H b h.2 h.3 le_rfl
  have := up w
  rw [h1, h1, h4, h5] at this; linarith

theorem of_surjective (onto : ∀ z, P' z → φ a ≤ z → z ≤ φ b → ∃ x, P x ∧ a ≤ x ∧ x ≤ b ∧ φ x = z) : Scales S T a b φ C :=
  of_h0 h hC H fun w => T.h0_le ⟨(H a h.1 le_rfl h.3).1, (H b h.2 h.3 le_rfl).1, (H b h.2 h.3 le_rfl).2.1⟩ fun z hz k k' => by
    obtain ⟨x, hx, l, l', rfl⟩ := onto z hz k k'
    obtain ⟨-, -, -, h4, h5⟩ := H x hx l l'
    rw [h4, h5]; linarith [mul_le_mul_of_nonneg_left (S.le_h0 h hx l l' w) hC]

end Scales

theorem tendsto_h0_sub (S : HarderNarasimhanLattice P r d) [S.IsComplete] (h : Pair P a b) (sat : S.Saturated a b) {σ : Type*} {l : Filter σ} {x : σ → α}
    (p : ∀ n, Pair P a (x n)) (le : ∀ n, x n ≤ b) (t : Tendsto (fun n => r (x n) - r a) l (𝓝 0)) (w : ℝ) :
    Tendsto (fun n => S.h0 a (x n) w) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun e he => .of_forall fun n => he.trans_le (S.h0_nonneg (p n) w), fun e he => ?_⟩
  obtain ⟨v, hv, k⟩ := (((S.tendsto_h0 h sat).eventually_lt_const (half_pos he)).and (eventually_le_atBot w)).exists
  filter_upwards [(t.const_mul (w - v)).eventually_lt_const (u := e / 2) (by simpa)] with n hn
  linarith [S.h0_le_add (p n) k, S.h0_sub_le (p n) ⟨(p n).2, h.2, le n⟩ v]

end GaussianFoundations.HarderNarasimhanLattice
