-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.Orbits
open Filter Topology Set

theorem exists_sharp {a b ε : ℝ} (a₀ : 0 ≤ a) (ab : a < b) (b₁ : b ≤ 1) (pos : 0 < ε) : ∃ m n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
    (s ≤ a → 1 - (1 - s ^ m) ^ n < ε) ∧ (b ≤ s → (1 - s ^ m) ^ n < ε) := by
  obtain ⟨t, p, q⟩ := exists_between ab
  have t₀ : 0 < t := by linarith
  have low := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg a₀ t₀.le) ((div_lt_one t₀).2 p)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one a₀ (by linarith))
  have high := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div t₀).2 q))
  obtain ⟨m, low, high⟩ := ((low.eventually_lt_const (u := ε) (by simpa)).and (high.eventually_lt_const pos)).exists
  refine ⟨m, ⌈(t ^ m)⁻¹⌉₊, fun s ⟨s₀, s₁⟩ => ?_⟩
  have one : s ^ m ≤ 1 := pow_le_one₀ s₀ s₁
  refine ⟨fun l => lt_of_le_of_lt ?_ low, fun l => lt_of_le_of_lt ?_ high⟩
  · calc _ ≤ ⌈(t ^ m)⁻¹⌉₊ * s ^ m := by
          have := one_add_mul_le_pow (a := -s ^ m) (by linarith) ⌈(t ^ m)⁻¹⌉₊
          rw [← sub_eq_add_neg] at this; linarith
      _ ≤ ((t ^ m)⁻¹ + 1) * a ^ m := by gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
      _ = _ := by ring
  · calc _ ≤ Real.exp (-s ^ m) ^ ⌈(t ^ m)⁻¹⌉₊ := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ ≤ _ := by
          rw [← Real.exp_nat_mul, mul_neg, Function.comp, div_pow, div_eq_inv_mul]
          have : 0 ≤ b := by linarith
          gcongr; exact Nat.le_ceil _

section
variable {X Φ : Type*} {s : Φ → X → ℝ} {A A' B B' : Set X}

/-- Conditions for separation with fields including `mem`, `zero`, `one`, `mul`. See `Orbits.Boolean.pow`. -/
structure Boolean (s : Φ → X → ℝ) : Prop where
  mem (Y x) : s Y x ∈ Icc 0 1
  zero : ∃ Y, ∀ x, s Y x = 0
  one : ∃ Y, ∀ x, s Y x = 1
  mul (Y Y') : ∃ W, ∀ x, s W x = s Y x * s Y' x
  union (Y Y') : ∃ W, ∀ x, s W x = 1 - (1 - s Y x) * (1 - s Y' x)

/-- `∀ ε > 0, ∃ Y, (∀ x ∈ A, s Y x < ε) ∧ ∀ x ∈ B, 1 - s Y x < ε`, as used in `Orbits.Boolean.empty`, `Orbits.Separated.mono`. -/
def Separated (s : Φ → X → ℝ) (A B : Set X) : Prop := ∀ ε > 0, ∃ Y, (∀ x ∈ A, s Y x < ε) ∧ ∀ x ∈ B, 1 - s Y x < ε

theorem Separated.mono (h : Separated s A B) (a : A' ⊆ A) (b : B' ⊆ B) : Separated s A' B' := fun ε pos =>
  (h ε pos).imp fun _ h => ⟨fun x m => h.1 x (a m), fun x m => h.2 x (b m)⟩

theorem separated_dual : Separated (1 - s · ·) B A ↔ Separated s A B := by simp only [Separated, sub_sub_cancel, and_comm]

namespace Boolean
variable (h : Boolean s)
include h

theorem dual : Boolean (1 - s · ·) :=
  ⟨fun Y x => Icc.one_sub_mem (h.mem Y x), h.one.imp fun _ e => by simp [e], h.zero.imp fun _ e => by simp [e],
    fun Y Y' => (h.union Y Y').imp fun _ e => by simp [e], fun Y Y' => (h.mul Y Y').imp fun _ e => by simp [e]⟩

theorem pow (Y) : ∀ n : ℕ, ∃ W, ∀ x, s W x = s Y x ^ n
  | 0 => by simpa using h.one
  | n + 1 => let ⟨W, e⟩ := pow Y n; by simpa [e, pow_succ] using h.mul W Y

theorem empty : Separated s A ∅ := fun _ pos => h.zero.imp fun _ e => by simp [e, pos]

theorem union_left (a : Separated s A B) (b : Separated s A' B) : Separated s (A ∪ A') B := fun ε pos => by
  obtain ⟨Y, a, a'⟩ := a _ (half_pos pos)
  obtain ⟨Y', b, b'⟩ := b _ (half_pos pos)
  refine (h.mul Y Y').imp fun W e => ⟨fun x m => ?_, fun x m => ?_⟩ <;> rw [e] <;> obtain ⟨_, _⟩ := h.mem Y x <;> obtain ⟨_, _⟩ := h.mem Y' x
  · obtain m | m := m
    exacts [by nlinarith [a x m], by nlinarith [b x m]]
  · nlinarith [a' x m, b' x m]

theorem union_right (a : Separated s A B) (b : Separated s A B') : Separated s A (B ∪ B') :=
  separated_dual.1 (h.dual.union_left (separated_dual.2 a) (separated_dual.2 b))

theorem separated [TopologicalSpace X] (c : ∀ Y, Continuous (s Y)) (cA : IsCompact A) (cB : IsCompact B)
    (lt : ∀ x ∈ A, ∀ y ∈ B, ∃ Y, s Y x < s Y y) : Separated s A B := by
  refine cA.induction_on (p := (Separated s · B)) (separated_dual.1 h.dual.empty) (fun _ _ l k => k.mono l le_rfl) (fun _ _ => h.union_left) fun x m => ?_
  refine cB.induction_on (p := fun B => ∃ U ∈ 𝓝[A] x, Separated s U B) ⟨_, univ_mem, h.empty⟩ (fun _ _ l ⟨U, u, k⟩ => ⟨U, u, k.mono le_rfl l⟩)
    (fun _ _ ⟨U, u, a⟩ ⟨V, v, b⟩ => ⟨_, inter_mem u v, h.union_right (a.mono inter_subset_left le_rfl) (b.mono inter_subset_right le_rfl)⟩) fun y n => ?_
  obtain ⟨Y, lt⟩ := lt x m y n
  obtain ⟨a, xa, lt⟩ := exists_between lt
  obtain ⟨b, ab, lt⟩ := exists_between lt
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (((c Y).tendsto y).eventually_const_le lt), _,
    mem_nhdsWithin_of_mem_nhds (((c Y).tendsto x).eventually_le_const xa), fun ε pos => ?_⟩
  obtain ⟨m, n, k⟩ := exists_sharp ((h.mem Y x).1.trans xa.le) ab (lt.le.trans (h.mem Y y).2) pos
  obtain ⟨Y', e⟩ := h.pow Y m
  obtain ⟨W, e'⟩ := h.dual.pow Y' n
  simp only [e] at e'
  exact ⟨W, fun x l => by linarith [e' x, (k _ (h.mem Y x)).1 l], fun x l => by linarith [e' x, (k _ (h.mem Y x)).2 l]⟩

end Boolean
end

variable {Z : Flow} {V Φ : Type*} {s : Φ → V → Z → ℝ} {τ : Z}

/-- `Z.pos ⁻¹' Ico 0 (Z.pos τ)`, as used in `Orbits.volume_domain`, `Orbits.isBounded_domain`. -/
def domain (τ : Z) : Set Z := Z.pos ⁻¹' Ico 0 (Z.pos τ)

theorem measurableSet_domain : MeasurableSet (domain τ) := Z.measurable_pos measurableSet_Ico
theorem isBounded_domain : Bornology.IsBounded (domain τ) := (Z.isCompact_preimage_pos isCompact_Icc).isBounded.subset (preimage_mono Ico_subset_Icc_self)

theorem volume_domain (p : 0 < Z.pos τ) : MeasureTheory.volume.real (domain τ) = Z.pos τ := by
  simp [MeasureTheory.Measure.real, domain, Z.volume_preimage_pos, p.le]

theorem existsUnique_domain (p : 0 < Z.pos τ) (z : Z) : ∃! n : ℤ, z * τ ^ n ∈ domain τ := by
  simpa [domain] using existsUnique_add_zsmul_mem_Ico p (Z.pos z) 0

theorem recurrent (p : 0 < Z.pos τ) (θ : Z) {U : Set Z} (u : U ∈ 𝓝 1) : ∃ (n : ℕ) (k : ℤ), θ ^ (n + 1) * τ ^ k ∈ U := by
  choose k m _ using fun n : ℕ => existsUnique_domain p (θ ^ n)
  obtain ⟨a, _, φ, mono, t⟩ := tendsto_subseq_of_bounded isBounded_domain m
  obtain ⟨δ, pos, sub⟩ := Metric.mem_nhds_iff.1 u
  obtain ⟨N, t⟩ := Metric.cauchySeq_iff'.1 t.cauchySeq δ pos
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_lt (mono N.lt_add_one)
  refine ⟨n, k (φ (N + 1)) - k (φ N), sub ?_⟩
  rw [Metric.mem_ball, ← dist_mul_left (θ ^ φ N), ← dist_mul_right _ _ (τ ^ k (φ N))]
  convert t (N + 1) (by simp) using 2 <;> simp only [Function.comp, e] <;> group

/-- Conditions for separation with fields `boolean`, `continuous`, `translate`, `periodic`. See `Orbits.Shares.le_of_le`. -/
structure Shares (s : Φ → V → Z → ℝ) : Prop where
  boolean : Boolean fun Y (x : Σ _ : V, Z) => s Y x.1 x.2
  continuous (Y v) : Continuous (s Y v)
  translate (Y u) : ∃ W, ∀ v z, s W v z = s Y v (u * z)
  periodic (v) : ∃ τ, 0 < Z.pos τ ∧ ∀ Y z (n : ℤ), s Y v (z * τ ^ n) = s Y v z

theorem Shares.le_of_le (h : Shares s) {v θ Y} (l : ∀ z, s Y v z ≤ s Y v (z * θ)) (z) : s Y v (z * θ) ≤ s Y v z := le_of_not_gt fun lt => by
  obtain ⟨τ, p, e⟩ := h.periodic v
  obtain ⟨n, k, m⟩ := recurrent p θ ((((h.continuous Y v).comp (continuous_const_mul z)).tendsto' 1 _ (by simp)).eventually_lt_const lt)
  have : Monotone fun n : ℕ => s Y v (z * θ ^ n) := monotone_nat_of_le_succ fun n => by simpa [pow_succ, mul_assoc] using l (z * θ ^ n)
  exact (this (Nat.le_add_left 1 n)).not_gt (by simpa [← mul_assoc, e] using m)

theorem Shares.exists_first (h : Shares s) {I : Finset V} (ne : I.Nonempty)
    (diff : ∀ v ∈ I, ∀ v' ∈ I, ∀ θ, (∀ Y z, s Y v z = s Y v' (z * θ)) → v = v') :
    ∃ v ∈ I, ∀ ε > 0, ∃ Y, (∀ z, s Y v z < ε) ∧ ∀ v' ∈ I, v' ≠ v → ∀ z, 1 - s Y v' z < ε := by
  classical
  let _ : Preorder V := {
    le v v' := ∃ θ, ∀ Y z, s Y v z ≤ s Y v' (z * θ)
    le_refl v := ⟨1, by simp⟩
    le_trans := fun _ _ _ ⟨θ, a⟩ ⟨θ', b⟩ => ⟨θ * θ', fun Y z => mul_assoc z θ θ' ▸ (a Y z).trans (b ..)⟩ }
  obtain ⟨v, m, min⟩ := I.exists_minimal ne
  choose τ p e using h.periodic
  let O v : Set (Σ _ : V, Z) := Sigma.mk v '' closure (domain (τ v))
  have c v : IsCompact (O v) := isBounded_domain.isCompact_closure.image continuous_sigmaMk
  have sep := h.boolean.separated (fun Y => continuous_sigma (h.continuous Y)) (c v) ((I.erase v).isCompact_biUnion fun v _ => c v) <| by
    rintro _ ⟨z, _, rfl⟩ y hy
    obtain ⟨v', n, z', _, rfl⟩ := mem_iUnion₂.1 hy
    obtain ⟨ne, n⟩ := Finset.mem_erase.1 n
    by_contra! l
    have a Y u : s Y v' u ≤ s Y v (u * (z'⁻¹ * z)) := let ⟨W, e⟩ := h.translate Y (u * z'⁻¹); by simpa [e, mul_assoc] using l W
    obtain ⟨θ, b⟩ := min n ⟨_, a⟩
    have b Y u := mul_assoc u _ θ ▸ b Y (u * (z'⁻¹ * z))
    exact ne (diff v' n v m _ fun Y u => (a Y u).antisymm ((b Y u).trans (h.le_of_le (fun u => (a Y u).trans (b Y u)) u)))
  refine ⟨v, m, fun ε pos => (sep ε pos).imp fun Y ⟨a, b⟩ => ⟨fun z => ?_, fun v' n ne z => ?_⟩⟩
  · obtain ⟨k, d, _⟩ := existsUnique_domain (p v) z
    simpa [e] using a _ ⟨_, subset_closure d, rfl⟩
  · obtain ⟨k, d, _⟩ := existsUnique_domain (p v') z
    simpa [e] using b _ (mem_iUnion₂.2 ⟨v', Finset.mem_erase.2 ⟨ne, n⟩, _, subset_closure d, rfl⟩)

end GaussianFoundations.Orbits
