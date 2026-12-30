-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.Marks.Weyl
import GaussianModel.Foundations.Ideles.Boxes

noncomputable section
namespace GaussianFoundations.Theta.Marks
open Ideles hiding Class
open NumberField.mixedEmbedding Module
open scoped Classical Pointwise
variable {K : Type} [Field K] [NumberField K]

variable (K) in
/-- Construction for additive characters lattices used in `Theta.Marks.exists_char`, `Theta.Marks.isTest_digits`. -/
def chars : AddSubmonoid (Adele K →+ UnitAddCircle) where
  carrier := {ψ | ∃ N ≠ 0, ∃ l : mixedSpace K →L[ℝ] ℝ, ∀ z ∈ multiples K N, ψ z = l (arch z)}
  zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
  add_mem' := fun ⟨N, n, l, h⟩ ⟨M, m, l', k⟩ => ⟨N * M, mul_ne_zero n m, l + l', fun z i => by
    simp [h z (multiples_le (by simp) i), k z (multiples_le (by simp) i)]⟩

theorem continuous_char (ψ) : ψ ∈ chars K → Continuous ψ := fun ⟨N, n, l, h⟩ =>
  continuous_of_continuousAt_zero ψ (ContinuousAt.congr (f := fun z : Adele K => (l (arch z) : UnitAddCircle)) (Continuous.continuousAt (by fun_prop))
    (Filter.mem_of_superset ((isOpen_multiples n).mem_nhds (zero_mem _)) fun z m => (h z m).symm))

theorem exists_char (z : Adele K) (h : z ≠ 0) : ∃ ψ ∈ chars K, ψ z ≠ 0 := by
  by_cases a : arch z = 0
  · obtain ⟨N, n, s⟩ := exists_small_subset (compl_singleton_mem_nhds h.symm)
    obtain ⟨χ, k⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (a := (z : Adele K ⧸ multiples K N)) fun e =>
      s ⟨by simp [a], (QuotientAddGroup.eq_zero_iff z).1 e⟩ rfl
    let i : AddCircle (1 : ℚ) →+ UnitAddCircle := QuotientAddGroup.map _ _ (Rat.castHom ℝ) (by simp)
    have inj x : i x = 0 → x = 0 := QuotientAddGroup.induction_on x fun x e => (AddCircle.coe_eq_zero_iff _).2
      (((AddCircle.coe_eq_zero_iff (x := (x : ℝ)) 1).1 e).imp fun n e => Rat.cast_injective (α := ℝ) (by simpa using e))
    exact ⟨(i.comp χ).comp (QuotientAddGroup.mk' _), ⟨N, n, 0, fun z m =>
      (congrArg (i.comp χ) ((QuotientAddGroup.eq_zero_iff z).2 m)).trans (map_zero _)⟩, fun e => k (inj _ e)⟩
  · obtain ⟨l, e⟩ := SeparatingDual.exists_eq_one (R := ℝ) a
    refine ⟨.mk' (fun z => ((2⁻¹ : ℝ) • l) (arch z)) (by simp [mul_add]), ⟨1, one_ne_zero, _, fun _ _ => rfl⟩, ?_⟩
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := 2⁻¹) (by norm_num)).not.2 (by simp)
    simpa [e] using this

theorem isTest_digits (M : ℕ) {Ω : Type} [Fintype Ω] (ψ : Ω → chars K) : ∃ N, IsTest N fun z ω => digit M ((ψ ω).1 z) := by
  have (ψ : chars K) : ∃ N, IsTest N fun z => digit M (ψ.1 z) := by
    obtain ⟨ψ, N, n, l, h⟩ := ψ
    refine ⟨N, ((IsTest.floor n ((M : ℝ) • l) (g := fun z => M * (ψ z - l (arch z)).out + 1 / 2) fun z _ z' _ m => ?_).comp Int.cast).congr fun z _ => ?_⟩
    · rw [sub_eq_sub_iff_sub_eq_sub.1 (show ψ z' - ψ z = l (arch z') - l (arch z) by simpa using h _ m)]
    · simpa [round_eq, mul_add, add_assoc] using (digit_coe M (l (arch z) + (ψ z - l (arch z)).out)).symm
  choose N h using fun ω => this (ψ ω)
  have n : ∏ ω, N ω ≠ 0 := Finset.prod_ne_zero_iff.2 fun ω _ => (h ω).ne_zero
  exact ⟨_, .pi n fun ω => (h ω).mono n (Finset.dvd_prod_of_mem _ (by simp))⟩

theorem exists_moderate (u : Idele K) {a : ℝ} (p : 0 < a) (b : ℝ) : ∃ (W : Set (Idele K)) (F : Finset K), IsCompact W ∧
    (∀ x, inorm x ∈ Set.Icc a b → ∃ y ∈ W, ∃ k, y * diag k = x) ∧
      ∀ x ∈ W, ∀ t, x.1 * algebraMap K _ t ∈ cube K 2 ∨ (u * x).1 * algebraMap K _ t ∈ cube K 2 → t ∈ F := by
  obtain ⟨C, c, h⟩ := exists_compact K
  have w := ((isCompact_Icc (a := -b.log) (b := -a.log)).image continuous_realIdele).mul c
  have f := finite_of_isCompact (((w.union (w.smul u)).inv.image Units.continuous_val).mul (isCompact_cube (r := 2)))
  refine ⟨_, f.toFinset, w, fun x m => ?_, fun x m t k => f.mem_toFinset.2 ?_⟩
  · have q := inorm_pos x
    obtain ⟨k, i⟩ := h ((realIdele K (-(inorm x).log))⁻¹ * x) (by simp [Real.exp_log q, q.ne'])
    exact ⟨_, Set.mul_mem_mul ⟨-(inorm x).log, ⟨by gcongr; exact m.2, by gcongr; exact m.1⟩, rfl⟩ i, k⁻¹, by simp [mul_assoc]⟩
  · obtain k | k := k
    exacts [⟨_, ⟨x⁻¹, Set.inv_mem_inv.2 (.inl m), rfl⟩, _, k, x.inv_mul_cancel_left _⟩,
      ⟨_, ⟨(u * x)⁻¹, Set.inv_mem_inv.2 (.inr ⟨x, m, rfl⟩), rfl⟩, _, k, (u * x).inv_mul_cancel_left _⟩]

theorem exists_lattice (F : Finset K) : ∃ w : Fin (finrank ℚ K) → K, LinearIndependent ℤ w ∧ ∃ k : ℕ,
    ∀ t ∈ F, ∃ l : _ → ℤ, ∑ j, ‖l j‖ ≤ k ∧ ∑ j, l j • w j = t := by
  let e := finBasis ℚ K
  obtain ⟨⟨n, z⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : F × _ => e.repr p.1 p.2
  choose l h using h
  replace z : (n : ℚ) ≠ 0 := by simpa using z
  obtain ⟨k, b⟩ := Finite.exists_le fun t => ⌈∑ j, ‖l (t, j)‖⌉₊
  refine ⟨fun j => (n : ℚ)⁻¹ • e j, (e.linearIndependent.units_smul fun _ => (Units.mk0 _ z)⁻¹).restrict_scalars' ℤ, k,
    fun t m => ⟨_, Nat.ceil_le.1 (b ⟨t, m⟩), (Finset.sum_congr rfl fun j _ => ?_).trans (e.sum_repr t)⟩⟩
  simp only [eq_intCast, zsmul_eq_mul] at h
  rw [← smul_assoc, zsmul_eq_mul, h]; field_simp

theorem eq_zero_of_relation {u : Idele K} (n : (u : Ideles.Class K) ≠ 1) {a b : K} (h : algebraMap K _ a + u.1 * algebraMap K _ b = 0) :
    a = 0 ∧ b = 0 := by
  have : Nontrivial (Adele K) := arch.domain_nontrivial
  obtain rfl | z := eq_or_ne b 0
  · simpa using h
  have e : algebraMap K _ (-a * b⁻¹) = u.1 := by rw [map_mul, map_neg, neg_eq_of_add_eq_zero_right h, mul_assoc, ← map_mul]; simp [z]
  exact (n ((QuotientGroup.eq_one_iff u).2 ⟨.mk0 (-a * b⁻¹) fun k => u.ne_zero (by rw [← e, k, map_zero]), Units.ext e⟩)).elim

variable {κ : Type}

/-- Construction for additive characters lattices used in `Theta.Marks.no_relation`. -/
def bases (u : Idele K) (w : κ → K) (x : Idele K) : κ ⊕ κ → Adele K :=
  Sum.elim (fun j => x.1 * algebraMap K _ (w j)) fun j => (u * x).1 * algebraMap K _ (w j)

theorem no_relation [Fintype κ] {u : Idele K} (n : (u : Ideles.Class K) ≠ 1) {w : κ → K} (free : LinearIndependent ℤ w) (x) (h : κ ⊕ κ → ℤ)
    (e : ∑ j, h j • bases u w x j = 0) : h = 0 := by
  have := eq_zero_of_relation n (a := ∑ j, h (.inl j) • w j) (b := ∑ j, h (.inr j) • w j) (x.mul_right_eq_zero.1 (by
    rw [← e, Fintype.sum_sum_type]
    simp only [bases, Sum.elim_inl, Sum.elim_inr, mul_add, map_sum, Finset.mul_sum, zsmul_eq_mul, map_mul, map_intCast, Units.val_mul]
    refine congrArg₂ _ ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ => by ring))
  rw [Fintype.linearIndependent_iff] at free
  ext (j | j); exacts [free (h <| .inl ·) this.1 j, free (h <| .inr ·) this.2 j]

end GaussianFoundations.Theta.Marks
