import GaussianModel.Foundations.Statement.TameSequences
import GaussianModel.Foundations.CategoriesAndStructures.RanksDegreesSlopes

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Filter MeasureTheory Statement Bridge

section
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {E F : C} {w : ℝ}

theorem h₀_nonneg {C : Type} [Numbers C] (E : C) (w) : 0 ≤ h₀ E w := integral_nonneg fun _ => le_max_right ..
theorem h₁_nonneg {C : Type} [Numbers C] (E : C) (w) : 0 ≤ h₁ E w := integral_nonneg fun _ => le_max_right ..

theorem h₀_le_iff (h : IsBundle E) {m} : h₀ E w ≤ m ↔ Near E (-w) m := by simp [near_iff h, h₀]

theorem h₁_eq (h : IsBundle E) (w) : h₁ E w = h₀ E w - w * rank E - degree E := by
  have := slopes_finite h
  have i := integrable_sub h (-w)
  have e : h₁ E w = ∫ s, max (s - -w) 0 - (s - -w) ∂Statement.slopes E := integral_congr_ae (.of_forall fun s => by dsimp; grind)
  rw [e, integral_sub i.pos_part i, integral_sub (f := fun s => s) (Rules.slopes_moment h).1 (integrable_const _), (Rules.slopes_moment h).2]
  simp [h₀, slopes_real h]; ring

theorem h₀_tensor (h : IsBundle E) (k : IsBundle F) (v w) : h₀ (E ⊗ F) (v + w) ≤ rank F * h₀ E v + rank E * h₀ F w := by
  rw [h₀_le_iff (Rules.bundle_tensor h k), neg_add]; exact .tensor h k ((h₀_le_iff h).1 le_rfl) ((h₀_le_iff k).1 le_rfl)

theorem h₁_tensor (h : IsBundle E) (k : IsBundle F) (v w) : h₁ (E ⊗ F) (v + w) ≤ rank F * h₁ E v + rank E * h₁ F w := by
  rw [h₁_eq (Rules.bundle_tensor h k), h₁_eq h, h₁_eq k, Rules.rank_tensor _ h, Rules.degree_tensor _ h]; linarith [h₀_tensor h k v w]

theorem constant_tensor (h : IsConstant E) (k : IsConstant F) : IsConstant (E ⊗ F) := by
  rw [constant_iff] at *
  exact ⟨Rules.bundle_tensor h.1 k.1, by simp [Rules.degree_tensor _ h.1, h.2.1, k.2.1], by simpa using h.2.2.tensor h.1 k.1 k.2.2⟩

end

variable (C : ℕ → Type) [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, Numbers (C n)] (ξ : ℕ → ℝ)

theorem areConstants_le : AreConstants C ≤ IsTame C ξ := fun U h => ⟨fun n => (h.1 n).1, h.2, fun ε p => ⟨0, .of_forall fun n => by
  rw [h₀, h₁, integral_eq_zero_of_ae ((h.1 n).2.mono (by simp +contextual)), integral_eq_zero_of_ae ((h.1 n).2.mono (by simp +contextual)), add_zero]
  positivity⟩⟩

variable [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)] [∀ n, Statement.Rules (C n)]

theorem bounded_tensor {E F : ∀ n, C n} (b : ∀ n, IsBundle (E n)) : (∃ r, ∀ᶠ n in hyperfilter ℕ, rank (E n) ≤ r) →
    (∃ r, ∀ᶠ n in hyperfilter ℕ, rank (F n) ≤ r) → ∃ r, ∀ᶠ n in hyperfilter ℕ, rank (E n ⊗ F n) ≤ r := fun ⟨r, h⟩ ⟨s, k⟩ =>
  ⟨r * s, (h.and k).mono fun n l => Rules.rank_tensor _ (b n) ▸ mul_le_mul_of_nonneg l.1 l.2 (Rules.rank_nonneg _) ((Rules.rank_nonneg _).trans l.2)⟩

instance : (AreConstants C).IsMonoidal where
  prop_unit := ⟨fun n => (Spectator.unit (C := C n)).const, 1, .of_forall fun n => (Spectator.unit (C := C n)).rank.le⟩
  prop_tensor _ _ h k := ⟨fun n => constant_tensor (h.1 n) (k.1 n), bounded_tensor C (fun n => (h.1 n).1) h.2 k.2⟩

instance : (IsTame C ξ).IsMonoidal where
  prop_unit := areConstants_le C ξ _ (AreConstants C).prop_unit
  prop_tensor E F h k := ⟨fun n => Rules.bundle_tensor (h.1 n) (k.1 n), bounded_tensor C h.1 h.2.1 k.2.1, fun ε p => by
    obtain ⟨⟨b, ⟨r, hr⟩, h⟩, b', ⟨s, hs⟩, k⟩ := And.intro h k
    obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (r + s)
    obtain ⟨⟨a, h⟩, a', k⟩ := And.intro (h δ q) (k δ q)
    refine ⟨a + a', ?_⟩
    filter_upwards [h, k, hr, hs] with n h k hr hs
    change h₀ (E n ⊗ F n) _ + h₁ (E n ⊗ F n) _ ≤ _
    grw [add_mul, neg_add, h₀_tensor (b n) (b' n), h₁_tensor (b n) (b' n), ← l, ← hr, ← hs]
    linarith [mul_le_mul_of_nonneg_left h (Rules.rank_nonneg (F n)), mul_le_mul_of_nonneg_left k (Rules.rank_nonneg (E n))]⟩

end GaussianFoundations.Cat
