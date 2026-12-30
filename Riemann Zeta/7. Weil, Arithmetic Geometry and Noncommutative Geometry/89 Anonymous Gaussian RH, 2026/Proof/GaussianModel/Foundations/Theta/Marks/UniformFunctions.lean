-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Theta.Marks
open Function Equiv Finset
open scoped Classical
variable {X A B : Type} {f g : X → A}

/-- `∃ (M : Type) (e : X ≃ A × M), ∀ x, (e x).1 = f x`, as used in `Theta.Marks.Uniform.comp`, `Theta.Marks.uniform_equiv`. -/
def Uniform (f : X → A) : Prop := ∃ (M : Type) (e : X ≃ A × M), ∀ x, (e x).1 = f x

theorem uniform_equiv (e : X ≃ A) : Uniform e := ⟨Unit, e.trans (prodPUnit A).symm, fun _ => rfl⟩

theorem Uniform.comp {g : A → B} (k : Uniform g) (h : Uniform f) : Uniform fun x => g (f x) := by
  obtain ⟨⟨M, e, h⟩, N, e', k⟩ := And.intro h k
  exact ⟨N × M, (e.trans (e'.prodCongr (.refl _))).trans (prodAssoc ..), by simp [h, k]⟩

theorem uniform_restrict {j : A → B} (h : Injective j) : Uniform fun (x : B → Bool) a => x (j a) :=
  (uniform_equiv ((ofInjective j h).symm.arrowCongr (.refl Bool))).comp
    (f := fun (x : B → Bool) (a : Set.range j) => x a) ⟨_, piEquivPiSubtypeProd (· ∈ Set.range j) _, fun _ => rfl⟩

theorem Uniform.surjective [Nonempty X] (h : Uniform f) : Surjective f := fun a => by
  obtain ⟨M, e, h⟩ := h
  exact ⟨e.symm (a, (e Classical.ofNonempty).2), by simp [← h]⟩

theorem Uniform.exists_perm [Finite X] [Nonempty X] (h : Uniform f) (k : Uniform g) : ∃ σ : Perm X, ∀ x, f (σ x) = g x := by
  obtain ⟨⟨M, e, h⟩, N, e', k⟩ := And.intro h k
  have a := Nat.card_congr e; have b := Nat.card_congr e'
  rw [Nat.card_prod] at a b
  have p := (Nat.card_pos (α := X)).ne'
  have := Nat.finite_of_card_ne_zero (right_ne_zero_of_mul (a ▸ p))
  have := Nat.finite_of_card_ne_zero (right_ne_zero_of_mul (b ▸ p))
  obtain ⟨m⟩ := Finite.card_eq.1 (mul_left_cancel₀ (left_ne_zero_of_mul (a ▸ p)) (b.symm.trans a))
  exact ⟨(e'.trans ((Equiv.refl _).prodCongr m)).trans e.symm, by simp [← h, ← k]⟩

theorem Uniform.exists_register [Fintype A] [Fintype B] {f : (B → Bool) → A → Bool} (h : Uniform f) :
    ∃ (j : A ↪ B) (σ : Perm (B → Bool)), ∀ x, f (σ x) = fun a => x (j a) := by
  obtain ⟨j⟩ : Nonempty (A ↪ B) :=
    Embedding.nonempty_of_card_le (by simpa [Nat.pow_le_pow_iff_right] using Fintype.card_le_of_surjective _ h.surjective)
  exact ⟨j, h.exists_perm (uniform_restrict j.injective)⟩

theorem exists_uniform [Fintype X] [Fintype A] [AddCommGroup A] {E : Set A} (z : 0 ∈ E) (gen : AddSubmonoid.closure E = ⊤)
    (d : Fintype.card A ∣ Fintype.card X) (f : X → A)
    (h : ∀ a, #{x | f x = a} ≤ ((Fintype.card A : ℝ)⁻¹ + (Fintype.card A : ℝ)⁻¹ ^ 2) * Fintype.card X) :
    ∃ g : X → A, Uniform g ∧ ∀ x, g x - f x ∈ E := by
  obtain ⟨M, e⟩ := d
  have p : (0 : ℝ) < Fintype.card A := by positivity
  obtain ⟨g, inj, m⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective fun x (a : A × Fin M) => a.1 - f x ∈ E).1 fun S => by
    let N : Finset A := {a | ∃ x ∈ S, a - f x ∈ E}
    suffices #S ≤ #N * M from this.trans (le_trans (by simp) (card_le_card (s := N ×ˢ univ) fun a => by simp [N]))
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · simp
    have sub : S.image f ⊆ N := image_subset_iff.2 fun x h => by simpa [N] using ⟨x, h, by simpa⟩
    obtain eq | lt := sub.eq_or_ssubset
    · have k a : a + f x ∈ N := by
        induction a using AddSubmonoid.induction_of_closure_eq_top_left gen with
        | zero => simpa using sub (mem_image_of_mem f hx)
        | add_left b hb a ih =>
          obtain ⟨y, hy, e⟩ := mem_image.1 (eq ▸ ih)
          simpa [N] using ⟨y, hy, by simpa [e]⟩
      simpa [eq_univ_of_forall (s := N) fun a => by simpa using k (a - f x), e] using S.card_le_univ
    have a : (#(S.image f) : ℝ) + 1 ≤ #N := mod_cast card_lt_card lt
    have b : (#(S.image f) : ℝ) / Fintype.card A ≤ 1 := (div_le_one p).2 (mod_cast card_le_univ _)
    rify; rw [card_eq_sum_card_image f S, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ _ fun a _ => le_trans (by gcongr; simp) (h a)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((add_le_add le_rfl b).trans a) M.cast_nonneg)
    rw [e, nsmul_eq_mul]; push_cast; field_simp
  exact ⟨fun x => (g x).1, ⟨_, .ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨inj, by simp [e]⟩), fun _ => rfl⟩, m⟩

end GaussianFoundations.Theta.Marks
