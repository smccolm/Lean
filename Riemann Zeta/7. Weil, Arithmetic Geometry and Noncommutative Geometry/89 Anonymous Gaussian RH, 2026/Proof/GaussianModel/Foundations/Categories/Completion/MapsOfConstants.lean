-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Completion.Basic

noncomputable section
namespace GaussianFoundations.Cat.Completion
open CategoryTheory MonoidalCategory Function Statement Bridge Lin.Sub
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  {ι κ : Type} [Finite ι] [Finite κ] {X X' Y Y' : L.Sub ι} {N W W' : C} {l l' m m' : List (Letter C)}

variable (ι) in
omit [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] in
theorem exists_kernel (e : W ⟶ W') : ∃ T : SumSubobject W ι, ∀ (χ : C → ℝ) [Bridge.Adds χ] (Y), size χ (push e Y) = size χ Y - size χ (Y ⊓ T) := by
  obtain ⟨A, k, -, ex⟩ := exists_ker e
  refine ⟨(im fun _ => k).pow ι, fun χ _ Y => ?_⟩
  obtain ⟨B, f, i, rfl⟩ := exists_im Y
  obtain ⟨Q, g, j, h⟩ := exists_im (push e (im f))
  obtain ⟨q, p, c⟩ := exists_epi ⟨j, h.trans (push_im ..)⟩
  rw [← h, size_im χ j]
  refine IsQuot.size χ ⟨inf_le_left, B, f, q, i, rfl, p, fun a => ?_⟩
  rw [← j.eq_iff, map_zero, Lin.Sub.mem_inf, mem_pow, and_iff_right (ev_mem ..), funext_iff]
  refine forall_congr' fun i => ?_
  rw [ev_apply, ← elementMap_comp₂, ← c, elementMap_comp₂]; simpa [mem_im, funext_iff] using ex _

theorem size_up (n : IsConstant N) (b : IsBundle W) (Z : SumSubobject W ι) : rnk (up N Z) = rank N * rnk Z ∧ dgr (up N Z) = rank N * dgr Z := by
  simp [up, times, subobjectRank_tensor n.1 b, degree_tensor₂ n.1 b, (constant_iff.1 n).2.1]

theorem constant_tensor (n : IsConstant N) (w : IsConstant W) : IsConstant (N ⊗ W) := by
  obtain ⟨b, d, s⟩ := constant_iff.1 n
  obtain ⟨b', d', s'⟩ := constant_iff.1 w
  exact constant_iff.2 ⟨Rules.bundle_tensor b b', by simp [Rules.degree_tensor W b, d, d'], by simpa using s.tensor b b' s'⟩

variable (K : Completion C L) (u : N ⊗ word (factor C) l ⟶ word (factor C) l')

/-- Construction for maps of constants used in `Cat.Completion.behind_perm`, `Cat.Completion.behind_join`. -/
def behind : ∀ m, N ⊗ word (factor C) (m ++ l) ⟶ word (factor C) (m ++ l')
  | [] => u
  | a :: m => sw N (factor C a) _ ≫ factor C a ◁ behind m

omit [Rules C] in
theorem behind_perm (p : m.Perm m') : ∃ f f', Canon (factor C) (m ++ l) (m' ++ l) f ∧ Canon (factor C) (m ++ l') (m' ++ l') f' ∧
    N ◁ f ≫ behind u m' = behind u m ≫ f' := by
  induction p with
  | nil => exact ⟨_, _, .refl _, .refl _, by simp⟩
  | cons a _ h =>
    obtain ⟨f, f', c, c', e⟩ := h
    refine ⟨_, _, c.cons a, c'.cons a, ?_⟩
    change N ◁ factor C a ◁ f ≫ sw _ _ _ ≫ _ = (sw _ _ _ ≫ _) ≫ factor C a ◁ f'
    rw [whiskerLeft_comp_tensorSwap_assoc, ← whiskerLeft_comp, e]; simp
  | swap a b m =>
    refine ⟨_, _, .swap b a _, .swap b a _, ?_⟩
    have key (A B : C) {W W' : C} (e : N ⊗ W ⟶ W') :
        N ◁ sw B A W ≫ sw N A _ ≫ A ◁ (sw N B W ≫ B ◁ e) = (sw N B _ ≫ B ◁ (sw N A W ≫ A ◁ e)) ≫ sw B A W' := by
      simp [reassoc_of% tensorSwap_braid_relation, whiskerLeft_comp_tensorSwap]
    exact key ..
  | trans _ _ h k =>
    obtain ⟨⟨f, f', c, c', e⟩, g, g', d, d', e'⟩ := And.intro h k
    exact ⟨_, _, c.trans d, c'.trans d', by simp [e', reassoc_of% e]⟩

omit [Rules C] in
theorem behind_join (m) : ∃ f f', Join (factor C) m l (m ++ l) f ∧ Join (factor C) m l' (m ++ l') f' ∧
    N ◁ f ≫ behind u m = sw N _ _ ≫ _ ◁ u ≫ f' := by
  induction m with
  | nil =>
    have key {W W' : C} (e : N ⊗ W ⟶ W') : N ◁ (λ_ W).hom ≫ e = sw N _ _ ≫ _ ◁ e ≫ (λ_ W').hom := by simp only [sw, braiding_tensorUnit_right]; monoidal
    exact ⟨_, _, .nil l, .nil l', key u⟩
  | cons a m h =>
    obtain ⟨f, f', j, j', e⟩ := h
    have key (A : C) {Q W W' V V' : C} {f : Q ⊗ W ⟶ V} {f' : Q ⊗ W' ⟶ V'} {u v} (e : N ◁ f ≫ v = sw N _ _ ≫ _ ◁ u ≫ f') :
        N ◁ ((α_ A Q W).hom ≫ A ◁ f) ≫ sw N A _ ≫ A ◁ v = sw N _ _ ≫ _ ◁ u ≫ (α_ A Q W').hom ≫ A ◁ f' := by
      rw [whiskerLeft_comp_assoc, whiskerLeft_comp_tensorSwap_assoc, ← whiskerLeft_comp, e]
      simp only [sw, BraidedCategory.braiding_tensor_right_hom]; monoidal
    exact ⟨_, _, j.cons a, j'.cons a, key _ e⟩

/-- Predicate for maps of constants used in `Cat.Completion.Carries.map`, `Cat.Completion.Carries.sup`. -/
def Carries (m : List (Letter C)) (X Y : L.Sub ι) : Prop := ∃ h h' Z, K.φ (m ++ l) h Z = X ∧ K.φ (m ++ l') h' (push (behind u m) (up N Z)) = Y

namespace Carries
variable {K u}

theorem of_perm (p : m.Perm m') : K.Carries u m X Y → K.Carries u m' X Y := by
  rintro ⟨h, h', Z, rfl, rfl⟩
  obtain ⟨f, f', c, c', e⟩ := behind_perm u p
  exact ⟨c.perm.nodup h, c'.perm.nodup h', _, K.canon _ h Z c, by rw [up_push, push_push, e, ← push_push, K.canon _ h' _ c']⟩

theorem mono (c : K.Carries u m X Y) (h : (m' ++ l).Nodup) (h' : (m' ++ l').Nodup) (sub : m ⊆ m') : K.Carries u m' X Y := by
  obtain ⟨s, p⟩ := exists_append c.1.of_append_left sub
  replace h := (p.append_right _).symm.nodup h
  replace h' := (p.append_right _).symm.nodup h'
  refine .of_perm p ?_
  clear p
  induction s with
  | nil => exact c
  | cons a s ih =>
    obtain ⟨k, k', Z, rfl, rfl⟩ := ih h.of_cons h'.of_cons
    refine ⟨h, h', _, K.cons h k Z, .trans (congrArg (K.φ _ h' ·) ?_) (K.cons h' k' _)⟩
    exact (push_push ..).symm.trans ((congrArg _ (push_sw_up_up Z)).trans (up_push ..).symm)

theorem common {Y Y' : L.Sub κ} (c : K.Carries u m X X') (d : K.Carries u m' Y Y') : ∃ s, K.Carries u s X X' ∧ K.Carries u s Y Y' := by
  classical
  have n {l} (h : (m ++ l).Nodup) (k : (m' ++ l).Nodup) : ((m ++ m').dedup ++ l).Nodup := (List.nodup_dedup _).append h.of_append_right fun a p =>
    (List.mem_append.1 (List.mem_dedup.1 p)).elim (List.disjoint_of_nodup_append h ·) (List.disjoint_of_nodup_append k ·)
  exact ⟨_, c.mono (n c.1 d.1) (n c.2.1 d.2.1) fun _ h => by simp [h], d.mono (n c.1 d.1) (n c.2.1 d.2.1) fun _ h => by simp [h]⟩

theorem map (f : Mat ι κ) : K.Carries u m X Y → K.Carries u m (X.map f) (Y.map f) := by
  rintro ⟨h, h', Z, rfl, rfl⟩
  refine ⟨h, h', Z.map f, Hom.map_map .., ?_⟩
  rw [up_map, ← Hom.map_map]; congr 1; ext; simp [mem_push, funext (f.app_natural (el (behind u m)) _)]

theorem sup : K.Carries u m X X' → K.Carries u m Y Y' → K.Carries u m (X ⊔ Y) (X' ⊔ Y') := by
  rintro ⟨h, h', Z, rfl, rfl⟩ ⟨_, _, Z', rfl, rfl⟩
  exact ⟨h, h', Z ⊔ Z', Hom.map_sup .., by rw [← Hom.map_sup, ← push_sup, up, times_sup]; rfl⟩

theorem exc_le_rank_mul_exc_of_carries (n : IsConstant N) : K.Carries u m X X' → K.Carries u m Y Y' → exc X' Y' ≤ rank N * exc X Y := by
  rintro ⟨h, h', Z, rfl, rfl⟩ ⟨_, _, Z', rfl, rfl⟩
  obtain ⟨T, e⟩ := exists_kernel ι (behind u m)
  rw [exc, exc, ← Hom.map_sup, ← Hom.map_sup, ← push_sup, up, up, ← times_sup]
  simp only [Chart.rk_eq, e, ← up.eq_1, (size_up n (K.φ _ h).spec.bundle _).1]
  linarith [subobjectRank_mono (inf_le_inf_right T (show up N Z' ≤ up N (Z ⊔ Z') from times_mono le_rfl le_sup_right))]

theorem ht_le (n : IsConstant N) (c : K.Carries u m X Y) : Bdl Y ∧ ht Y ≤ rank N * ht X := by
  obtain ⟨h, Z, s, rfl⟩ := K.exists_sat (Y := X) (let ⟨h, _, Z, e, _⟩ := c; ⟨h, Z, e⟩)
  have d : K.Carries u m _ _ := ⟨h, c.2.1, Z, rfl, rfl⟩
  rw [le_antisymm (excess_eq_zero₂.1 ((exc_nonneg Y _).antisymm' ((c.exc_le_rank_mul_exc_of_carries n d).trans (by simp))))
    (excess_eq_zero₂.1 ((exc_nonneg _ Y).antisymm' ((d.exc_le_rank_mul_exc_of_carries n c).trans (by simp))))]
  obtain ⟨T, e⟩ := exists_kernel ι (behind u m)
  refine ⟨K.bdl .., ?_⟩
  grw [K.ht_le, e, K.ht_eq _ _ s, (size_up n (K.φ _ h).spec.bundle _).2]
  linarith [dgr_nonpos_of_isConstant (constant_tensor n (K.φ _ h).spec.const) (up N Z ⊓ T)]

theorem rename {g : Renaming C} (e : l.map g = l) (e' : l'.map g = l') :
    K.Carries u m X Y → K.Carries u (m.map g) (K.rename g X) (K.rename g Y) := by
  rintro ⟨h, h', Z, rfl, rfl⟩
  have a {l : List (Letter C)} (e : l.map g = l) (m : List (Letter C)) : (m ++ l).map g = m.map g ++ l := by rw [List.map_append, e]
  have w {l : List (Letter C)} (e : l.map g = l) (m : List (Letter C)) : word (factor C) (m ++ l) = word (factor C) (m.map g ++ l) :=
    a e m ▸ word_map (U := factor C) (g := g) (fun _ => rfl) _
  have b (m) : behind u m ≍ behind u (m.map g) := by
    have key (A : C) {W W' V V' : C} (p : W = V) (q : W' = V') {e : N ⊗ W ⟶ W'} {e' : N ⊗ V ⟶ V'} (h : e ≍ e') : sw N A W ≫ A ◁ e ≍ sw N A V ≫ A ◁ e' := by
      subst p q h; rfl
    induction m with
    | nil => rfl
    | cons a m h => exact key _ (w e m) (w e' m) h
  have key {W W' V V' : C} (p : W = V) (q : W' = V') {e : N ⊗ W ⟶ W'} {e' : N ⊗ V ⟶ V'} (h : e ≍ e') (Z : SumSubobject W ι) :
      push e' (up N (push (eqToHom p) Z)) = push (eqToHom q) (push e (up N Z)) := by subst p q h; simp
  refine ⟨a e m ▸ h.map g.injective, a e' m ▸ h'.map g.injective, push (eqToHom (w e m)) Z, ?_, ?_⟩
  · rw [rename_φ]; exact K.cast_eq (a e m).symm ..
  · rw [rename_φ, key (w e m) (w e' m) (b m)]; exact K.cast_eq (a e' m).symm ..

end Carries

theorem carries_self [Epi u] (x : K.Has m X) (h : (m ++ l).Nodup) (h' : (m ++ l').Nodup) : K.Carries u m X X := by
  obtain ⟨d, Z, rfl⟩ := x
  obtain ⟨A, z, -, rfl⟩ := exists_im Z
  obtain ⟨f, f', j, j', e⟩ := behind_join u m
  have key {l f} (j : Join (factor C) m l (m ++ l) f) (h) : K.φ (m ++ l) h (im fun i => z i ▷ _ ≫ f) = K.φ m d (im z) := by
    obtain ⟨s, g, k, e⟩ := K.join_left m l
    obtain rfl := k.eq
    exact k.unique j ▸ e h d z
  refine ⟨h, h', _, key j h, .trans ?_ (key j' h')⟩
  rw [up_im, push_im]; congr 1
  refine im_eq_im (sw N A _ ≫ A ◁ u) fun i => ?_
  have := tensorSwap_naturality_assoc (𝟙 N) (z i) (𝟙 _) (_ ◁ u ≫ f')
  simpa [e, whisker_exchange_assoc] using this

end GaussianFoundations.Cat.Completion
