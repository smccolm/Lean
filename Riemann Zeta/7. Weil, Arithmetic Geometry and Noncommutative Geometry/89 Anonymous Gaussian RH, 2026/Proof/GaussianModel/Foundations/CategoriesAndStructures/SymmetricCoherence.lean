-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.TensorProduct

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory MonoidalCategory
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] {J : Type} {U : J → C}
  {a : J} {l l' m n : List J} (A B D E : C)

omit [Abelian C] in
@[reassoc (attr := simp)] theorem sw_comp_sw : sw A B E ≫ sw B A E = 𝟙 _ := by simp [sw, ← comp_whiskerRight_assoc]

omit [Abelian C] in
@[reassoc] theorem tensorSwap_tensor_left : A ◁ sw B D E ≫ sw A D (B ⊗ E) = (α_ _ _ _).inv ≫ sw (A ⊗ B) D E ≫ D ◁ (α_ A B E).hom := by
  simp only [sw, BraidedCategory.braiding_tensor_left_hom]; monoidal

omit [Abelian C] in
@[reassoc] theorem whiskerLeft_comp_tensorSwap {D E : C} (f : D ⟶ E) : A ◁ B ◁ f ≫ sw A B E = sw A B D ≫ B ◁ A ◁ f := by
  simpa using tensorSwap_naturality (𝟙 A) (𝟙 B) f

omit [Abelian C] in
theorem tensorSwap_braid_relation : A ◁ sw B D E ≫ sw A D _ ≫ D ◁ sw A B E = sw A B _ ≫ B ◁ sw A D E ≫ sw B D _ := by
  have := tensorSwap_naturality (β_ A B).hom (𝟙 D) (𝟙 E)
  simp only [tensorHom_id, id_tensorHom, id_whiskerRight] at this
  rw [tensorSwap_tensor_left_assoc, tensorSwap_tensor_left, sw.eq_1 A B, sw.eq_1 A B]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% this, ← whiskerLeft_comp]

variable (U) in
/-- Construction for symmetric coherence used in `Bridge.word_map`, `Bridge.Join.eq`. -/
@[reducible] def word : List J → C
  | [] => 𝟙_ C
  | a :: l => U a ⊗ word l

variable (U) in
/-- Canon in the construction of symmetric coherence. See `Bridge.Canon.map`. -/
inductive Canon : ∀ l l' : List J, (word U l ⟶ word U l') → Prop
  | refl (l : List J) : Canon l l (𝟙 _)
  | cons (a : J) {l l' : List J} {f} : Canon l l' f → Canon (a :: l) (a :: l') (U a ◁ f)
  | swap (a b : J) (l : List J) : Canon (a :: b :: l) (b :: a :: l) (sw (U a) (U b) (word U l))
  | trans {l m n : List J} {f g} : Canon l m f → Canon m n g → Canon l n (f ≫ g)

omit [Abelian C] in
theorem Canon.perm {f} (h : Canon U l l' f) : l.Perm l' := by
  induction h with
  | refl => rfl
  | cons a _ h => exact h.cons a
  | swap => exact .swap ..
  | trans _ _ h k => exact h.trans k

omit [Abelian C] in
theorem Canon.isIso {f} (h : Canon U l l' f) : IsIso f := by induction h <;> infer_instance

variable (U) in
omit [Abelian C] in
theorem exists_canon (h : l.Perm l') : ∃ f, Canon U l l' f := by
  induction h with
  | nil => exact ⟨_, .refl _⟩
  | cons a _ h => exact ⟨_, h.choose_spec.cons a⟩
  | swap => exact ⟨_, .swap ..⟩
  | trans _ _ h k => exact ⟨_, h.choose_spec.trans k.choose_spec⟩

variable (U a) in
/-- Is braiding to front in the construction of symmetric coherence. See `Bridge.Canon.front`. -/
inductive IsBraidingToFront : ∀ l m : List J, (word U l ⟶ U a ⊗ word U m) → Prop
  | head (l : List J) : IsBraidingToFront (a :: l) l (𝟙 _)
  | tail (b : J) {l m : List J} {e} : IsBraidingToFront l m e → IsBraidingToFront (b :: l) (b :: m) (U b ◁ e ≫ sw (U b) (U a) (word U m))

omit [Abelian C] in
theorem Canon.front {f e} (h : Canon U l l' f) (k : IsBraidingToFront U a l' m e) :
    ∃ n e' g, IsBraidingToFront U a l n e' ∧ Canon U n m g ∧ f ≫ e = e' ≫ U a ◁ g := by
  induction h generalizing m with
  | refl => exact ⟨_, _, _, k, .refl _, by simp⟩
  | cons b h ih =>
    cases k with
    | head => exact ⟨_, _, _, .head _, h, by simp⟩
    | tail _ k =>
      obtain ⟨n, e', g, k, c, e⟩ := ih k
      exact ⟨_, _, _, k.tail b, c.cons b, by rw [← whiskerLeft_comp_assoc, e]; simp [whiskerLeft_comp_tensorSwap]⟩
  | swap x y l =>
    cases k with
    | head => exact ⟨_, _, _, (IsBraidingToFront.head _).tail x, .refl _, by simp⟩
    | tail _ k =>
      cases k with
      | head => exact ⟨_, _, _, .head _, .refl _, by simp⟩
      | tail _ k => exact ⟨_, _, _, (k.tail y).tail x, .swap .., by simp [tensorSwap_braid_relation, whiskerLeft_comp_tensorSwap_assoc]⟩
  | trans _ _ h h' =>
    obtain ⟨_, _, _, k, c', e'⟩ := h' k
    obtain ⟨_, _, _, k, c, e⟩ := h k
    exact ⟨_, _, _, k, c.trans c', by simp [e', reassoc_of% e]⟩

omit [Abelian C] in
theorem Canon.eq_id {f} (h : Canon U l l f) (d : l.Nodup) : f = 𝟙 _ := by
  induction l with
  | nil =>
    have key {l l' f} (h : Canon U l l' f) : l = [] → ∃ e : l = l', f = eqToHom (congrArg _ e) := by
      induction h with
      | trans _ _ h k => intro e; obtain ⟨rfl, rfl⟩ := h e; simpa using k e
      | _ => simp
    simpa using key h rfl
  | cons a l ih =>
    obtain ⟨n, e', g, k, c, e⟩ := h.front (.head l)
    have mem {l m e} (k : IsBraidingToFront U a l m e) : a ∈ l := by induction k <;> simp [*]
    cases k with
    | head => simpa [ih c d.of_cons] using e
    | tail _ k => exact (d.notMem (mem k)).elim

omit [Abelian C] in
theorem Canon.unique {f g} (h : Canon U l l' f) (k : Canon U l l' g) (d : l'.Nodup) : f = g := by
  obtain ⟨u, c⟩ := exists_canon U h.perm.symm
  have := c.isIso
  rw [← cancel_epi u, (c.trans h).eq_id d, (c.trans k).eq_id d]

omit [Abelian C] [SymmetricCategory C] in
theorem word_map {g : J → J} (e : ∀ a, U a = U (g a)) (l : List J) : word U l = word U (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l h => exact congrArg₂ (fun A B : C => A ⊗ B) (e a) h

omit [Abelian C] in
theorem Canon.map {g : J → J} (e : ∀ a, U a = U (g a)) {f} (h : Canon U l l' f) : ∃ f', Canon U (l.map g) (l'.map g) f' ∧ f ≍ f' := by
  have w := word_map e
  induction h with
  | refl l => exact ⟨_, .refl _, by rw [w l]⟩
  | cons a _ h => obtain ⟨f', c, h⟩ := h; exact ⟨_, c.cons (g a), by congr 1 <;> apply_assumption⟩
  | swap a b l => exact ⟨_, .swap (g a) (g b) (l.map g), by congr 1 <;> apply_assumption⟩
  | trans _ _ h k => obtain ⟨⟨_, c, h⟩, _, c', k⟩ := And.intro h k; exact ⟨_, c.trans c', heq_comp (w _) (w _) (w _) h k⟩

variable (U) in
/-- Join in the construction of symmetric coherence. See `Bridge.Join.eq`. -/
inductive Join : ∀ m l n : List J, (word U m ⊗ word U l ⟶ word U n) → Prop
  | nil (l : List J) : Join [] l l (λ_ _).hom
  | cons (a : J) {m l n : List J} {f} : Join m l n f → Join (a :: m) l (a :: n) ((α_ _ _ _).hom ≫ U a ◁ f)

omit [Abelian C] [SymmetricCategory C] in
theorem Join.eq {f} (h : Join U m l n f) : n = m ++ l := by induction h <;> simp [*]
omit [Abelian C] [SymmetricCategory C] in
theorem Join.isIso {f} (h : Join U m l n f) : IsIso f := by induction h <;> infer_instance

omit [Abelian C] [SymmetricCategory C] in
theorem Join.unique {f g} (h : Join U m l n f) (k : Join U m l n g) : f = g := by
  induction h with
  | nil => cases k; rfl
  | cons _ _ h => cases k with | cons _ k => rw [h k]

variable (U) in
omit [Abelian C] [SymmetricCategory C] in
theorem exists_join (m l : List J) : ∃ f, Join U m l (m ++ l) f := m.rec ⟨_, .nil l⟩ fun a _ ⟨_, j⟩ => ⟨_, j.cons a⟩

omit [Abelian C] [SymmetricCategory C] in
theorem join_nil (m : List J) : Join U m [] m (ρ_ _).hom := by
  induction m with
  | nil => simpa [unitors_equal] using Join.nil (U := U) []
  | cons a m h => simpa using h.cons a

omit [Abelian C] in
theorem Join.insert {f} (h : Join U m l n f) (a : J) :
    ∃ n' f' g, Join U m (a :: l) n' f' ∧ Canon U n' (a :: n) g ∧ f' ≫ g = sw _ (U a) _ ≫ U a ◁ f := by
  induction h with
  | nil l => exact ⟨_, _, _, .nil _, .refl _, by simp only [sw, word, braiding_tensorUnit_left]; monoidal⟩
  | cons b _ h =>
    obtain ⟨n', f', g, j, c, e⟩ := h
    refine ⟨_, _, _, j.cons b, (c.cons b).trans (.swap ..), ?_⟩
    rw [Category.assoc, ← whiskerLeft_comp_assoc, e]; simp [whiskerLeft_comp_tensorSwap, tensorSwap_tensor_left_assoc]

end GaussianFoundations.Bridge
