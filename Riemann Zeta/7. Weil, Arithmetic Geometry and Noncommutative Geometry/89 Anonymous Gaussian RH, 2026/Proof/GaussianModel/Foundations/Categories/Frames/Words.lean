-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Frames.Charts
import GaussianModel.Foundations.Categories.Completion.Basic
import GaussianModel.Foundations.Limit.Slopes

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  (K : Completion C L) {κ : Type} [Finite κ] {V : C} {N : Set Site} {l t n : List (Letter C)} {a : Letter C}

theorem keeps_word (l h) : Keeps (K.φ l h) := ⟨K.bdl l h, K.ht_eq l h, fun s t q w => eq_of_forall_ge_iff fun m => by
  rw [h₀_le_iff (bundle_quot s q), ← K.near_iff l h _ _ s t q, slopesNear_iff ⟨K.bdl .., K.bdl .., Lax.mono _ q.le⟩, neg_neg]; rfl⟩

theorem join_side {j} (k : Join (factor C) l t n j) (h h') (e : V ⟶ word _ l) (X : SumSubobject V κ) :
    K.φ n h (push (e ▷ _ ≫ j) (push (β_ _ _).hom (up _ X))) = K.φ l h' (push e X) := by
  obtain ⟨_, _, k', r⟩ := K.join_left l t
  obtain rfl := k.eq.trans k'.eq.symm
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  simp only [up_im, push_im, ← r h, k.unique k']; congr 1; exact im_eq_im (β_ _ A).hom (by simp)

omit [SymmetricCategory C] [Rules C] in
theorem join_assoc {j} (k : Join (factor C) l t n j) (q) : ∃ l' n' f g j', Join (factor C) q l l' f ∧ Join (factor C) q n n' g ∧
    Join (factor C) l' t n' j' ∧ f ▷ _ ≫ j' = (α_ _ _ _).hom ≫ _ ◁ j ≫ g := by
  induction q with
  | nil => exact ⟨_, _, _, _, _, .nil _, .nil _, k, by simp⟩
  | cons a q ih =>
    obtain ⟨_, _, f, g, j', x, y, z, e⟩ := ih
    refine ⟨_, _, _, _, _, x.cons a, y.cons a, z.cons a, .trans (b := (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫ factor C a ◁ (f ▷ _ ≫ j')) (by simp) ?_⟩
    rw [e]; simp

variable (N n) in
/-- Over in the construction of words. See `Cat.Frames.Over.on`. -/
inductive Over : Chart L (V ⊗ word (factor C) t) → Prop
  | mk {l j} (e : V ⟶ word (factor C) l) [IsIso e] [IsIso j] (h) : Join (factor C) l t n j → (∀ a ∈ l, a.1 ∉ N) → Over ((K.φ n h).pull (e ▷ _ ≫ j))

theorem over_single (h) (o : a.1 ∉ N) : Over K N (a :: t) (K.φ (a :: t) h) := by
  convert Over.mk (K := K) (N := N) (ρ_ _).inv h ((Join.nil t).cons a) (by simpa)
  exact chart_ext (by simp)

theorem single_side (h) (X : SumSubobject (factor C a) κ) : K.φ (a :: t) h (push (β_ _ _).hom (up _ X)) = K.chart a.1 a.2.2 X := by
  simpa [Completion.chart] using join_side K ((Join.nil t).cons a) h (by simp) (ρ_ _).inv X

namespace Over
variable {K} {c : Chart L (V ⊗ word (factor C) t)} (o : Over K N n c)
include o

theorem keeps : Keeps c := by obtain ⟨e, h, -, -⟩ := o; exact (keeps_word K _ h).pull _
theorem subset : t ⊆ n := by obtain ⟨e, h, j, -⟩ := o; simp [j.eq]

theorem base (d) (X : SumSubobject _ κ) : c (up V X) = K.φ t d X := by
  obtain ⟨e, h, j, -⟩ := o
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  rw [← K.join_right j h]; simp only [Chart.pull_apply, up_im, push_im]; congr 1; exact im_eq_im (e ▷ A) fun _ => whisker_exchange_assoc ..

theorem on (X : SumSubobject V κ) : On (Colimit.sites n \ N) (c (push (β_ _ _).hom (up _ X))) := by
  obtain ⟨e, h, j, k⟩ := o
  rw [Chart.pull_apply, join_side K j h (j.eq ▸ h).of_append_left]
  exact K.has_on ⟨_, _, rfl⟩ fun a m => ⟨⟨a, by simp [j.eq, m], rfl⟩, k a m⟩

theorem has {Y : L.Sub κ} (k : K.Has l Y) (s : l ⊆ n) : ∃ X, c X = Y := by
  obtain @⟨_, j, e, _, _, h, -, -⟩ := o
  obtain ⟨_, X, rfl⟩ := K.has_mono k h s
  exact ⟨push (inv (e ▷ _ ≫ j)) X, by rw [Chart.pull_apply, push_push, IsIso.inv_hom_id, push_id]⟩

theorem cons (x : a.1 ∉ N) (y : a ∉ n) : ∃ d : Chart L ((factor C a ⊗ V) ⊗ _), Over K N (a :: n) d ∧ ∀ {κ : Type} [Finite κ],
    (∀ X : SumSubobject _ κ, d (push (α_ _ _ _).inv (up _ X)) = c X) ∧
      ∀ h (X : SumSubobject _ κ), d (push ((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ _) (up V X)) = K.φ (a :: t) h X := by
  obtain ⟨e, h, j, k⟩ := o
  refine ⟨_, .mk (factor C a ◁ e) (h.cons y) (j.cons a) (List.forall_mem_cons.2 ⟨x, k⟩), fun X => ?_, fun _ X => ?_⟩
  · simp only [Chart.pull_apply, ← K.cons (h.cons y) h, up_push, push_push]; congr 2; simp
  obtain ⟨_, f, g, j', s, r⟩ := j.insert a
  obtain ⟨A, u, -, rfl⟩ := exists_im X
  rw [← K.join_right j' (s.perm.nodup_iff.2 (h.cons y)), ← K.canon (h.cons y) _ _ s]
  simp only [Chart.pull_apply, up_im, push_im, Category.assoc, r]; congr 1
  refine im_eq_im (e ▷ A) fun i => ?_
  rw [← whisker_exchange_assoc]; congr 1
  simpa [sw] using (tensorSwap_naturality_assoc e (𝟙 (factor C a)) (𝟙 (word (factor C) t)) _).symm

theorem append (q : List (Letter C)) : ∃ Q n' d, Spectator Q ∧ Over K N n' d ∧ (∀ a ∈ q, (a.1 ∈ N → a ∈ t) → a ∈ n') ∧
    ∀ {κ : Type} [Finite κ] (X : SumSubobject _ κ), d (push (α_ Q V (word (factor C) t)).inv (up Q X)) = c X := by
  classical
  have s := o.subset
  obtain ⟨e, h, j, k⟩ := o
  obtain ⟨_, n', f, g, j', x, y, z, r⟩ := join_assoc j (q.dedup.filter fun a => a.1 ∉ N ∧ a ∉ n)
  have := x.isIso; have := z.isIso
  have d : n'.Nodup := y.eq ▸ (q.nodup_dedup.filter _).append h fun _ => by simp +contextual
  refine ⟨_, n', _, spectator_word (·.2.2) _, .mk (_ ◁ e ≫ f) d z (by rw [x.eq]; grind), fun a m => by simp [y.eq, m]; grind, fun X => ?_⟩
  simp only [Chart.pull_apply, ← K.join_right y d h, up_push, push_push]; congr 2; simp [r]

end Over
end GaussianFoundations.Cat.Frames
