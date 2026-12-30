-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.TensorSubobjectAxioms

noncomputable section
namespace GaussianFoundations
open Set Function Filter Topology Equiv
variable {α β : Type*} {S T A : Set Site} {g h : Perm Site}

namespace Site

theorem exists_new (α : Type*) [Countable α] (hA : A.Countable) : ∃ u : α → Site, Injective u ∧ ∀ a, u a ∉ A := by
  have : Aᶜ.Infinite := fun h => not_countable_univ (α := Site) (by simpa using hA.union h.countable)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
  exact ⟨fun a => this.natEmbedding _ (f a), Subtype.val_injective.comp ((Embedding.injective _).comp hf),
    fun a => (this.natEmbedding _ (f a)).2⟩

theorem exists_extend (hS : S.Countable) {f : Site → Site} (hf : InjOn f S) : ∃ g : Perm Site, ∀ s ∈ S, g s = f s := by
  obtain ⟨g, hg⟩ := Cardinal.extend_function_of_lt ⟨_, hf.injective⟩ (hS.le_aleph0.trans_lt Cardinal.aleph0_lt_mk) ⟨.refl _⟩
  exact ⟨g, fun s h => hg ⟨s, h⟩⟩

theorem exists_perm [Countable α] {u v : α → Site} (h : ∀ a b, u a = u b ↔ v a = v b) : ∃ g : Perm Site, ∀ a, g (u a) = v a := by
  have e a : extend u v id (u a) = v a := FactorsThrough.extend_apply (fun a b => (h a b).1) _ _
  obtain ⟨g, hg⟩ := exists_extend (countable_range u) (f := extend u v id) (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; simp [e, h])
  exact ⟨g, fun a => (hg _ ⟨a, rfl⟩).trans (e a)⟩

theorem exists_glue [Countable α] {T : α → Set Site} (hT : ∀ a, (T a).Countable) (g : α → Perm Site)
    (hd : Pairwise fun a b => Disjoint (T a) (T b)) (hg : Pairwise fun a b => Disjoint (g a '' T a) (g b '' T b)) :
    ∃ k : Perm Site, ∀ a, ∀ s ∈ T a, k s = g a s := by
  have := fun a => (hT a).to_subtype
  obtain ⟨k, hk⟩ := exists_perm (u := fun p : Σ a, T a => p.2) (v := fun p => g p.1 p.2) fun ⟨a, s⟩ ⟨b, t⟩ => by
    obtain rfl | n := eq_or_ne a b
    · simp
    · exact iff_of_false ((hd n).ne_of_mem s.2 t.2) ((hg n).ne_of_mem ⟨s, s.2, rfl⟩ ⟨t, t.2, rfl⟩)
  exact ⟨k, fun a s h => hk ⟨a, s, h⟩⟩

theorem exists_glue₂ (hS : S.Countable) (hT : T.Countable) (g h : Perm Site) (hd : Disjoint S T) (hg : Disjoint (g '' S) (h '' T)) :
    ∃ k : Perm Site, (∀ s ∈ S, k s = g s) ∧ ∀ s ∈ T, k s = h s := by
  obtain ⟨k, hk⟩ := exists_glue (T := fun b => cond b S T) (by simp [*]) (fun b => cond b g h)
    (by simp [Pairwise, hd, hd.symm]) (by simp [Pairwise, hg, hg.symm])
  exact ⟨k, hk true, hk false⟩

theorem image_of_fix (hg : ∀ s ∈ S, g s = s) : g '' S = S := EqOn.image_eq_self hg

/-- Construction for supports used in `Site.exists_large`, `Site.eventually_subset`. -/
def large : Filter (Set Site) := .ofCountableInter {p | ∃ A : Set Site, A.Countable ∧ ∀ S, A ⊆ S → S.Countable → S ∈ p}
  (fun F hF h => by
    choose! A hA e using h
    exact ⟨⋃ p ∈ F, A (a := p), hF.biUnion hA, fun S hS c p hp => e hp S (iUnion₂_subset_iff.1 hS p hp) c⟩)
  fun _ _ ⟨A, hA, e⟩ h => ⟨A, hA, fun S hS c => h (e S hS c)⟩

instance : CountableInterFilter large := countableInter_ofCountableInter ..

theorem eventually_subset (hA : A.Countable) : ∀ᶠ S in large, A ⊆ S := ⟨A, hA, fun _ h _ => h⟩

theorem exists_large {p : Set Site → Prop} (h : ∀ᶠ S in large, p S) : ∃ S : Set Site, S.Countable ∧ p S :=
  let ⟨A, hA, e⟩ := h; ⟨A, hA, e A le_rfl hA⟩

end Site

/-- Conditions for supports with fields `fix`, `disjoint`, `pairwise`. See `Copies.comp`. -/
structure Copies (S T : Set Site) (g : α → Perm Site) : Prop where
  fix (a) : ∀ s ∈ S, g a s = s
  disjoint : Disjoint S T
  pairwise : Pairwise fun a b => Disjoint (g a '' T) (g b '' T)

theorem Copies.shared {g : α → Perm Site} (c : Copies S T g) (a) : Disjoint S (g a '' T) := by
  simpa only [Site.image_of_fix (c.fix a)] using (disjoint_image_iff (g a).injective).2 c.disjoint

theorem Copies.comp {g : α → Perm Site} (c : Copies S T g) {e : β → α} (he : Injective e) : Copies S T fun b => g (e b) :=
  ⟨fun _ => c.fix _, c.disjoint, c.pairwise.comp_of_injective he⟩

theorem Copies.mono {g : α → Perm Site} (c : Copies S T g) {S' T'} (hS : S' ⊆ S) (hT : T' ⊆ T) : Copies S' T' g :=
  ⟨fun a s h => c.fix a s (hS h), c.disjoint.mono hS hT, fun _ _ n => (c.pairwise n).mono (image_mono hT) (image_mono hT)⟩

theorem exists_copies (α : Type*) [Countable α] (hS : S.Countable) (hT : T.Countable) (hA : A.Countable) (hd : Disjoint S T) :
    ∃ g : α → Perm Site, Copies S T g ∧ ∀ a, Disjoint A (g a '' T) := by
  have := hS.to_subtype
  have := hT.to_subtype
  obtain ⟨u, hu, new⟩ := Site.exists_new (α × T) (hS.union hA)
  have ne (s : S) p : s.1 ≠ u p := fun h => new p (.inl (h ▸ s.2))
  have ne' (s : S) (t : T) : s.1 ≠ t := hd.ne_of_mem s.2 t.2
  choose g hg using fun a => Site.exists_perm (α := S ⊕ T) (u := Sum.elim (↑) (↑)) (v := Sum.elim (↑) fun t => u (a, t)) (by
    rintro (s | s) (t | t) <;> simp [ne, ne', (ne _ _).symm, (ne' _ _).symm, hu.eq_iff, Subtype.ext_iff])
  have e a s (h : s ∈ T) : g a s = u (a, ⟨s, h⟩) := hg a (.inr ⟨s, h⟩)
  refine ⟨g, ⟨fun a s h => hg a (.inl ⟨s, h⟩), hd, fun a b n => ?_⟩, fun a => disjoint_right.2 ?_⟩
  · exact disjoint_image_image fun s hs t ht => by simp [e, hs, ht, hu.eq_iff, n]
  · rintro _ ⟨s, hs, rfl⟩ h; exact new _ (.inr (e a s hs ▸ h))

theorem exists_copy (hS : S.Countable) (hT : T.Countable) (hA : A.Countable) (hd : Disjoint S T) :
    ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ Disjoint A (g '' T) :=
  let ⟨g, c, h⟩ := exists_copies Unit hS hT hA hd; ⟨g (), c.fix _, h _⟩

theorem Site.exists_disjoint (hT : T.Countable) (hA : A.Countable) : ∃ g : Perm Site, Disjoint A (g '' T) :=
  (exists_copy countable_empty hT hA (by simp)).imp fun _ => And.right

theorem Copies.exists_conj [Countable α] {g g' : α → Perm Site} (c : Copies S T g) (c' : Copies S T g') (hS : S.Countable)
    (hT : T.Countable) : ∃ k : Perm Site, (∀ s ∈ S, k s = s) ∧ ∀ a, ∀ s ∈ S ∪ T, k (g a s) = g' a s := by
  have d {g : α → Perm Site} (c : Copies S T g) : Pairwise fun a b : Option α => Disjoint (a.elim S (g · '' T)) (b.elim S (g · '' T)) := by
    rintro (_ | a) (_ | b) n
    exacts [(n rfl).elim, c.shared b, (c.shared a).symm, c.pairwise (by simpa using n)]
  obtain ⟨k, hk⟩ := Site.exists_glue (by rintro (_ | a); exacts [hS, hT.image _]) (fun a => a.elim 1 fun a => g' a * (g a)⁻¹) (d c) (by
    intro a b n; convert d c' n using 1 <;> [cases a; cases b] <;> simp [image_image])
  refine ⟨k, hk none, fun a s h => h.elim (fun h => ?_) fun h => by simpa using hk (some a) _ ⟨s, h, rfl⟩⟩
  rw [c.fix a s h, c'.fix a s h]; exact hk none s h

variable {L : Lin} [Sited L] {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι}

@[simp] theorem perm_inv_perm (g : Perm Site) (X : L.Sub ι) : perm g⁻¹ (perm g X) = X := by simp [← perm_mul]
@[simp] theorem perm_perm_inv (g : Perm Site) (X : L.Sub ι) : perm g (perm g⁻¹ X) = X := by simp [← perm_mul]
@[simp] theorem perm_tens (g : Perm Site) (X : L.Sub ι) (Y : L.Sub κ) : perm g (X.tens Y) = (perm g X).tens (perm g Y) := by
  simp [Lin.Sub.tens]

namespace On

theorem mono (hX : On S X) (h : S ⊆ T) : On T X := let ⟨A, hA, e⟩ := hX; ⟨A, hA.trans h, e⟩
theorem inl (hX : On S X) : On (S ∪ T) X := mono hX subset_union_left
theorem inr (hX : On T X) : On (S ∪ T) X := mono hX subset_union_right
theorem compl (hX : On T X) (h : Disjoint S T) : On Sᶜ X := mono hX h.subset_compl_left

theorem fixed (hX : On S X) (hg : ∀ s ∈ S, g s = s) : perm g X = X := let ⟨_, hA, _, e⟩ := hX; e g fun s h => hg s (hA h)

theorem congr (hX : On S X) (e : ∀ s ∈ S, g s = h s) : perm g X = perm h X := by
  simpa [perm_mul] using congrArg (perm h ·) (fixed hX (g := h⁻¹ * g) fun s hs => by simp [e s hs])

theorem image (hX : On S X) (g : Perm Site) : On (g '' S) (perm g X) := by
  obtain ⟨A, hA, c, e⟩ := hX
  refine ⟨g '' A, image_mono hA, c.image _, fun k hk => ?_⟩
  rw [← perm_mul]; exact congr (S := A) ⟨A, le_rfl, c, e⟩ fun s hs => hk _ ⟨s, hs, rfl⟩

theorem copy (hX : On (S ∪ T) X) (hg : ∀ s ∈ S, g s = s) : On (S ∪ g '' T) (perm g X) := by
  simpa only [image_union, Site.image_of_fix hg] using image hX g

theorem exists_countable (hX : On S X) : ∃ T ⊆ S, T.Countable ∧ On T X := let ⟨A, hA, c, e⟩ := hX; ⟨A, hA, c, A, le_rfl, c, e⟩

theorem exists_countable_family [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (hX : ∀ a, On S (X a)) :
    ∃ T ⊆ S, T.Countable ∧ ∀ a, On T (X a) := by
  choose T hT c h using fun a => exists_countable (hX a)
  exact ⟨⋃ a, T a, iUnion_subset hT, countable_iUnion c, fun a => mono (h a) (subset_iUnion T a)⟩

theorem inter (hS : On S X) (hT : On T X) : On (S ∩ T) X := by
  obtain ⟨A, hA, cA, oA⟩ := exists_countable hS
  obtain ⟨B, hB, cB, oB⟩ := exists_countable hT
  refine ⟨A ∩ B, inter_subset_inter hA hB, cA.mono inter_subset_left, fun g hg => ?_⟩
  have cD : (B \ A).Countable := cB.mono fun _ h => h.1
  obtain ⟨h, fix, d⟩ := exists_copy cA cD (cA.union (cA.image g)) disjoint_sdiff_right
  rw [disjoint_union_left] at d
  obtain ⟨k, k1, k2⟩ := Site.exists_glue₂ cA (cD.image h) g 1 d.1 (by simpa using d.2)
  rw [← congr oA k1]
  refine fixed (fixed oA fix ▸ image oB h) ?_
  rintro _ ⟨s, hs, rfl⟩
  by_cases m : s ∈ A
  · rw [fix s m, k1 s m, hg s ⟨m, hs⟩]
  · exact k2 _ ⟨s, ⟨hs, m⟩, rfl⟩

theorem of_copy (hX : On (S ∪ T) X) (hg : ∀ s ∈ S, g s = s) (hd : Disjoint T (g '' T)) (e : perm g X = X) : On S X := by
  have := inter hX (e ▸ copy hX hg)
  rwa [← union_inter_distrib_left, hd.inter_eq, union_empty] at this

theorem of_copies (hX : On (S ∪ T) X) (hg : ∀ s ∈ S, g s = s) (hh : ∀ s ∈ S, h s = s) (hd : Disjoint (g '' T) (h '' T))
    (e : perm g X = perm h X) : On S X := by
  have := inter (copy hX hg) (e ▸ copy hX hh)
  rw [← union_inter_distrib_left, hd.inter_eq, union_empty] at this
  rwa [(perm g).eq_iff.1 (fixed this hg)] at this

theorem closed (S : Set Site) : (On (L := L) S).Closed := fun ι _ => IsSeqClosed.isClosed fun X Y hX lim => by
  obtain ⟨T, hT, c, h⟩ := exists_countable_family (X := X) hX
  refine ⟨T, hT, c, fun g hg => tendsto_nhds_unique (((perm g).continuous.tendsto _).comp lim) ?_⟩
  simpa only [comp_def, fixed (h _) hg] using lim

theorem of_tendsto {l : Filter α} [l.NeBot] {X : α → L.Sub ι} (lim : Tendsto X l (𝓝 Y)) (hX : ∀ᶠ a in l, On S (X a)) : On S Y :=
  (closed S ι).mem_of_tendsto lim hX

theorem of_tendsto_disjoint {X : ℕ → L.Sub ι} {T : ℕ → Set Site} (lim : Tendsto X atTop (𝓝 Y)) (hX : ∀ n, On (S ∪ T n) (X n))
    (hd : Pairwise fun m n => Disjoint (T m) (T n)) : On S Y := by
  have o r : On (S ∪ ⋃ n, T (2 * n + r)) Y :=
    of_tendsto (lim.comp (tendsto_atTop_mono (fun n => show n ≤ 2 * n + r by omega) tendsto_id)) <|
      .of_forall fun n => mono (hX _) (union_subset_union_right _ (subset_iUnion (fun n => T (2 * n + r)) n))
  have d : Disjoint (⋃ n, T (2 * n + 0)) (⋃ n, T (2 * n + 1)) :=
    disjoint_iUnion_left.2 fun m => disjoint_iUnion_right.2 fun n => hd (by omega)
  simpa only [← union_inter_distrib_left, d.inter_eq, union_empty] using inter (o 0) (o 1)

end On

theorem on_iff (hS : S.Countable) : On S X ↔ ∀ g : Perm Site, (∀ s ∈ S, g s = s) → perm g X = X :=
  ⟨fun h _ => On.fixed h, fun h => ⟨S, le_rfl, hS, h⟩⟩

@[simp] theorem on_image_perm : On (g '' S) (perm g X) ↔ On S X :=
  ⟨fun h => by simpa [image_image] using On.image h g⁻¹, fun h => On.image h g⟩

theorem on_perm : On S (perm g X) ↔ On (g ⁻¹' S) X := by rw [← on_image_perm (g := g) (X := X), g.image_preimage]

theorem exists_on (X : L.Sub ι) : ∃ S : Set Site, S.Countable ∧ On S X :=
  let ⟨S, c, h⟩ := Sited.exists_fixed X; ⟨S, c, S, le_rfl, c, h⟩

@[simp] theorem on_univ (X : L.Sub ι) : On univ X := let ⟨_, _, h⟩ := exists_on X; On.mono h (subset_univ _)

theorem eventually_on (X : L.Sub ι) : ∀ᶠ S in Site.large, On S X := let ⟨A, c, h⟩ := exists_on X; ⟨A, c, fun _ l _ => On.mono h l⟩

theorem exists_on_family [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) :
    ∃ S : Set Site, S.Countable ∧ ∀ a, On S (X a) := Site.exists_large (eventually_countable_forall.2 fun _ => eventually_on _)

theorem exists_on_union (S : Set Site) (X : L.Sub ι) : ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ On (S ∪ T) X :=
  let ⟨A, c, h⟩ := exists_on X; ⟨A \ S, c.mono fun _ h => h.1, disjoint_sdiff_right, On.mono h (by simp)⟩

theorem exists_on_of_separable {F : Set (L.Sub ι)} (hF : TopologicalSpace.IsSeparable F) :
    ∃ S : Set Site, S.Countable ∧ ∀ X ∈ F, On S X := by
  obtain ⟨D, c, h⟩ := hF
  obtain ⟨S, c, o⟩ := Site.exists_large ((eventually_countable_ball c).2 fun X _ => eventually_on X)
  exact ⟨S, c, fun X hX => closure_minimal o (On.closed S ι) (h hX)⟩

theorem exists_on_of_continuous [TopologicalSpace α] [TopologicalSpace.SeparableSpace α] {X : α → L.Sub ι} (hX : Continuous X) :
    ∃ S : Set Site, S.Countable ∧ ∀ a, On S (X a) := by
  simpa only [forall_mem_range] using exists_on_of_separable (TopologicalSpace.isSeparable_range hX)

theorem exists_on_compl (hA : A.Countable) (X : L.Sub ι) : ∃ g : Perm Site, On Aᶜ (perm g X) :=
  let ⟨_, c, h⟩ := exists_on X; (Site.exists_disjoint c hA).imp fun g => On.compl (On.image h g)

theorem Copies.exists_perm [Countable α] {g g' : α → Perm Site} (c : Copies S T g) (c' : Copies S T g') (hS : S.Countable)
    (hT : T.Countable) : ∃ k : Perm Site, (∀ s ∈ S, k s = s) ∧ ∀ {L : Lin} [Sited L] {ι : Type} [Finite ι] (a) {X : L.Sub ι},
      On (S ∪ T) X → perm k (perm (g a) X) = perm (g' a) X :=
  let ⟨k, fix, e⟩ := c.exists_conj c' hS hT
  ⟨k, fix, fun a _ hX => by rw [← perm_mul]; exact On.congr hX (e a)⟩

end GaussianFoundations
