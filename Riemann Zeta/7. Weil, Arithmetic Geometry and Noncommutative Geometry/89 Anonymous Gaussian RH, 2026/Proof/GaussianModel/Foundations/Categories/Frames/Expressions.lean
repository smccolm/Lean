-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Frames.WordSequences

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Filter Statement Bridge Sorts
variable {κ ν : Type} [Finite κ] [Finite ν] {Z : Flow}

section
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {U V V' W : S} (A : Z → Subobject (ι.obj W)) {X : Z → SumSubobject (ι.obj V) κ}

omit [Preadditive S] [HasFiniteBiproducts S] [ι.Additive] in
theorem Pad.apply_rep (p : Pad ι V V') (m : κ → (U ⟶ V)) (Y) :
    p (rep (fun i => ι.map (m i)) Y) = rep (fun i => ι.map ((β_ _ _).hom ≫ p.P ◁ m i ≫ p.u)) (tensorSubobject ι Y p.P) := by
  obtain ⟨E, f, -, rfl⟩ := exists_eq_image Y
  rw [cylinder_imageSubobject, rep_image, rep_image, Pad.apply_eq, up_im, push_im]; exact (im_eq_im (β_ E _).hom (by simp)).symm

/-- Predicate for expressions used in `Cat.Frames.long_expr`, `Cat.Frames.IsExpr.map`. -/
def IsExpr (X : Z → SumSubobject (ι.obj V) κ) : Prop :=
  ∃ (U : S) (m : κ → (U ⟶ V)) (Y : _), Expression ι A Y ∧ ∀ u, X u = rep (fun i => ι.map (m i)) (Y u)

namespace IsExpr
variable {A}

omit [Rules D] in
theorem const {Y : SumSubobject _ κ} : strict ι V Y → IsExpr A fun _ => Y := fun ⟨U, m, e⟩ =>
  ⟨U, m, fun _ => ⊤, .strict ⟨U, 𝟙 U, by simp⟩, fun _ => (rep_top.trans e).symm⟩

omit [HasFiniteBiproducts S] [Sorted ι] in
omit [Numbers D] [Rules D] in
theorem map (f : Mat κ ν) : IsExpr A X → IsExpr A fun u => (X u).map f := fun ⟨U, m, Y, h, e⟩ =>
  ⟨U, f.app m, Y, h, fun u => by ext; simp [e, map_app]⟩

omit [Preadditive S] [HasFiniteBiproducts S] [ι.Additive] in
theorem pad (p : Pad ι V V') : IsExpr A X → IsExpr A fun u => p (X u) := fun ⟨_, m, _, h, e⟩ =>
  ⟨_, _, _, h.cyl p.P, fun u => (congrArg (p ·) (e u)).trans (p.apply_rep m _)⟩

omit [Numbers D] [Rules D] [Sorted ι] in
theorem back (n : κ → (U ⟶ V)) : IsExpr A X → Expression ι A fun u => back (fun i => ι.map (n i)) (X u) := fun ⟨_, m, _, h, e⟩ => by
  convert (h.img (strictMap (biproduct.lift m))).preimg (strictMap (biproduct.lift n))
  exact ext_elems fun a => by simp only [mem_back, e, mem_rep, mem_preimg, mem_img, ← (ev_map_sum ι V).1.eq_iff, ← ev_comp, ← ι.map_comp, biproduct.lift_π]

omit [Numbers D] [Rules D] [Sorted ι] in
theorem fibre {X' : Z → SumSubobject (ι.obj V) ν} (f : Mat κ ν) : IsExpr A X → IsExpr A X' → IsExpr A fun u => X u ⊓ (X' u).comap f := fun ⟨U, m, _, h, e⟩ k =>
  ⟨U, m, _, h.inf (k.back (f.app m)), fun u => by ext; simp [e, map_app]; grind⟩

end IsExpr
end

variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} {Λ : LimitCategory (fun _ => C) ξ} {Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L'}
  {V : ConstSeq fun _ => C} (K : Completion C L)

theorem word_le {l t} (h k) (s : l ⊆ t) : (K.φ l h).ExtendsBySpectator (K.φ t k) :=
  let ⟨P, f, p, i, e⟩ := Bridge.Cocone.exists_move (U := factor C) (·.2.2) h k s; ⟨P, f, p, i, e _⟩

theorem long_expr (sat : K.Saturated) {s} (v : ∀ n, Spectator (V.obj n)) {A : Z → Subobject (Λ.strict.obj V)} {A' : Z → L'.Sub Unit}
    (code : ∀ z, ∃ X, Λ.SumTo (F := V.tame ξ) X (auxiliaryTransform (A z)) ∧ Ω.To (fun n => K.chart s (v n) (X n)) (A' z))
    (tr : Z → PartialRankEmbedding (Ω.constants.algebraic A') L') (const : ∀ u {κ : Type} [Finite κ] (X : L'.Sub κ), Ω.constants X → tr u X = X)
    (copy : ∀ u g z, tr u (perm g (A' z)) = perm g (A' (z * u))) {E : L'.Sub κ} (h : Ω.constants.expr A' E) :
    ∀ᶠ t : Words C in long, ∃ X, IsExpr A X ∧ ∀ u, t.chart Λ Ω K (X u) = tr u E := by
  let P := (Ω.constants.algebraic A').sep (fun E => ∀ᶠ t : Words C in long, ∃ X, IsExpr A X ∧ ∀ u, t.chart Λ Ω K (X u) = tr u E)
    (.of_forall fun _ => ⟨_, .const (Class.top _), by simp⟩)
    (fun _ _ a b h k => (h.and k).mono fun _ ⟨⟨X, h, e⟩, Y, k, e'⟩ => ⟨_, h.fibre 1 k, fun u => by
      rw [Lin.Sub.comap_one, Hom.map_inf, e, e', PHom.map_inf _ a b]⟩)
    (fun f _ a h => h.mono fun _ ⟨X, h, e⟩ => ⟨_, h.map f, fun u => by rw [Hom.map_map, e, PHom.map_map _ f a]⟩)
    fun f _ a h => h.mono fun _ ⟨X, h, e⟩ => ⟨_, .fibre f (.const (Class.top _)) h, fun u => by rw [top_inf_eq, Hom.map_comap, e, PHom.map_comap _ f a]⟩
  refine (Constants.expr_le (P := P) |>.2 ⟨fun κ _ Y y => ⟨Constants.algebraic_const y, ?_⟩, fun g z => ⟨by simp, ?_⟩⟩ h).2
  · refine (long_constants sat y).mono fun t ⟨X, l, m⟩ => ?_
    obtain ⟨X, s, e⟩ := (t.converges Λ Ω K).exists_strict (fun _ => keeps_word ..) l (.of_forall fun n => ⟨(m n).1, (m n).2.2⟩)
    exact ⟨_, .const s, fun u => e.trans (const u Y y).symm⟩
  obtain ⟨d, h⟩ := exists_converges Λ Ω (c := fun n => K.chart (g s) (v n)) fun _ => (keeps_word ..).pull _
  filter_upwards [long_subset fun n => [(g s, ⟨_, v n⟩)]] with t m
  obtain ⟨p, e⟩ := (t.converges Λ Ω K).exists_pad h <| m.mono fun n m => let ⟨P, f, p, _, e⟩ := word_le K (List.nodup_singleton _) (t n).2 m
    ⟨P, P ◁ (ρ_ _).inv ≫ f, p, inferInstance, fun X => by rw [← push_push, ← up_push]; exact e _⟩
  refine ⟨_, .pad (X := fun u => auxiliaryTransform (A (z * u))) p ⟨V, fun _ => 𝟙 V, _, .code z, fun u => ?_⟩, fun u => ?_⟩
  · simp only [rep, shf_eq_im_arrow, along_im, Λ.strict.map_id, Category.comp_id]
  obtain ⟨X, x, y⟩ := code (z * u)
  rw [e, copy]; exact (h x).unique (by simpa using Ω.to_perm g y)

end GaussianFoundations.Cat.Frames
