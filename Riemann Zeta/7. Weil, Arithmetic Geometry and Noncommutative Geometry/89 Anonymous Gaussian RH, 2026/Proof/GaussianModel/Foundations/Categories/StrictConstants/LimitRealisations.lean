import GaussianModel.Foundations.Categories.StrictConstants.Realisation
import GaussianModel.Foundations.Categories.FirstLimit.Basic

namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ)

theorem rank_sum (U V : ConstSeq C) : rank (Λ.strict.obj (U ⊞ V)) = rank (Λ.strict.obj U) + rank (Λ.strict.obj V) :=
  Rules.rank_add ((ShortComplex.Splitting.ofHasBinaryBiproduct U V).map Λ.strict).shortExact

instance : Sorted Λ.strict where
  const := Λ.constant
  pull m g := ⟨_, Λ.isStrict_back m ⟨_, g, rfl⟩, fun _ => mem_back⟩
  enough U := by
    obtain ⟨k, l⟩ := exists_nat_gt (rank (Λ.strict.obj (U ⊞ 𝟙_ _)))
    have p := (Rules.rank_nonneg _).trans_lt l
    obtain ⟨R, r, -⟩ := Λ.exists_strict (inv_nonneg.2 p.le)
    obtain ⟨P, e, -⟩ := Λ.exists_strict (sub_nonneg.2 l.le)
    have b := ev_map_sum (κ := Fin k) Λ.strict R
    have key {X} (j : X ⟶ (U ⊞ 𝟙_ _) ⊞ P) (q) (h : j ≫ q = 𝟙 _) {Y} (i : Y ≅ X ⊗ ⨁ fun _ : Fin k => R) :
        Nonempty (Realisation Λ.strict Y (((U ⊞ 𝟙_ _) ⊞ P) ⊗ R)) := by
      have c := (Λ.constant ((U ⊞ 𝟙_ _) ⊞ P)).1
      refine ⟨Fin k, fun a => i.hom ≫ j ▷ _ ≫ _ ◁ biproduct.π _ a, ⟨Λ.constant _, ?_⟩, ?_⟩
      · rw [← adds_iso rank (Functor.LaxMonoidal.μ Λ.strict _ _), Rules.rank_tensor _ c, rank_sum, e, r, add_sub_cancel, mul_inv_cancel₀ p.ne']
      have := Rules.left_exact c
      have : IsSplitMono (j ▷ ⨁ fun _ : Fin k => R) := ⟨q ▷ _, by rw [← comp_whiskerRight, h, id_whiskerRight]⟩
      simpa only [Functor.map_comp, ← whisker_map, whisker, Category.assoc, curriedTensor_obj_map] using ev_comp_inj (Λ.strict.map i.hom) <|
        ev_comp_inj (Λ.strict.map (j ▷ _)) <| ev_comp_inj (Functor.OplaxMonoidal.δ Λ.strict _ _) <|
          inj_comp (ev_map_inj (tensorLeft (Λ.strict.obj ((U ⊞ 𝟙_ _) ⊞ P))) b.1) (Functor.LaxMonoidal.μ Λ.strict _ _)
    refine ⟨_, _, ⟨Λ.constant _, ?_⟩, key (biprod.inr ≫ biprod.inl) (biprod.fst ≫ biprod.snd) (by simp) (λ_ _).symm,
      key (biprod.inl ≫ biprod.inl) (biprod.fst ≫ biprod.fst) (by simp) (.refl _)⟩
    rw [← size_im rank b.1, (top_le_iff (a := im _)).1 fun x _ => mem_im.2 (b.2 x), size_top, r]; simp [p.ne']

end GaussianFoundations.Cat.Sorts
