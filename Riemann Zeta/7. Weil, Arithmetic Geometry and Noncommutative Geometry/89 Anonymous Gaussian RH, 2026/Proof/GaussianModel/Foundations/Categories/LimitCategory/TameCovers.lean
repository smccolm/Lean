-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.LimitCategory.OptimalRepresentatives
import GaussianModel.Foundations.Categories.LimitCategory.TensorProduct

noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits MonoidalCategory Statement Bridge Filter Topology
variable {ξ : ℕ → ℝ} {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {E F G K : TameSeq C ξ} {k : K ⟶ E} {f : E ⟶ F} {g : F ⟶ G}

/-- Predicate for tame covers used in `Cat.Build.Onto.comp`, `Cat.Build.Onto.pull`. -/
def Onto (f : E ⟶ F) : Prop := Slight ξ fun n => defect (f.hom n)

theorem Onto.comp (h : Onto f) (k : Onto g) : Onto (f ≫ g) := (h.add k).mono fun n w _ => defect_comp (isBundle_obj E n) (isBundle_obj F n) _ _ w

theorem Onto.of_comp (h : Onto (f ≫ g)) : Onto g := (h.add (lower F)).mono fun n w _ => defect_le (isBundle_obj E n) (isBundle_obj F n) _ _ w

theorem Onto.pull (h : Onto f) (g : G ⟶ F) : ∃ (P : _) (d : P ⟶ G) (u : _), Onto d ∧ d ≫ g = u ≫ f := by
  let S : TameSeq C ξ := ⟨_, tame_biprod E G⟩
  let s : S ⟶ F := ⟨fun n => biprod.fst ≫ f.hom n + biprod.snd ≫ g.hom n⟩
  have : Onto s := .of_comp (f := (⟨fun _ => biprod.inl⟩ : E ⟶ S)) (h.mono fun n w _ =>
    show defect (biprod.inl ≫ (biprod.fst ≫ f.hom n + biprod.snd ≫ g.hom n)) w ≤ _ by simp)
  refine ⟨⟨_, tame_sub S (fun n => ker (s.hom n)) ((this.add (lower F)).mono fun n w _ => h₁_ker (isBundle_obj S n) (isBundle_obj F n) _ w)⟩,
    ⟨fun n => (ker (s.hom n)).arrow ≫ biprod.snd⟩, ⟨fun n => -(ker (s.hom n)).arrow ≫ biprod.fst⟩,
    (h.add (lower F)).mono fun n w _ => defect_pull (isBundle_obj E n) (isBundle_obj F n) (isBundle_obj S n) biprod_zero (adds_biprod ..), term_ext fun n => ?_⟩
  have z : (ker (biprod.fst ≫ f.hom n + biprod.snd ≫ g.hom n)).arrow ≫ (biprod.fst ≫ f.hom n + biprod.snd ≫ g.hom n) = 0 :=
    elementMap_ext fun a => by rw [elementMap_comp₂, elementMap_zero]; exact mem_bot.1 (mem_preimg.1 ⟨a, rfl⟩)
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at z
  exact (eq_neg_of_add_eq_zero_right z).trans (Preadditive.neg_comp ..).symm

namespace Thin

theorem of_mono (h : ∀ n, Mono (f.hom n)) : Thin f :=
  tendsto_const_nhds.congr fun n => by rw [show ker (f.hom n) = ⊥ from ext_elems (by simp), sz_bot]

variable (h : Thin f)
include h

theorem onto (e : num E = num F) : Onto f :=
  (((upper E).add (.mul (mul_zero (2 : ℝ) ▸ h.const_mul 2))).add (.of_tendsto (g := fun n w => chi w (F.obj n) - chi w (E.obj n)) fun a => by
    simpa [e, sub_div] using (to_chi F a).sub (to_chi E a))).mono fun n w p => by
      rw [defect]; linarith [h₀_sub_le (isBundle_obj E n) (ker (f.hom n)) (neg_le_self p)]

theorem le (w) : (num E).2 + w * (num E).1 ≤ positivePartIntegral (law F) w := by
  refine ge_of_tendsto (add_zero (positivePartIntegral (law F) w) ▸ (HarderNarasimhanLattice.tendsto_integral_posPart_add (μ := law E) Moment.integrable).const_add _) ((eventually_le_atBot w).mono fun v l => ?_)
  refine (le_of_tendsto_of_tendsto' (to_chi E w) (((to_h₀ F w).add (to_h₀ E v)).add (h.const_mul (w - v))) fun n => ?_).trans (by simp [positivePartIntegral])
  grw [← sz_ker (chi _) (f.hom n), le_h₀ (isBundle_obj F n), le_h₀_sub (isBundle_obj E n) _ le_rfl, h₀_sub_le (isBundle_obj E n) _ (mul_le_mul_of_nonneg_right l (ξ n).exp_nonneg)]
  exact le_of_eq (by field_simp; ring)

theorem eventually_le {ε} (p : 0 < ε) : ∀ᶠ w in atTop, (num E).2 + w * (num E).1 ≤ (num F).2 + w * (num F).1 + ε :=
  ((lower F).lim (fun a => ((to_h₀ F a).sub (to_chi F a)).congr fun n => by rw [h₁_eq_chi (isBundle_obj F n), sub_div]) p).mono fun w _ => by linarith [h.le w]

theorem num_eq (k : Onto f) : num E = num F := by
  have t : Tendsto (fun w => (num F).2 + w * (num F).1 - ((num E).2 + w * (num E).1)) atTop (𝓝 0) :=
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by
      filter_upwards [h.eventually_le p, (Slight.mono (g' := fun n w => chi w (F.obj n) - chi w (E.obj n)) k (by simp [defect, h₀_nonneg])).lim
        (fun a => ((to_chi F a).sub (to_chi E a)).congr fun _ => (sub_div ..).symm) p] with w a b
      rw [Real.closedBall_eq_Icc]; constructor <;> linarith
  have r : 0 - 0 = (num F).1 - (num E).1 :=
    tendsto_nhds_unique ((t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub t) (tendsto_const_nhds.congr fun w => by dsimp; ring)
  have d : 0 = (num F).2 - (num E).2 := tendsto_nhds_unique t (tendsto_const_nhds.congr fun w => by linear_combination w * r)
  ext <;> linarith

theorem left (U : TameSeq C ξ) : Thin (U ◁ f) := (mul_zero (num U).1 ▸ (to_rank U).mul h).congr fun n => by
  have := Rules.left_exact (isBundle_obj U n)
  have e := ShortComplex.exact_kernel (f.hom n)
  have : Mono (U.obj n ◁ kernel.ι (f.hom n)) := (tensorLeft _).map_mono _
  rw [sz_exact rank (k := kernel.ι _) (elements_exact_of_exact e), ← Rules.rank_tensor _ (isBundle_obj U n)]
  exact (sz_exact rank (k := U.obj n ◁ kernel.ι (f.hom n)) (elements_exact_of_exact (e.map (tensorLeft (U.obj n))))).symm

end Thin

namespace Short
variable (h : Short k f)
include h

omit [∀ (n : ℕ), Rules (C n)] in
omit [(n : ℕ) → SymmetricCategory (C n)] in
omit [(n : ℕ) → MonoidalCategory (C n)] in
theorem zero : k ≫ f = 0 := term_ext fun n => (h n).1
theorem thin : Thin k := .of_mono fun n => (h n).2.mono_f
theorem onto : Onto f := (lower K).mono fun n w _ => defect_exact (isBundle_obj E n) (h n) w

theorem num_eq : num E = num K + num F :=
  Prod.ext (tendsto_nhds_unique (to_rank _) (((to_rank K).add (to_rank F)).congr fun n => (Rules.rank_add (h n).2).symm))
    (tendsto_nhds_unique (to_degree _) (((to_degree K).add (to_degree F)).congr fun n => by rw [← add_div, ← Rules.degree_add (h n).2]))

theorem left (U : TameSeq C ξ) : Short (U ◁ k) (U ◁ f) := fun n =>
  have := Rules.left_exact (isBundle_obj U n); ⟨_, (h n).2.map_of_exact (tensorLeft (U.obj n))⟩

theorem to_image (t : Thin g) : Tendsto (fun n => sz rank (subobjectImage ((f ≫ g).hom n) ⊤)) (hyperfilter ℕ) (𝓝 (num F).1) :=
  (sub_zero (num F).1 ▸ (to_rank F).sub t).congr fun n => by
    have : Epi (f.hom n) := (h n).2.epi_g
    rw [img_top, image_eq (g := (f ≫ g).hom n) (f.hom n) rfl, ← img_top]; linarith [sz_ker rank (g.hom n)]

theorem kernel (t : Thin g) {S} (s : S ⟶ E) (z : s ≫ f ≫ g = 0) : ∃ (P : _) (d : P ⟶ S) (u : _), Onto d ∧ d ≫ s = u ≫ k := by
  obtain ⟨P, I, d, e, m, a, b, c⟩ := factor (s ≫ f)
  have z' : d ≫ s ≫ f = 0 := by simp [← c, reassoc_of% a.zero]
  have : (num I).1 = 0 := tendsto_nhds_unique (c ▸ a.to_image b) (squeeze_zero (fun _ => Rules.rank_nonneg _) (fun n => rank_mono (by
    rw [img_le_iff, preimg_preimg, show (s ≫ f).hom n ≫ g.hom n = 0 from congr($((Category.assoc ..).trans z).hom n)]; simp [le_iff_elems, -top_le_iff])) t)
  choose u e using fun n => let ⟨_, _, h⟩ := isShortExact_iff.1 (h n); exists_factor (k.hom n) (d.hom n ≫ s.hom n) fun x => (h _).1 (by
    rw [← elementMap_comp₂, Category.assoc, show d.hom n ≫ s.hom n ≫ f.hom n = 0 from congr($(z').hom n), elementMap_zero])
  exact ⟨P, d, ⟨u⟩, a.thin.onto (by simp [a.num_eq, num_eq_zero I this]), term_ext fun n => (e n).symm⟩

end Short

instance : CoverKernelCategory (TameSeq C ξ) where
  Cover := Onto
  cover_id _ := (Thin.of_mono fun _ => inferInstanceAs (Mono (𝟙 _))).onto rfl
  cover_comp := .comp
  cover_pull g h := h.pull g
  exists_kernel f := by obtain ⟨K, I, k, e, m, h, t, rfl⟩ := factor f; exact ⟨K, k, by simp [reassoc_of% h.zero], h.kernel t⟩

instance : Flat (TameSeq C ξ) where
  cover U _ _ f c := by
    obtain ⟨K, I, k, e, m, h, t, rfl⟩ := factor f
    exact whiskerLeft_comp U e m ▸ (h.left U).onto.comp ((t.left U).onto (by rw [num_tensor, num_tensor, t.num_eq (.of_comp c)]))
  kernel U _ _ f := by
    obtain ⟨K, I, k, e, m, h, t, rfl⟩ := factor f
    exact ⟨K, k, by simp [reassoc_of% h.zero], fun s z => (h.left U).kernel (t.left U) s (by rwa [← whiskerLeft_comp])⟩
  iso e := Onto.of_comp (f := e.inv) (by rw [e.inv_hom_id]; exact CoverKernelCategory.cover_id (T := TameSeq C ξ) _)

end GaussianFoundations.Cat.Build
