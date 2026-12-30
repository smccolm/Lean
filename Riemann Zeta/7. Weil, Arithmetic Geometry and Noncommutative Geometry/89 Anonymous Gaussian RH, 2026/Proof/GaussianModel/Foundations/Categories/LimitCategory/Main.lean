-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.LimitCategory.RanksAndDegrees
import GaussianModel.Foundations.Statement.MainTheorems

noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits MonoidalCategory Statement Bridge Filter Topology
variable {ξ : ℕ → ℝ} {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {E F : TameSeq C ξ} {M N : Formal (TameSeq C ξ)}

instance : Numbers (Formal (TameSeq C ξ)) := ⟨fun M => (nums M).1, fun M => (nums M).2, fun M => law (Classical.epsilon fun E => Nonempty (free.obj E ≅ M))⟩

instance : Adds (rank (C := Formal (TameSeq C ξ))) := ⟨fun h => congrArg Prod.fst (nums_add ⟨_, h⟩)⟩
instance : Adds (degree (C := Formal (TameSeq C ξ))) := ⟨fun h => congrArg Prod.snd (nums_add ⟨_, h⟩)⟩

theorem rank_def : rank M = (nums M).1 := rfl
theorem degree_def : degree M = (nums M).2 := rfl

theorem rank_nonneg (M : Formal (TameSeq C ξ)) : 0 ≤ rank M := by
  obtain ⟨K, k, t, h⟩ := exists_resolution M.gen
  rw [rank_def, nums_eq h, ← add_zero (Prod.fst _)]
  exact ge_of_tendsto' (((to_rank M.E).sub (to_rank K)).add t) fun n => by linarith [sz_ker rank (k.hom n), rank_le (subobjectImage (k.hom n) ⊤)]

theorem length_pos (r : rank M = 0) (z : ¬IsZero M) : 0 < degree M := by
  obtain ⟨K, k, t, h⟩ := exists_resolution M.gen
  contrapose! z
  simp only [rank_def, degree_def, nums_eq h, Prod.fst_sub, Prod.snd_sub, sub_eq_zero, sub_nonpos] at r z
  have := (t.onto (Prod.ext r.symm (z.antisymm' (le_of_forall_pos_le_add fun ε p => by
    obtain ⟨w, l⟩ := (t.eventually_le p).exists; rw [r] at l; linarith)))).epi
  exact .of_epi_eq_zero M.gen (zero_of_epi_comp _ h.1)

theorem to_image (f : E ⟶ F) : Tendsto (fun n => sz rank (subobjectImage (f.hom n) ⊤)) (hyperfilter ℕ) (𝓝 (sz rank (subobjectImage (free.map f) ⊤))) := by
  obtain ⟨K, I, k, e, m, h, t, rfl⟩ := factor f
  have := t.mono; have := h.onto.epi
  rw [img_top (free.map _), image_eq _ (free.map_comp e m), ← img_top, sz_img, sz_top, rank_def, nums_free (.refl _)]; exact h.to_image t

theorem exists_embedding (p : free.obj E ⟶ M) [Epi p] : ∃ (Q : _) (q : E ⟶ Q) (g : _), p ≫ g = free.map q ∧ sz rank (ker g) = 0 := by
  obtain ⟨K, k, -, h⟩ := exists_resolution p
  obtain ⟨-, -, h⟩ := isShortExact_iff.1 h
  obtain ⟨Q, q, z, t⟩ := exists_quotient k
  obtain ⟨g, e⟩ := exists_desc p (free.map q) fun a e => by obtain ⟨b, rfl⟩ := (h a).1 e; simp [← elementMap_comp₂, ← Functor.map_comp, z]
  have := tendsto_nhds_unique t ((to_image k).add (to_image q))
  rw [img_eq_ker h, img_top, image_eq p e.symm, ← img_top, ← nums_free (.refl _), ← rank_def] at this
  have a := sz_ker rank p
  rw [show subobjectImage p ⊤ = ⊤ from ext_elems fun a => by simpa using elements_surjective_of_epi p a, sz_top] at a
  exact ⟨Q, q, g, e, by linarith [sz_ker rank g]⟩

theorem mono_of_ker {g : M ⟶ N} (h : ker g = ⊥) : Mono g :=
  mono_iff.2 ((injective_iff_map_eq_zero _).2 (by simpa using le_iff_elems.1 h.le))

theorem exists_free (b : IsBundle M) : ∃ E, Nonempty (free.obj E ≅ M) := by
  obtain ⟨Q, -, g, -, h⟩ := exists_embedding M.gen
  have := mono_of_ker (b _ h)
  obtain ⟨I, -, -, e, -⟩ := exists_thin g
  exact ⟨I, ⟨e⟩⟩

section
variable (e : free.obj E ≅ M)
include e

theorem bundle_free : IsBundle M := fun Y z => by
  obtain ⟨I, -, -, i, -⟩ := exists_thin (Y.arrow ≫ e.inv)
  rw [rank_def, nums_free i] at z
  exact Y.mk_arrow ▸ Subobject.mk_eq_bot_iff_zero.2 (((isZero_free z).of_iso i.symm).eq_of_src ..)

theorem isGreatest_free (w) : IsGreatest (.range fun Y : Subobject M => sz degree Y + w * sz rank Y) (positivePartIntegral (law E) w) := by
  refine ⟨?_, Set.forall_mem_range.2 fun Y => ?_⟩
  · choose Y h using fun n => exists_h₀ (isBundle_obj E n) (w * (ξ n).exp)
    let I : TameSeq C ξ := ⟨_, tame_sub E Y fun ε p => (eventually_ge_atTop w).mono fun a l => .of_forall fun n => by
      simp only [h₁_eq (bundle_mono (isBundle_obj E n) (Y n).arrow)]
      grw [h₀_sub_le (isBundle_obj E n) _ (mul_le_mul_of_nonneg_right l (ξ n).exp_nonneg), ← h]
      exact le_of_eq_of_le (by simp only [sz, chi]; ring) p.le⟩
    let m : I ⟶ E := ⟨fun n => (Y n).arrow⟩
    have := (Thin.of_mono (f := m) fun n => (Y n).arrow_mono).mono
    refine ⟨subobjectImage (free.map m ≫ e.hom) ⊤, ?_⟩
    dsimp only
    rw [sz_img, sz_img, sz_top, sz_top, rank_def, degree_def, nums_free (.refl _)]
    exact tendsto_nhds_unique (to_chi I w) ((to_h₀ E w).congr fun n => by rw [← h])
  · obtain ⟨I, m, t, i, -⟩ := exists_thin (Y.arrow ≫ e.inv)
    rw [sz, sz, rank_def, degree_def, nums_free i]; exact t.le w

theorem slopes_free : Statement.slopes M = law E := HarderNarasimhanLattice.measure_ext_of_integral_posPart_add (μ := law _) Moment.integrable Moment.integrable fun w =>
  (isGreatest_free (Classical.epsilon_spec (p := fun E => Nonempty (free.obj E ≅ M)) ⟨E, ⟨e⟩⟩).some w).unique (isGreatest_free e w)

theorem left_exact : PreservesFiniteLimits (tensorLeft M) := preservesFiniteLimits_of_natIso (F := tensorLeft (free.obj E)) ((tensoringLeft _).mapIso e)

/-- In the treatment of limit category, `productIso` denotes `(Functor.Monoidal.μIso free E F).symm ≪≫ (e ⊗ᵢ e')`. -/
def productIso (e' : free.obj F ≅ N) : free.obj (E ⊗ F) ≅ M ⊗ N := (Functor.Monoidal.μIso free E F).symm ≪≫ (e ⊗ᵢ e')

theorem nums_tensor (N) : nums (M ⊗ N) = (rank M * rank N, rank M * degree N + rank N * degree M) := by
  obtain ⟨K, k, -, h⟩ := exists_resolution N.gen
  have := left_exact e
  have a := nums_add (f := M ◁ free.map k) (g := M ◁ N.gen) ⟨_, h.2.map_of_exact (tensorLeft M)⟩
  rw [eq_sub_of_add_eq' a.symm, nums_free (productIso e (.refl _)), nums_free (productIso e (.refl _))]
  simp only [rank_def, degree_def, nums_eq h, nums_free e, num_tensor]; ext <;> dsimp <;> ring

end

instance : Statement.Rules (Formal (TameSeq C ξ)) where
  rank_nonneg := rank_nonneg
  rank_add := Adds.out
  degree_add := Adds.out
  length_pos := length_pos
  exists_torsion M := by
    obtain ⟨Q, -, g, -, h⟩ := exists_embedding M.gen
    exact ⟨ker g, h, fun Y (z : sz rank Y = 0) => img_le_iff.1 (bundle_free (.refl _) _
      ((rank_nonneg _).antisymm' (by linarith [sz_add rank g Y, rank_nonneg (Subobject.underlying.obj (Y ⊓ ker g))]))).le⟩
  right_exact _ := right_exact
  left_exact b := let ⟨_, ⟨e⟩⟩ := exists_free b; left_exact e
  bundle_unit := bundle_free (.refl (free.obj _))
  bundle_tensor b b' := let ⟨_, ⟨e⟩⟩ := exists_free b; let ⟨_, ⟨e'⟩⟩ := exists_free b'; bundle_free (productIso e e')
  rank_tensor N b := let ⟨_, ⟨e⟩⟩ := exists_free b; congrArg Prod.fst (nums_tensor e N)
  degree_tensor N b := let ⟨_, ⟨e⟩⟩ := exists_free b; congrArg Prod.snd (nums_tensor e N)
  slopes_mass b := by obtain ⟨_, ⟨e⟩⟩ := exists_free b; simp [slopes_free e, rank_def, nums_free e, num]
  slopes_moment b := by obtain ⟨_, ⟨e⟩⟩ := exists_free b; rw [slopes_free e, degree_def, nums_free e]; exact ⟨Moment.integrable, rfl⟩
  slopes_max w b := let ⟨_, ⟨e⟩⟩ := exists_free b; slopes_free e ▸ isGreatest_free e w
  slopes_tensor b b' := by
    obtain ⟨⟨_, ⟨e⟩⟩, _, ⟨e'⟩⟩ := And.intro (exists_free b) (exists_free b')
    rw [slopes_free e, slopes_free e', slopes_free (productIso e e'), law_tensor]
  exists_constant {r} p := by
    choose U c e using fun n => Rules.exists_constant (C := C n) p
    let E : TameSeq C ξ := ⟨U, areConstants_le C ξ U ⟨c, r, .of_forall fun n => (e n).le⟩⟩
    simp only [constant_iff] at c
    refine ⟨free.obj E, ⟨bundle_free (.refl _), ?_⟩, ?_⟩
    · rw [slopes_free (.refl _)]
      refine ae_zero Moment.integrable (tendsto_nhds_unique (to_degree E) (by simp [E, c])) ?_
      simpa [positivePartIntegral] using le_of_tendsto' (to_h₀ E 0) fun n => div_nonpos_of_nonpos_of_nonneg ((h₀_le_iff (c n).1).2 (by simp [c])) (ξ n).exp_nonneg
    · rw [rank_def, nums_free (.refl _)]; exact tendsto_nhds_unique (to_rank E) (by simp [E, e])

end Build

open Build CategoryTheory Limits Bridge in
theorem limitsExist : LimitsExist := fun C _ _ _ _ _ _ ξ => ⟨{
  D := Formal (TameSeq C ξ)
  lim := free
  bundle _ := bundle_free (.refl _)
  exact _ _ := Short.exact
  tendsto_rank := to_image
  tendsto_h₀ E w := by rw [h₀.eq_1 (free.obj E), slopes_free (.refl _)]; exact to_h₀ E w
  exists_iso := exists_free
  exists_epi M := ⟨_, M.gen, inferInstance⟩
  recover {F Y} b := by
    obtain ⟨Q, q, g, l, z⟩ := exists_embedding (cokernel.π Y.arrow)
    obtain ⟨K, I, k, e, m, h, t, rfl⟩ := Build.factor q
    have := mono_of_ker (b _ z); have := t.mono
    refine ⟨K, I, k, e, h, (img_eq_ker (isShortExact_iff.1 h.exact).2.2).trans (ext_elems fun a => ?_)⟩
    rw [← cokernel_eq_zero (X := Y), ← el_eq_zero_iff g, ← elementMap_comp₂, l]; simp }⟩

end GaussianFoundations.Cat
