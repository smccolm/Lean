-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.LimitCategory.TameCovers

noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits Statement Bridge Function

section
variable {D : Type} [SmallCategory D] [Abelian D] {K K' E M M' M'' : D} {k : K ⟶ E} {k' : K' ⟶ E} {p : E ⟶ M} {f : M' ⟶ M} {g : M ⟶ M''}

theorem exists_extension (h : IsShortExact k p) (h' : IsShortExact k' (p ≫ g)) (s : IsShortExact f g) : ∃ (u : K ⟶ K') (v : K' ⟶ M'), IsShortExact u v := by
  simp only [isShortExact_iff] at *
  obtain ⟨⟨_, _, h⟩, ⟨_, -, h'⟩, _, -, s⟩ := And.intro h (And.intro h' s)
  obtain ⟨u, rfl⟩ := exists_factor k' k fun a => (h' _).1 (by simp [h.apply_apply_eq_zero])
  obtain ⟨v, e⟩ := exists_factor f (k' ≫ p) fun a => (s _).1 (by simpa using h'.apply_apply_eq_zero a)
  have e a : el f (el v a) = el p (el k' a) := by rw [← elementMap_comp₂, e, elementMap_comp₂]
  refine ⟨u, v, mono_of_mono u k', epi_iff.2 fun b => ?_, fun a => by rw [← el_eq_zero_iff f, e, h _]; simp [(el_injective₂ k').eq_iff]⟩
  obtain ⟨a, l⟩ := elements_surjective_of_epi p (el f b)
  obtain ⟨a, rfl⟩ := (h' a).1 (by simp [l, s.apply_apply_eq_zero])
  exact ⟨a, el_injective₂ f (by rw [e, l])⟩

theorem exists_iso_of_range (k : K ⟶ E) (k' : K' ⟶ E) [Mono k] [Mono k'] (h : Set.range (el k) = .range (el k')) : ∃ e : K ≅ K', e.hom ≫ k' = k := by
  obtain ⟨⟨u, e⟩, v, e'⟩ := And.intro (exists_factor k' k fun a => h.le ⟨a, rfl⟩) (exists_factor k k' fun a => h.ge ⟨a, rfl⟩)
  exact ⟨⟨u, v, by simp [← cancel_mono k, e, e'], by simp [← cancel_mono k', e, e']⟩, e⟩

end

variable {ξ : ℕ → ℝ} {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {E F G K K' : TameSeq C ξ} {k : K ⟶ E} {f : E ⟶ F} {M N Q : Formal (TameSeq C ξ)}

theorem Onto.epi (h : Onto f) : Epi (free.map f) := CoverKernelCategory.Cover.epi h

theorem Onto.of_epi (h : Epi (free.map f)) : Onto f := by
  obtain ⟨_, c, u, h, e⟩ : Within (𝟙 F) f := (within_iff (M := ⟨f⟩)).2 (by simpa using zero_of_epi_comp (free.map f) ((within_iff (M := ⟨f⟩)).1 .refl))
  exact .of_comp (f := u) (by rwa [← e, Category.comp_id])

theorem isZero_free (z : (num K).1 = 0) : IsZero (free.obj K) :=
  have := (Thin.onto (f := (0 : K ⟶ K)) (squeeze_zero (fun _ => Rules.rank_nonneg _) (fun _ => rank_le _) (z ▸ to_rank K)) rfl).epi
  .of_epi_eq_zero _ (free.map_zero K K)

theorem Thin.mono (t : Thin f) : Mono (free.map f) := by
  obtain ⟨K, I, k, e, m, h, t', rfl⟩ := factor f
  have z : (num K).1 = 0 := tendsto_nhds_unique (by simpa [h.num_eq] using (to_rank E).sub (h.to_image t'))
    (t.congr fun n => eq_sub_of_add_eq (sz_ker rank _))
  have z : free.map k = 0 := (isZero_free z).eq_of_src ..
  have e := exact_map_free (r := k) (f := e ≫ m) (by simp [reassoc_of% h.zero]) (h.kernel t')
  exact mono_iff.2 ((injective_iff_map_eq_zero _).2 fun a h => by obtain ⟨b, rfl⟩ := (e a).1 h; simp [z])

theorem Short.exact (h : Short k f) : IsShortExact (free.map k) (free.map f) := isShortExact_iff.2 ⟨h.thin.mono, h.onto.epi,
  exact_map_free h.zero fun s z => h.kernel (g := 𝟙 F) (.of_mono fun _ => inferInstanceAs (Mono (𝟙 _))) s (by simpa)⟩

theorem exists_thin (g : M ⟶ free.obj E) [Mono g] : ∃ (I : _) (m : I ⟶ E), Thin m ∧ ∃ e : free.obj I ≅ M, e.hom ≫ g = free.map m := by
  obtain ⟨S, s, p, _, l⟩ := exists_range g
  obtain ⟨K, I, k, e, m, h, t, rfl⟩ := factor s
  have := t.mono; have := h.onto.epi
  refine ⟨I, m, t, exists_iso_of_range _ _ ?_⟩
  rw [← (elements_surjective_of_epi p).range_comp, ← (elements_surjective_of_epi (free.map e)).range_comp]; simp [comp_def, ← elementMap_comp₂, l]

theorem exists_resolution (p : free.obj E ⟶ M) [Epi p] : ∃ (K : _) (k : K ⟶ E), Thin k ∧ IsShortExact (free.map k) p := by
  obtain ⟨_, g, _, h⟩ := exists_ker p
  obtain ⟨K, k, t, e, l⟩ := exists_thin g
  exact ⟨K, k, t, isShortExact_iff.2 ⟨t.mono, ‹_›, fun a => by simp [h a, ← l, (elements_surjective_of_epi e.hom).exists]⟩⟩

theorem num_zero (z : IsZero (free.obj K)) : num K = 0 := by
  obtain ⟨_, _, _, _, _, h, t, -⟩ := factor (𝟙 K)
  simpa [h.thin.num_eq (.of_epi (z.epi _)), t.num_eq (.of_epi (z.epi _))] using h.num_eq

theorem exists_graph (x : free.obj E ⟶ free.obj F) : ∃ (I : _) (b : I ⟶ F) (e : free.obj I ≅ free.obj E), num I = num E ∧ e.hom ≫ x = free.map b := by
  obtain ⟨g, a, b⟩ : ∃ g : _ ⟶ free.obj (E ⊞ F), g ≫ free.map biprod.fst = 𝟙 _ ∧ g ≫ free.map biprod.snd = x :=
    ⟨free.map biprod.inl + x ≫ free.map biprod.inr, by simp [← Functor.map_comp]⟩
  have := mono_of_mono_fac a
  obtain ⟨I, m, -, e, l⟩ := exists_thin g
  refine ⟨I, m ≫ biprod.snd, e, ?_, by simp [← l, b]⟩
  obtain ⟨K, J, k, q, j, h, t, c⟩ := factor (m ≫ biprod.fst)
  have c : free.map (q ≫ j) = e.hom := by simp [c, ← l, a]
  have := h.thin.mono
  rw [h.num_eq, num_zero (.of_mono_eq_zero (free.map k ≫ e.hom) (by rw [← c, ← Functor.map_comp, reassoc_of% h.zero]; simp)),
    zero_add, t.num_eq (.of_comp (f := q) (.of_epi (c ▸ inferInstance)))]

theorem exists_kernel (x : free.obj E ⟶ free.obj F) [Epi x] : ∃ (K : _) (y : free.obj K ⟶ _), IsShortExact y x ∧ num E = num K + num F := by
  obtain ⟨I, b, e, n, l⟩ := exists_graph x
  obtain ⟨K, J, k, q, j, h, t, rfl⟩ := factor b
  obtain ⟨_, _, s⟩ := isShortExact_iff.1 h.exact
  have := t.mono
  refine ⟨K, free.map k ≫ e.hom, isShortExact_iff.2 ⟨inferInstance, ‹_›, (elements_surjective_of_epi e.hom).forall.2 fun a => ?_⟩, ?_⟩
  · rw [← elementMap_comp₂, l]; simp [s a, (el_injective₂ e.hom).eq_iff]
  · rw [← n, h.num_eq, t.num_eq (.of_comp (f := q) (.of_epi (l ▸ inferInstance)))]

theorem num_iso (e : free.obj E ≅ free.obj F) : num E = num F := by
  obtain ⟨K, y, s, n⟩ := exists_kernel e.hom
  have : Mono y := s.2.mono_f
  rw [n, num_zero (.of_mono_eq_zero _ s.1), zero_add]

theorem num_add {x : free.obj K ⟶ free.obj E} {y : _ ⟶ free.obj F} (h : IsShortExact x y) : num E = num K + num F := by
  obtain ⟨_, _, h⟩ := isShortExact_iff.1 h
  obtain ⟨K', x', s, n⟩ := exists_kernel y
  obtain ⟨_, _, s⟩ := isShortExact_iff.1 s
  rw [n, num_iso (exists_iso_of_range x' x (Set.ext fun a => (s a).symm.trans (h a))).choose]

/-- `num M.E - num (exists_resolution M.gen).choose`, as used in `Cat.Build.nums_eq`, `Cat.Build.nums_add`. -/
def nums (M : Formal (TameSeq C ξ)) : ℝ × ℝ := num M.E - num (exists_resolution M.gen).choose

theorem nums_eq {x : free.obj K ⟶ free.obj E} {p : _ ⟶ M} (h : IsShortExact x p) : nums M = num E - num K := by
  have : Epi p := h.2.epi_g
  obtain ⟨G, q, q', _, _, e⟩ : ∃ (G : _) (q : free.obj G ⟶ _) (q' : _), Epi q ∧ Epi q' ∧ q ≫ p = q' ≫ M.gen :=
    ⟨_, Formal.gen _ ≫ pullback.fst p M.gen, Formal.gen _ ≫ pullback.snd p M.gen, inferInstance, inferInstance, by simp [pullback.condition]⟩
  obtain ⟨K', k', -, h'⟩ := exists_resolution (q ≫ p)
  have key {K E} {x : free.obj K ⟶ free.obj E} {p : _ ⟶ M} (h : IsShortExact x p) q [Epi q] (h' : IsShortExact (free.map k') (q ≫ p)) :
      num E - num K = num G - num K' := by
    obtain ⟨_, _, s, n⟩ := exists_kernel q
    obtain ⟨_, _, t⟩ := exists_extension s h' h
    rw [n, num_add t]; abel
  exact (key (exists_resolution M.gen).choose_spec.choose_spec.2 q' (e ▸ h')).trans (key h q h').symm

theorem nums_free (e : free.obj E ≅ M) : nums M = num E := by
  obtain ⟨K, k, t, s⟩ := exists_resolution e.hom
  have := t.mono
  rw [nums_eq s, num_zero (K := K) (.of_mono_eq_zero _ s.1), sub_zero]

theorem nums_add {f : M ⟶ N} {g : N ⟶ Q} (h : IsShortExact f g) : nums N = nums M + nums Q := by
  have : Epi g := h.2.epi_g
  obtain ⟨⟨_, _, -, a⟩, _, _, -, b⟩ := And.intro (exists_resolution N.gen) (exists_resolution (N.gen ≫ g))
  obtain ⟨_, _, c⟩ := exists_extension a b h
  rw [nums_eq a, nums_eq b, nums_eq c]; abel

end GaussianFoundations.Cat.Build
