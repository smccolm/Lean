-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Subobjects

noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits Statement Bridge Function
variable {C : Type} [SmallCategory C] [Abelian C] {E F G K : C} {X Y : Subobject E}

theorem isShortExact_iff {f : K ⟶ E} {g : E ⟶ F} : IsShortExact f g ↔ Mono f ∧ Epi g ∧ Exact (el f) (el g) :=
  ⟨fun ⟨_, h⟩ => ⟨h.mono_f, h.epi_g, elements_exact_of_exact h.exact⟩, fun ⟨m, e, h⟩ => (shortComplex_exact_of_exact_el h).imp fun _ h => .mk' h m e⟩

theorem isShortExact_arrow (X : Subobject E) : IsShortExact X.arrow (cokernel.π X.arrow) :=
  isShortExact_iff.2 ⟨inferInstance, inferInstance, fun _ => cokernel_eq_zero⟩

theorem exists_factor (k : K ⟶ E) [Mono k] (f : F ⟶ E) (h : ∀ a, ∃ b, el k b = el f a) : ∃ g, g ≫ k = f :=
  ⟨_, Abelian.monoLift_comp k f (elementMap_ext fun a => by obtain ⟨b, e⟩ := h a; rw [elementMap_comp₂, ← e, ← elementMap_comp₂]; simp)⟩

/-- `preimg f ⊥`, as used in `Cat.Build.sz_ker`, `Cat.Build.h₁_ker`. -/
abbrev ker (f : E ⟶ F) := preimg f ⊥

/-- `χ X`, as used in `Cat.Build.sz_bot`, `Cat.Build.sz_top`. -/
abbrev sz (χ : C → ℝ) (X : Subobject E) := χ X

theorem img_eq_ker {f : K ⟶ E} {g : E ⟶ F} (h : Exact (el f) (el g)) : subobjectImage f ⊤ = ker g := ext_elems (by simp [h _])

theorem img_arrow (X : Subobject E) : subobjectImage X.arrow ⊤ = X := by rw [img_top]; exact ext_elems fun _ => mem_image

section
variable (χ : C → ℝ) [Adds χ] (f : E ⟶ F)

theorem sz_bot : sz χ (⊥ : Subobject E) = 0 := by simp [sz, (isQuot_coe _).size χ]
theorem sz_top : sz χ (⊤ : Subobject E) = χ E := adds_iso χ (⊤ : Subobject E).arrow

theorem sz_modular (X Y : Subobject E) : sz χ (X ⊔ Y) + sz χ (X ⊓ Y) = sz χ X + sz χ Y := by
  simpa only [sz, (isQuot_coe _).size χ, size_bot, sub_zero, ofSubobject_sup, ofSubobject_inf] using size_modular χ (auxiliaryTransform X) (auxiliaryTransform Y)

theorem sz_add (Y) : sz χ (Y ⊓ ker f) + sz χ (subobjectImage f Y) = sz χ Y := by
  refine (adds χ (k := Subobject.ofLE _ Y inf_le_left) (q := factorThruImageSubobject (Y.arrow ≫ f)) fun a => ?_).symm
  have : el f (el Y.arrow a) = 0 ↔ el Y.arrow a ∈ elems (Y ⊓ ker f) := by simp [show el Y.arrow a ∈ elems Y from ⟨a, rfl⟩]
  rw [← el_eq_zero_iff (imageSubobject (Y.arrow ≫ f)).arrow, ← elementMap_comp₂, imageSubobject_arrow_comp, elementMap_comp₂, this]
  exact exists_congr fun b => by rw [← (el_injective₂ Y.arrow).eq_iff, ← elementMap_comp₂, Subobject.ofLE_arrow]

theorem sz_ker : sz χ (ker f) + sz χ (subobjectImage f ⊤) = χ E := by rw [← sz_top χ (E := E), ← sz_add χ f ⊤, top_inf_eq]

theorem sz_img [Mono f] (Y) : sz χ (subobjectImage f Y) = sz χ Y := by rw [← sz_add χ f Y, show ker f = ⊥ from ext_elems (by simp), inf_bot_eq, sz_bot, zero_add]

theorem sz_preimg (Z) : sz χ (preimg f Z) + sz χ (subobjectImage f ⊤ ⊔ Z) = χ E + sz χ Z := by
  have := sz_add χ f (preimg f Z)
  rw [subobjectImage_preimg, inf_of_le_right (le_iff_elems.2 (by simp +contextual))] at this
  linarith [sz_ker χ f, sz_modular χ (subobjectImage f ⊤) Z]

theorem sz_exact {k : K ⟶ E} {f : E ⟶ F} [Mono k] (h : Exact (el k) (el f)) : sz χ (ker f) = χ K := by rw [← img_eq_ker h, sz_img, sz_top]

end

variable [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {v w : ℝ}

/-- `degree E + w * rank E`, as used in `Cat.Build.h₁_eq_chi`, `Cat.Build.le_h₀`. -/
def chi (w : ℝ) (E : C) := degree E + w * rank E

instance : Adds (chi (C := C) w) := ⟨fun h => by simp only [chi, Rules.rank_add h, Rules.degree_add h]; ring⟩

theorem rank_mono (l : X ≤ Y) : sz rank X ≤ sz rank Y := by simpa only [size_ofSubobject] using subobjectRank_mono (auxiliaryTransform.monotone l)

theorem rank_le (X : Subobject E) : sz rank X ≤ rank E := (rank_mono le_top).trans (sz_top _).le

theorem bundle_mono (b : IsBundle E) (k : K ⟶ E) [Mono k] : IsBundle K := bundle_of_inj b (ev_unit_inj k)

theorem bundle_ext (f : E ⟶ F) (g : E ⟶ G) (b : IsBundle F) (b' : IsBundle G) (h : ∀ a, el f a = 0 → el g a = 0 → a = 0) : IsBundle E := fun Y z => by
  have k {F} (f : E ⟶ F) (b : IsBundle F) := le_iff_elems.1 <| img_le_iff.1
    (b (subobjectImage f Y) (le_antisymm (by linarith [sz_add rank f Y, Rules.rank_nonneg (↑(Y ⊓ ker f) : C)]) (Rules.rank_nonneg _))).le
  exact le_bot_iff.1 (le_iff_elems.2 fun a m => mem_bot.2 (h a (by simpa using k f b a m) (by simpa using k g b' a m)))

theorem subbundle_ker (b : IsBundle F) (f : E ⟶ F) : IsSubbundle (ker f) := by
  obtain ⟨z, h⟩ := shortComplex_exact_of_exact_el (f := (ker f).arrow) (g := f) fun _ => mem_bot.symm.trans mem_preimg.symm
  have := h.mono_cokernelDesc
  exact bundle_mono b (cokernel.desc _ f z)

theorem saturate (l : X ≤ Y) (b : IsSubbundle Y) : ∃ Z, X ≤ Z ∧ Z ≤ Y ∧ IsSubbundle Z ∧ sz rank Z = sz rank X ∧ sz degree X ≤ sz degree Z := by
  obtain ⟨Z, a, r, s⟩ := auxiliaryTransform.surjective.exists.1 (exists_sat (auxiliaryTransform.monotone l))
  exact ⟨Z, auxiliaryTransform.le_iff_le.1 a, auxiliaryTransform.le_iff_le.1 s.le, subbundle_iff.2 (s.trans (subbundle_iff.1 b)), by simpa only [size_ofSubobject] using And.intro r (dgr_le_of_le_of_rnk_le a r.le)⟩

theorem h₁_eq_chi (b : IsBundle E) (w) : h₁ E w = h₀ E w - chi w E := by rw [h₁_eq b, chi]; ring

theorem le_h₀ (b : IsBundle E) (w) (Y : Subobject E) : sz (chi w) Y ≤ h₀ E w := (Rules.slopes_max w b).2 ⟨Y, rfl⟩

theorem exists_h₀ (b : IsBundle E) (w) : ∃ Y : Subobject E, sz (chi w) Y = h₀ E w := (Rules.slopes_max w b).1

theorem le_h₀_sub (b : IsBundle E) (w) (l : Y ≤ X) : sz (chi w) Y ≤ h₀ (X : C) w := by
  have := le_h₀ (bundle_mono b X.arrow) w (preimg X.arrow Y)
  rwa [← sz_img _ X.arrow, subobjectImage_preimg, img_arrow, inf_of_le_right l] at this

theorem exists_h₀_sub (b : IsBundle E) (w) (X : Subobject E) : ∃ Y ≤ X, sz (chi w) Y = h₀ (X : C) w :=
  let ⟨Y, h⟩ := exists_h₀ (bundle_mono b X.arrow) w
  ⟨subobjectImage X.arrow Y, le_iff_elems.2 fun _ h => (mem_img.1 h).imp fun _ => And.right, (sz_img ..).trans h⟩

theorem h₀_sub_le (b : IsBundle E) (X : Subobject E) (l : v ≤ w) : h₀ (X : C) w ≤ h₀ E v + (w - v) * sz rank X := by
  obtain ⟨Y, k, e⟩ := exists_h₀_sub b w X
  have := le_h₀ b v Y
  simp only [sz, chi] at e this; nlinarith [rank_mono k]

theorem h₀_le_add (f : E ⟶ F) (g : E ⟶ G) (b : IsBundle F) (b' : IsBundle G) (h : ∀ a, el f a = 0 → el g a = 0 → a = 0) (w) : h₀ E w ≤ h₀ F w + h₀ G w := by
  obtain ⟨Y, e⟩ := exists_h₀ (bundle_ext f g b b' h) w
  have := sz_add (chi w) g (Y ⊓ ker f)
  rw [show Y ⊓ ker f ⊓ ker g = ⊥ from ext_elems (by aesop), sz_bot] at this
  linarith [sz_add (chi w) f Y, le_h₀ b w (subobjectImage f Y), le_h₀ b' w (subobjectImage g (Y ⊓ ker f))]

/-- `h₀ (ker f : C) w + chi w F - chi w E`, as used in `Cat.Build.defect_le`, `Cat.Build.defect_comp`. -/
def defect (f : E ⟶ F) (w : ℝ) := h₀ (ker f : C) w + chi w F - chi w E

theorem defect_comp (b : IsBundle E) (b' : IsBundle F) (f : E ⟶ F) (g : F ⟶ G) (w) : defect (f ≫ g) w ≤ defect f w + defect g w := by
  obtain ⟨Y, l, e⟩ := exists_h₀_sub b w (ker (f ≫ g))
  unfold defect
  linarith [sz_add (chi w) f Y, le_h₀_sub b w (inf_le_right (a := Y) (b := ker f)), le_h₀_sub b' w (img_le_iff.2 (l.trans (preimg_preimg ..).ge))]

theorem defect_le (b : IsBundle E) (b' : IsBundle F) (f : E ⟶ F) (g : F ⟶ G) (w) : defect g w ≤ defect (f ≫ g) w + h₁ F w := by
  obtain ⟨Y, l, e⟩ := exists_h₀_sub b' w (ker g)
  have := le_h₀_sub (Y := preimg f Y) (X := ker (f ≫ g)) b w (by simp_all [le_iff_elems])
  unfold defect; linarith [sz_preimg (chi w) f Y, le_h₀ b' w (subobjectImage f ⊤ ⊔ Y), h₁_eq_chi b' w]

theorem h₁_ker (b : IsBundle E) (b' : IsBundle F) (f : E ⟶ F) (w) : h₁ (ker f : C) w ≤ defect f w + h₁ F w := by
  rw [h₁_eq_chi b', h₁_eq_chi (bundle_mono b (ker f).arrow), defect]; linarith [sz_ker (chi w) f, le_h₀ b' w (subobjectImage f ⊤)]

theorem defect_pull (b : IsBundle E) (b' : IsBundle F) (bK : IsBundle K) {c : E ⟶ F} {g : G ⟶ F} {p : K ⟶ E} {q : K ⟶ G}
    (h : ∀ a, el p a = 0 → el q a = 0 → a = 0) (s : chi w K = chi w E + chi w G) : defect ((ker (p ≫ c + q ≫ g)).arrow ≫ q) w ≤ defect c w + h₁ F w := by
  have z a : el (p ≫ c + q ≫ g) (el (ker (p ≫ c + q ≫ g)).arrow a) = 0 := mem_bot.1 (mem_preimg.1 ⟨a, rfl⟩)
  have k := sz_ker (chi w) (p ≫ c + q ≫ g)
  generalize ker (p ≫ c + q ≫ g) = P at *
  obtain ⟨Y, l, e⟩ := exists_h₀_sub (bundle_mono bK P.arrow) w (ker (P.arrow ≫ q))
  simp only [le_iff_elems, mem_preimg, mem_bot, elementMap_comp₂] at l
  have a := sz_add (chi w) (P.arrow ≫ p) Y
  rw [show Y ⊓ ker (P.arrow ≫ p) = ⊥ from le_bot_iff.1 (by simpa [le_iff_elems, -le_bot_iff] using fun a m e => h _ e (l a m)), sz_bot] at a
  have := le_h₀_sub (Y := subobjectImage (P.arrow ≫ p) Y) (X := ker c) b w (img_le_iff.2 (le_iff_elems.2 fun a m => by simpa [l a m] using z a))
  unfold defect; linarith [le_h₀ b' w (subobjectImage (p ≫ c + q ≫ g) ⊤), h₁_eq_chi b' w]

theorem defect_exact (b : IsBundle E) {k : K ⟶ E} {f : E ⟶ F} (h : IsShortExact k f) (w) : defect f w ≤ h₁ K w := by
  obtain ⟨_, _, h⟩ := isShortExact_iff.1 h
  obtain ⟨Y, l, e⟩ := exists_h₀_sub b w (ker f)
  have := le_h₀ (bundle_mono b k) w (preimg k Y)
  rw [← sz_img _ k, subobjectImage_preimg, img_eq_ker h, inf_of_le_right l] at this
  rw [defect, h₁_eq_chi (bundle_mono b k)]; linarith [adds (chi w) h]

theorem exists_h₀_quot (b : IsSubbundle X) (w) : ∃ Y, X ≤ Y ∧ h₀ (cokernel X.arrow) w = sz (chi w) Y - sz (chi w) X ∧
    h₁ (cokernel X.arrow) w = sz (chi w) Y - chi w E := by
  obtain ⟨Y, e⟩ := exists_h₀ b w
  have a := sz_preimg (chi w) (cokernel.π _) Y
  rw [show subobjectImage (cokernel.π X.arrow) ⊤ = ⊤ from ext_elems fun a => by simpa using elements_surjective_of_epi _ a, top_sup_eq, sz_top] at a
  refine ⟨preimg (cokernel.π _) Y, le_iff_elems.2 fun a m => by simp [cokernel_eq_zero.2 m], ?_, ?_⟩
  · linarith [adds (chi w) (isShortExact_iff.1 (isShortExact_arrow X)).2.2]
  · linarith [h₁_eq_chi b w]

end GaussianFoundations.Cat.Build
