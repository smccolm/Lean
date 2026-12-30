-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.RanksDegreesSlopes

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] {A B E Q R S W W' : C} {ι κ : Type} [Finite ι] [Finite κ]
  {X' X : SumSubobject W ι} {Y' Y : SumSubobject W' κ}

theorem exists_im_unit (X : SumSubobject W Unit) : ∃ (A : C) (f : A ⟶ W), (im fun _ => f) = X := by
  obtain ⟨A, f, -, h⟩ := exists_im X; exact ⟨A, f (), h⟩

theorem exists_epi {f : ι → (A ⟶ W)} {g : ι → (B ⟶ W)} (h : Injective (ev f) ∧ im f = im g) : ∃ u, Epi u ∧ ∀ i, g i = u ≫ f i := by
  obtain ⟨u, rfl⟩ := exists_lift h.1 h.2.ge
  exact ⟨u, epi_iff.2 fun a => (im_le.1 h.2.le a).imp fun b e => h.1 (by simpa using e), fun _ => rfl⟩

theorem im_le_sup (p : E ⟶ A) (q : E ⟶ B) {f g} {h : ι → (E ⟶ W)} (e : ∀ i, h i = p ≫ f i + q ≫ g i) : im h ≤ im f ⊔ im g :=
  im_le.2 fun x => mem_sup.2 ⟨_, ev_mem f (el p x), _, ev_mem g (el q x), by ext; simp [e]⟩

theorem sup_im (f : ι → (A ⟶ W)) (g : ι → (B ⟶ W)) : im f ⊔ im g = im fun i => biprod.fst ≫ f i + biprod.snd ≫ g i :=
  le_antisymm (sup_le (im_le_im biprod.inl (by simp)) (im_le_im biprod.inr (by simp))) (im_le_sup _ _ fun _ => rfl)

theorem ev_map_inj (G : C ⥤ C) [G.Additive] [G.PreservesMonomorphisms] {f : ι → (A ⟶ W)} (hf : Injective (ev f)) :
    Injective (ev fun i => G.map (f i)) := by
  have := Fintype.ofFinite ι
  have : Mono (biproduct.lift f) := mono_of_ev (f := biproduct.π fun _ : ι => W) (by simpa using hf)
  have e a := map_sum (AddMonoidHom.mk' (fun u => el (G.map u) a) (by simp)) (fun i => f i ≫ biproduct.ι (fun _ => W) i) .univ
  simp only [AddMonoidHom.mk'_apply, ← biproduct.lift_eq, G.map_comp, elementMap_comp₂] at e
  exact fun a b h => el_injective₂ (G.map (biproduct.lift f)) (by simp only [funext_iff, ev_apply] at h; simp [e, h])

theorem exact_map (G : C ⥤ C) [G.Additive] [PreservesFiniteColimits G] {k : A ⟶ B} {q : B ⟶ Q} [Epi q] (h : Exact (el k) (el q)) :
    Exact (el (G.map k)) (el (G.map q)) :=
  (shortComplex_exact_of_exact_el h).elim fun _ e => elements_exact_of_exact (e.map_of_epi_of_preservesCokernel G ‹_› inferInstance)

/-- Construction for tensor product used in `Bridge.mem_box`, `Bridge.im_le_box`. -/
def box (Q : ι → SumSubobject W Unit) : SumSubobject W ι := inter fun i => (Q i).comap (.pull fun _ => i)

@[simp] theorem mem_box {Q : ι → SumSubobject W Unit} {x} : x ∈ box Q ↔ ∀ i, (fun _ => x i) ∈ Q i := by simp [box]

theorem im_le_box {Q : ι → SumSubobject W Unit} {f : ι → (A ⟶ W)} : im f ≤ box Q ↔ ∀ i, (im fun _ => f i) ≤ Q i := by
  simp only [im_le, mem_box]; exact forall_comm

theorem size_comap (χ : C → ℝ) [Adds χ] (m : Mat κ ι) (X : SumSubobject W ι) :
    size χ (X.comap m) = size χ (⊤ : SumSubobject W κ) + size χ X - size χ (map m ⊤ ⊔ X) := by
  have h := size_exact χ m (X.comap m)
  have k := size_exact χ m (⊤ : SumSubobject W κ)
  rw [map_comap_eq, inf_eq_right.2 (comap_mono m bot_le)] at h
  rw [top_inf_eq] at k; linarith [size_modular χ (map m ⊤) X]

variable [MonoidalCategory C] [SymmetricCategory C]

/-- `(α_ A B E).inv ≫ (β_ A B).hom ▷ E ≫ (α_ B A E).hom`, as used in `Bridge.tensorSwap_naturality`, `Bridge.sw_comp_sw`. -/
def sw (A B E : C) : A ⊗ B ⊗ E ⟶ B ⊗ A ⊗ E := (α_ A B E).inv ≫ (β_ A B).hom ▷ E ≫ (α_ B A E).hom

instance : IsIso (sw A B E) := by unfold sw; infer_instance

omit [Abelian C] in
@[reassoc] theorem tensorSwap_naturality (f : A ⟶ Q) (g : B ⟶ R) (h : E ⟶ S) : (f ⊗ₘ g ⊗ₘ h) ≫ sw Q R S = sw A B E ≫ (g ⊗ₘ f ⊗ₘ h) := by
  simp only [sw, Category.assoc, associator_inv_naturality_assoc, ← associator_naturality, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality, Category.id_comp, Category.comp_id]

variable [Numbers C] [Rules C]

instance instPreservesFiniteColimitsTensorLeft : PreservesFiniteColimits (tensorLeft E) := Rules.right_exact E
instance instPreservesFiniteColimitsTensorRight : PreservesFiniteColimits (tensorRight E) := preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight E)

instance instMonoidalPreadditive_gaussianModel : MonoidalPreadditive C :=
  letI (G : C ⥤ C) [PreservesFiniteColimits G] : G.Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts G; G.additive_of_preservesBinaryBiproducts
  ⟨(tensorLeft _).map_zero _ _, (tensorRight _).map_zero _ _, fun _ _ => (tensorLeft _).map_add, fun _ _ => (tensorRight _).map_add⟩

instance instEpiWhiskerLeft (u : A ⟶ B) [Epi u] : Epi (E ◁ u) := (tensorLeft E).map_epi u
instance instEpiWhiskerRight (u : A ⟶ B) [Epi u] : Epi (u ▷ E) := (tensorRight E).map_epi u
instance instEpiTensorHom (u : A ⟶ B) (v : Q ⟶ R) [Epi u] [Epi v] : Epi (u ⊗ₘ v) := by rw [MonoidalCategory.tensorHom_def]; infer_instance

/-- Construction for tensor product used in `Bridge.im_tensor`, `Bridge.bot_tensor`. -/
def tensor (X : SumSubobject W ι) (Y : SumSubobject W' κ) : SumSubobject (W ⊗ W') (ι × κ) :=
  im fun p => (exists_im X).choose_spec.choose p.1 ⊗ₘ (exists_im Y).choose_spec.choose p.2

/-- Local notation for `tensor`. -/
scoped infixl:71 " ⊠ " => tensor

theorem im_tensor (f : ι → (A ⟶ W)) (g : κ → (B ⟶ W')) : im f ⊠ im g = im fun p => f p.1 ⊗ₘ g p.2 := by
  obtain ⟨u, _, hu⟩ := exists_epi (exists_im (im f)).choose_spec.choose_spec
  obtain ⟨v, _, hv⟩ := exists_epi (exists_im (im g)).choose_spec.choose_spec
  exact (im_eq_im (u ⊗ₘ v) fun p => by rw [tensorHom_comp_tensorHom, ← hu, ← hv]).symm

@[gcongr] theorem tensor_mono (h : X' ≤ X) (k : Y' ≤ Y) : X' ⊠ Y' ≤ X ⊠ Y := by
  obtain ⟨⟨A, f, hf, rfl⟩, A', f', -, rfl⟩ := And.intro (exists_im X) (exists_im X')
  obtain ⟨⟨B, g, hg, rfl⟩, B', g', -, rfl⟩ := And.intro (exists_im Y) (exists_im Y')
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (exists_lift hf h) (exists_lift hg k)
  rw [im_tensor, im_tensor]; exact im_le_im (u ⊗ₘ v) (by simp)

@[simp] theorem bot_tensor : (⊥ : SumSubobject W ι) ⊠ Y = ⊥ := by
  obtain ⟨B, g, -, rfl⟩ := exists_im Y; rw [← im_zero (A := W), im_tensor]; simp

@[simp] theorem tensor_bot : X ⊠ (⊥ : SumSubobject W' κ) = ⊥ := by
  obtain ⟨B, g, -, rfl⟩ := exists_im X; rw [← im_zero (A := W), im_tensor]; simp

theorem IsQuot.tensor (b : IsBundle W) (b' : IsBundle W') (h : IsQuot X' X Q) (k : IsQuot Y' Y R) :
    IsQuot (X' ⊠ Y ⊔ X ⊠ Y') (X ⊠ Y) (Q ⊗ R) := by
  refine ⟨sup_le (tensor_mono h.le le_rfl) (tensor_mono le_rfl k.le), ?_⟩
  obtain ⟨⟨l, A, f, q, hf, rfl, _, hq⟩, A', f', -, rfl⟩ := And.intro h (exists_im X')
  obtain ⟨⟨l', B, g, r, hg, rfl, _, hr⟩, B', g', -, rfl⟩ := And.intro k (exists_im Y')
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (exists_lift hf l) (exists_lift hg l')
  have inj : Injective (ev fun p : ι × κ => f p.1 ⊗ₘ g p.2) := fun x y e => by
    have := Rules.left_exact b
    have := Rules.left_exact (bundle_of_inj b' hg)
    have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight B)
    refine ev_map_inj (tensorRight B) hf (funext fun i => ev_map_inj (tensorLeft W) hg (funext fun k => ?_))
    have := congrFun e (i, k)
    simp only [ev_apply, MonoidalCategory.tensorHom_def, elementMap_comp₂] at this; exact this
  have eq : Exact (el (u ▷ B)) (el (q ▷ B)) := exact_map (tensorRight B) fun a => by simp [hq, mem_im, hf.eq_iff]
  have er : Exact (el (Q ◁ v)) (el (Q ◁ r)) := exact_map (tensorLeft Q) fun a => by simp [hr, mem_im, hg.eq_iff]
  refine ⟨_, _, q ⊗ₘ r, inj, (im_tensor f g).symm, inferInstance, fun c => ?_⟩
  have e1 i k : (u ≫ f i) ⊗ₘ g k = u ▷ B ≫ (f i ⊗ₘ g k) := by simp [MonoidalCategory.tensorHom_def]
  have e2 i k : f i ⊗ₘ (v ≫ g k) = A ◁ v ≫ (f i ⊗ₘ g k) := by simp [tensorHom_def']
  rw [MonoidalCategory.tensorHom_def q, elementMap_comp₂, er, Set.mem_range, (elements_surjective_of_epi (q ▷ B')).exists]
  simp only [im_tensor, e1, e2, mem_sup, mem_im, ev_comp, exists_exists_eq_and, ← map_add, inj.eq_iff]
  rw [exists_comm]; refine exists_congr fun y => ?_
  rw [← elementMap_comp₂, ← whisker_exchange, elementMap_comp₂, eq_comm, ← sub_eq_zero, ← map_sub, eq]
  simp [eq_sub_iff_add_eq]

theorem size_tensor (b : IsBundle W) (b' : IsBundle W') (s : Sat X' X) (l' : Y' ≤ Y) :
    rnk (X ⊠ Y) - rnk (X' ⊠ Y ⊔ X ⊠ Y') = (rnk X - rnk X') * (rnk Y - rnk Y') ∧
    dgr (X ⊠ Y) - dgr (X' ⊠ Y ⊔ X ⊠ Y') = (rnk X - rnk X') * (dgr Y - dgr Y') + (rnk Y - rnk Y') * (dgr X - dgr X') := by
  obtain ⟨⟨Q, h⟩, R, k⟩ := And.intro (exists_quot s.le) (exists_quot l')
  simp only [← (h.tensor b b' k).size _, ← h.size _, ← k.size _]
  exact ⟨Rules.rank_tensor _ (h.bundle_iff.2 s), Rules.degree_tensor _ (h.bundle_iff.2 s)⟩

theorem subobjectRank_tensor (b : IsBundle W) (b' : IsBundle W') : rnk (X ⊠ Y) = rnk X * rnk Y := by
  simpa using (size_tensor b b' (sat_bot b X) (bot_le (a := Y))).1

theorem degree_tensor₂ (b : IsBundle W) (b' : IsBundle W') : dgr (X ⊠ Y) = rnk X * dgr Y + rnk Y * dgr X := by
  simpa using (size_tensor b b' (sat_bot b X) (bot_le (a := Y))).2

theorem Sat.tensor (b : IsBundle W) (b' : IsBundle W') (s : Sat X' X) (s' : Sat Y' Y) : Sat (X' ⊠ Y ⊔ X ⊠ Y') (X ⊠ Y) := by
  obtain ⟨⟨Q, h⟩, R, k⟩ := And.intro (exists_quot s.le) (exists_quot s'.le)
  exact (h.tensor b b' k).bundle_iff.1 (Rules.bundle_tensor (h.bundle_iff.2 s) (k.bundle_iff.2 s'))

theorem Sat.trans {Z : SumSubobject W ι} (s : Sat X' X) (s' : Sat X Z) : Sat X' Z := ⟨s.le.trans s'.le, fun Y l l' r =>
  s.max Y l (s'.le_of_null l' (by linarith [size_modular rank X Y, subobjectRank_mono (le_inf s.le l)])) r⟩

theorem Sat.tensor' (b : IsBundle W) (b' : IsBundle W') (s : Sat X' X) (s' : Sat Y' Y) : Sat (X' ⊠ Y') (X ⊠ Y) :=
  .trans (X := X ⊠ Y') (by simpa using s.tensor b b' (sat_bot b' Y')) (by simpa using (sat_bot b X).tensor b b' s')

/-- `(Y ⊠ X).reindex (.punitProd ι)`, as used in `Bridge.im_times`, `Bridge.times_sup`. -/
def times (Y : SumSubobject S Unit) (X : SumSubobject W ι) : SumSubobject (S ⊗ W) ι := (Y ⊠ X).reindex (.punitProd ι)

theorem im_times (g : B ⟶ S) (f : ι → (A ⟶ W)) : times (im fun _ => g) (im f) = im fun i => g ⊗ₘ f i := by
  rw [times, im_tensor, reindex_im]; rfl

@[gcongr] theorem times_mono {Y' Y : SumSubobject S Unit} (k : Y' ≤ Y) (h : X' ≤ X) : times Y' X' ≤ times Y X := reindex_mono (tensor_mono k h)

theorem times_sup (Y : SumSubobject S Unit) (X X' : SumSubobject W ι) : times Y (X ⊔ X') = times Y X ⊔ times Y X' := by
  refine le_antisymm ?_ (sup_le (times_mono le_rfl le_sup_left) (times_mono le_rfl le_sup_right))
  obtain ⟨⟨A, f, -, rfl⟩, A', f', -, rfl⟩ := And.intro (exists_im X) (exists_im X')
  obtain ⟨B, g, rfl⟩ := exists_im_unit Y
  rw [sup_im]; simp only [im_times]
  exact im_le_sup (B ◁ biprod.fst) (B ◁ biprod.snd) (by simp [tensorHom_def'])

theorem sup_times (Y Y' : SumSubobject S Unit) (X : SumSubobject W ι) : times (Y ⊔ Y') X = times Y X ⊔ times Y' X := by
  refine le_antisymm ?_ (sup_le (times_mono le_sup_left le_rfl) (times_mono le_sup_right le_rfl))
  obtain ⟨⟨A, f, rfl⟩, A', f', rfl⟩ := And.intro (exists_im_unit Y) (exists_im_unit Y')
  obtain ⟨B, g, -, rfl⟩ := exists_im X
  rw [sup_im]; simp only [im_times]
  exact im_le_sup (biprod.fst ▷ B) (biprod.snd ▷ B) (by simp [MonoidalCategory.tensorHom_def])

theorem IsQuot.times {Y : SumSubobject S Unit} (b : IsBundle S) (b' : IsBundle W) (k : IsQuot ⊥ Y R) (h : IsQuot X' X Q) :
    IsQuot (times Y X') (times Y X) (R ⊗ Q) := .reindex (by simpa using k.tensor b b' h) _

theorem box_tensor (X : ι → SumSubobject W Unit) (Y : κ → SumSubobject W' Unit) : box X ⊠ box Y = box fun p => times (X p.1) (Y p.2) := by
  classical
  have := Fintype.ofFinite (ι × κ)
  refine le_antisymm ?_ fun x h => ?_
  · obtain ⟨⟨A, f, -, hf⟩, B, g, -, hg⟩ := And.intro (exists_im (box X)) (exists_im (box Y))
    rw [← hf, ← hg, im_tensor, im_le_box]
    exact fun p => (im_times _ _).ge.trans (times_mono (im_le_box.1 hf.le p.1) (im_le_box.1 hg.le p.2))
  rw [← Finset.univ_sum_single x]; refine sum_mem fun ⟨i, k⟩ _ => ?_
  obtain ⟨⟨A, f, hf⟩, B, g, hg⟩ := And.intro (exists_im_unit (X i)) (exists_im_unit (Y k))
  have := mem_box.1 h (i, k)
  rw [← hf, ← hg, im_times] at this; obtain ⟨c, e⟩ := this
  refine tensor_mono (X' := im (Pi.single i f)) (Y' := im (Pi.single k g)) (im_le_box.2 fun j => ?_) (im_le_box.2 fun j => ?_) ?_
  · by_cases e : j = i <;> simp [e, hf]
  · by_cases e : j = k <;> simp [e, hg]
  rw [im_tensor, ← congrFun e ()]
  exact ⟨c, funext fun ⟨j, l⟩ => by by_cases e : j = i <;> by_cases e' : l = k <;> simp [e, e']⟩

/-- `times ⊤ X`, as used in `Bridge.up_im`, `Bridge.up_map`. -/
def up (S : C) (X : SumSubobject W ι) : SumSubobject (S ⊗ W) ι := times ⊤ X

@[simp] theorem up_im (f : ι → (A ⟶ W)) : up S (im f) = im fun i => S ◁ f i := by rw [up, ← im_epi (𝟙 S), im_times]; simp

theorem up_map (m : Mat ι κ) (X : SumSubobject W ι) : up S (X.map m) = (up S X).map m := by
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  simp only [map_im, up_im]; congr 1
  exact funext fun k => (m.app_natural (.mk' (S ◁ ·) (by simp)) f k).symm

theorem up_push (u : W ⟶ W') (X : SumSubobject W ι) : up S (push u X) = push (S ◁ u) (up S X) := by obtain ⟨A, f, -, rfl⟩ := exists_im X; simp

section
variable (s : Spectator S) (b : IsBundle W)
include s b

theorem subobjectRank_up (X : SumSubobject W ι) : rnk (up S X) = rnk X := by simp [up, times, subobjectRank_tensor s.bundle b, s.rank]
theorem degree_up₂ (X : SumSubobject W ι) : dgr (up S X) = dgr X := by simp [up, times, degree_tensor₂ s.bundle b, s.rank, s.degree]

theorem up_top : up S (⊤ : SumSubobject W ι) = ⊤ := eq_of_size le_top (by simp [subobjectRank_up s b, Rules.rank_tensor _ s.bundle, s.rank])
  (by simp [degree_up₂ s b, Rules.degree_tensor _ s.bundle, s.rank, s.degree])

theorem up_comap (m : Mat κ ι) (X : SumSubobject W ι) : up S (X.comap m) = (up S X).comap m := by
  have : map m ⊤ ⊔ up S X = up S (map m ⊤ ⊔ X) := by rw [← up_top s b, ← up_map]; exact (times_sup ..).symm
  refine eq_of_size ?_ ?_ ?_
  · rw [← map_le_iff, ← up_map]; exact times_mono le_rfl (map_le_iff.2 le_rfl)
  · rw [size_comap, this, ← up_top s b]; simp only [subobjectRank_up s b, size_comap, le_rfl]
  · rw [size_comap, this, ← up_top s b]; simp only [degree_up₂ s b, size_comap, le_rfl]

/-- Construction for tensor product used in `Bridge.upHom_apply`, `Cat.Frames.Pad.hom`. -/
def upHom : Hom (lin W) (lin (S ⊗ W)) :=
  ⟨⟨up S, up_top s b, by simp [up, times], fun h => (times_mono le_rfl h).trans (up_comap s b ..).le⟩, up_map, up_comap s b⟩

@[simp] theorem upHom_apply (X : SumSubobject W ι) : upHom s b X = up S X := rfl

end

variable (C) in
/-- `SumSubobject (𝟙_ C) Unit`, as used in `Bridge.act_le`, `Bridge.up_lat`. -/
abbrev UnitSubobject := SumSubobject (𝟙_ C) Unit

/-- `push (λ_ W).hom (times I X)`, as used in `Bridge.im_act`, `Bridge.act_le`. -/
def act (I : UnitSubobject C) (X : SumSubobject W ι) : SumSubobject W ι := push (λ_ W).hom (times I X)

theorem im_act (g : B ⟶ 𝟙_ C) (f : ι → (A ⟶ W)) : act (im fun _ => g) (im f) = im fun i => g ▷ A ≫ (λ_ A).hom ≫ f i := by
  simp [act, im_times, MonoidalCategory.tensorHom_def]

variable (X : SumSubobject W ι) (Y : SumSubobject W' κ) (I J : UnitSubobject C)

theorem act_tensor : act I X ⊠ Y = act I (X ⊠ Y) := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, -, rfl⟩ := And.intro (exists_im X) (exists_im Y)
  obtain ⟨E, e, rfl⟩ := exists_im_unit I
  simp only [im_act, im_tensor]; exact im_eq_im (α_ E A B).hom (by simp [MonoidalCategory.tensorHom_def])

theorem tensor_act : X ⊠ act I Y = act I (X ⊠ Y) := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, -, rfl⟩ := And.intro (exists_im X) (exists_im Y)
  obtain ⟨E, e, rfl⟩ := exists_im_unit I
  simp only [im_act, im_tensor]; refine im_eq_im (sw A E B) fun p => ?_
  rw [← tensorHom_id e (A ⊗ B), ← id_tensorHom_id, ← tensorSwap_naturality_assoc]
  simp [sw, tensorHom_def']

theorem act_reindex (e : ι ≃ κ) : (act I X).reindex e = act I (X.reindex e) := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, rfl⟩ := And.intro (exists_im X) (exists_im_unit I); simp only [im_act, reindex_im]

theorem push_act (u : W ⟶ W') : push u (act I X) = act I (push u X) := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, rfl⟩ := And.intro (exists_im X) (exists_im_unit I); simp [im_act]

theorem act_le : act I X ≤ X := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, rfl⟩ := And.intro (exists_im X) (exists_im_unit I)
  rw [im_act]; exact im_le_im _ fun _ => (Category.assoc ..).symm

@[simp] theorem top_act : act ⊤ X = X := by
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  rw [← im_epi (𝟙 _), im_act]; exact im_eq_im (λ_ A).hom (by simp)

@[simp] theorem act_top : act I ⊤ = I := by
  obtain ⟨B, g, rfl⟩ := exists_im_unit I
  rw [← im_epi (𝟙 _), im_act]; exact im_eq_im (ρ_ B).hom (by simp [unitors_equal])

theorem act_times (Y : SumSubobject S Unit) : times (act I Y) X = act I (times Y X) := by rw [times, act_tensor, act_reindex, times]
theorem times_act (Y : SumSubobject S Unit) : times Y (act I X) = act I (times Y X) := by rw [times, tensor_act, act_reindex, times]
theorem act_act : act (act I J) X = act I (act J X) := by rw [act, act_times, push_act]; rfl
theorem act_comm : act I (act J X) = act J (act I X) := by rw [act, times_act, push_act]; rfl
theorem sup_act : act (I ⊔ J) X = act I X ⊔ act J X := by rw [act, sup_times, push_sup]; rfl

instance : CommMonoid (UnitSubobject C) where
  mul := act
  one := ⊤
  one_mul := top_act
  mul_one := act_top
  mul_assoc I J K := act_act K I J
  mul_comm I J := by have := act_comm (⊤ : UnitSubobject C) I J; rwa [act_top, act_top] at this

theorem mul_act : act (I * J) X = act I (act J X) := act_act ..

variable (W) in
/-- Construction for tensor product used in `Bridge.up_lat`, `Bridge.act_lat`. -/
def lat (I : ι → UnitSubobject C) : SumSubobject W ι := box fun i => act (I i) ⊤

theorem lat_tensor (I : ι → UnitSubobject C) (J : κ → UnitSubobject C) : lat W I ⊠ lat W' J = lat (W ⊗ W') fun p => I p.1 * J p.2 := by
  have : times (⊤ : SumSubobject W Unit) (⊤ : SumSubobject W' Unit) = ⊤ := by rw [← im_epi (𝟙 W), ← im_epi (𝟙 W'), im_times, im_epi]
  rw [lat, lat, box_tensor, lat]; congr 1; ext1 p; rw [act_times, times_act, this, mul_act]

theorem push_lat (u : W ⟶ W') [IsIso u] (I : ι → UnitSubobject C) : push u (lat W I) = lat W' I := by
  rw [← pushHom_apply]; simp only [lat, box, Hom.map_inter, Hom.map_comap]; simp [push_act]

theorem times_lat (I : ι → UnitSubobject C) : times (act J (⊤ : SumSubobject S Unit)) (lat W I) = lat (S ⊗ W) fun i => J * I i := by
  rw [show act J ⊤ = lat S fun _ : Unit => J by ext; simp [lat]; exact ⟨fun h _ => h, fun h => h ()⟩, times, lat_tensor]
  ext; simp [lat]

theorem act_lat (I : ι → UnitSubobject C) : act J (lat W I) = lat W fun i => J * I i := by rw [← push_lat (λ_ W).hom fun i => J * I i, ← times_lat, act_top, act]

theorem up_lat (I : ι → UnitSubobject C) : up S (lat W I) = lat (S ⊗ W) I := by
  rw [up, ← top_act ⊤, times_lat]; exact congrArg _ (funext fun _ => one_mul _)

variable {I J} {X' X : SumSubobject W ι}

theorem act_mono (l : I ≤ J) (h : X' ≤ X) : act I X' ≤ act J X := (pushHom _).mono (times_mono l h)
theorem subobjectRank_act (b : IsBundle W) : rnk (act I X) = rnk I * rnk X := by simp [act, times, subobjectRank_tensor Rules.bundle_unit b]
theorem degree_act₂ (b : IsBundle W) : dgr (act I X) = rnk I * dgr X + rnk X * dgr I := by simp [act, times, degree_tensor₂ Rules.bundle_unit b]

theorem Sat.push (s : Sat X' X) (u : W ⟶ W') [IsIso u] : Sat (push u X') (push u X) :=
  (exists_quot s.le).elim fun _ h => (h.push u).bundle_iff.1 (h.bundle_iff.2 s)

theorem Sat.times (b : IsBundle S) (b' : IsBundle W) (s : Sat X' X) (Y : SumSubobject S Unit) : Sat (times Y X') (times Y X) := by
  obtain ⟨⟨Q, h⟩, R, k⟩ := And.intro (exists_quot s.le) (exists_quot (bot_le (a := Y)))
  exact (k.times b b' h).bundle_iff.1 (Rules.bundle_tensor (k.bundle_iff.2 (sat_bot b _)) (h.bundle_iff.2 s))

theorem Sat.act (b : IsBundle W) (s : Sat X' X) (I : UnitSubobject C) : Sat (act I X') (act I X) := (s.times Rules.bundle_unit b I).push _

end GaussianFoundations.Bridge
