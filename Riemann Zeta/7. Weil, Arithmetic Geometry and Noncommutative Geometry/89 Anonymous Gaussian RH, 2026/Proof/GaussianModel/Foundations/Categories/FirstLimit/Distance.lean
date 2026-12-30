-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Subobjects

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Function Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] {A B Q W W' : C} {ι κ : Type} [Finite ι] [Finite κ] {X X' Y Y' : SumSubobject W ι}

theorem exists_back (f : ι → (A ⟶ W)) (X : SumSubobject W ι) : ∃ K : Subobject A, ∀ a, a ∈ elems K ↔ ev f a ∈ X := by
  obtain ⟨B, g, -, rfl⟩ := exists_im X
  obtain ⟨K, k, -, h⟩ := exists_preimage f g
  exact ⟨_, fun a => mem_image.trans (h a).symm⟩

/-- `(exists_back f X).choose`, as used in `Cat.mem_back`, `Cat.size_back`. -/
def back (f : ι → (A ⟶ W)) (X : SumSubobject W ι) : Subobject A := (exists_back f X).choose

@[simp] theorem mem_back {f : ι → (A ⟶ W)} {a} : a ∈ elems (back f X) ↔ ev f a ∈ X := (exists_back f X).choose_spec a

omit [Finite ι] in
theorem IsShortExact.isQuot {k : A ⟶ B} {q : B ⟶ Q} (h : IsShortExact k q) {f : ι → (B ⟶ W)} (i : Injective (ev f)) :
    IsQuot (im fun i => k ≫ f i) (im f) Q :=
  ⟨im_le_im k fun _ => rfl, B, f, q, i, rfl, h.2.epi_g, fun a => (elements_exact_of_exact h.2.exact a).trans (by simp [mem_im, i.eq_iff])⟩

theorem IsShortExact.mono {k : A ⟶ B} {q : B ⟶ Q} (h : IsShortExact k q) : Mono k := h.2.mono_f

theorem size_back (χ : C → ℝ) [Adds χ] (f : ι → (A ⟶ W)) (X : SumSubobject W ι) : χ (back f X) = χ A + size χ X - size χ (im f ⊔ X) := by
  obtain ⟨Q, h⟩ := exists_quot (inf_le_left : im f ⊓ X ≤ _)
  obtain ⟨B, g, q, i, e, _, k⟩ := h.out
  obtain ⟨u, _, e⟩ := exists_epi ⟨i, e⟩
  have e a : ev g (el u a) = ev f a := by rw [funext e, ev_comp]
  linarith [h.size χ, size_modular χ (im f) X, adds χ (k := (back f X).arrow) (q := u ≫ q) fun a => .trans (by simp [k, e]) mem_back.symm]

variable [Numbers C]

/-- `rnk (X ⊔ Y) - rnk Y`, as used in `Cat.excess_eq`, `Cat.excess_im`. -/
def excess (X Y : SumSubobject W ι) : ℝ := rnk (X ⊔ Y) - rnk Y

theorem excess_of_le (h : X ≤ Y) : excess X Y = 0 := by simp [excess, h]
theorem excess_of_ge (h : Y ≤ X) : excess X Y = rnk X - rnk Y := by simp [excess, h]
@[simp] theorem excess_self : excess X X = 0 := excess_of_le le_rfl

variable [MonoidalCategory C] [SymmetricCategory C] [Statement.Rules C]

theorem excess_eq (X Y : SumSubobject W ι) : excess X Y = rnk X - rnk (X ⊓ Y) := by rw [excess]; linarith [size_modular rank X Y]
theorem excess_nonneg (X Y : SumSubobject W ι) : 0 ≤ excess X Y := sub_nonneg.2 (subobjectRank_mono le_sup_right)

@[gcongr] theorem excess_mono (h : X ≤ X') (k : Y' ≤ Y) : excess X Y ≤ excess X' Y' :=
  le_trans (b := excess X' Y) (by unfold excess; gcongr) (by rw [excess_eq, excess_eq]; gcongr)

theorem excess_triangle (X Y Z : SumSubobject W ι) : excess X Z ≤ excess X Y + excess Y Z := by
  grw [excess_mono (le_sup_left (a := X) (b := Y)) (le_refl Z), ← excess_mono (le_refl X) (le_sup_left (a := Y) (b := Z))]
  simp [excess, sup_assoc]

theorem excess_sup (X Y Z : SumSubobject W ι) : excess (X ⊔ Y) Z ≤ excess X Z + excess Y Z := by
  grw [← excess_mono (le_refl X) (le_sup_right (a := Y) (b := Z))]; simp [excess, sup_assoc]

theorem excess_inf (X Y Z : SumSubobject W ι) : excess X (Y ⊓ Z) ≤ excess X Y + excess X Z := by
  grw [← excess_mono (inf_le_left (a := X) (b := Y)) (le_refl Z)]; simp [excess_eq, inf_assoc]

instance : PseudoMetricSpace (SumSubobject W ι) where
  dist X Y := excess X Y + excess Y X
  dist_self := by simp
  dist_comm _ _ := add_comm ..
  dist_triangle X Y Z := by linarith [excess_triangle X Y Z, excess_triangle Z Y X]

theorem dist_excess (X Y : SumSubobject W ι) : dist X Y = excess X Y + excess Y X := rfl
theorem dist_eq_rank_sup_sub_rank_inf (X Y : SumSubobject W ι) : dist X Y = rnk (X ⊔ Y) - rnk (X ⊓ Y) := by rw [dist_excess, excess, excess_eq, inf_comm]; ring
theorem dist_two (X Y : SumSubobject W ι) : dist X Y = 2 * excess X Y + rnk Y - rnk X := by rw [dist_excess, excess, excess, sup_comm]; ring
theorem dist_eq_rank_sub_of_le (h : X ≤ Y) : dist X Y = rnk Y - rnk X := by simp [dist_eq_rank_sup_sub_rank_inf, h]
theorem distance_dist (X Y : Subobject W) : distance X Y = dist (auxiliaryTransform X) (auxiliaryTransform Y) := by rw [distance_eq, dist_eq_rank_sup_sub_rank_inf]
theorem excess_le_dist (X Y : SumSubobject W ι) : excess X Y ≤ dist X Y := le_add_of_nonneg_right (excess_nonneg ..)
theorem rank_sub_le_dist (X Y : SumSubobject W ι) : rnk Y - rnk X ≤ dist X Y := by linarith [dist_two X Y, excess_nonneg X Y]
theorem abs_rank_sub_le_dist (X Y : SumSubobject W ι) : |rnk X - rnk Y| ≤ dist X Y := abs_sub_le_iff.2 ⟨dist_comm X Y ▸ rank_sub_le_dist Y X, rank_sub_le_dist X Y⟩

theorem dist_sup (X Y X' Y' : SumSubobject W ι) : dist (X ⊔ Y) (X' ⊔ Y') ≤ dist X X' + dist Y Y' := by
  simp only [dist_excess]; grw [excess_sup, excess_sup, add_add_add_comm]; gcongr <;> simp

theorem dist_excess_le (X Y X' Y' : SumSubobject W ι) : dist (excess X Y) (excess X' Y') ≤ dist X X' + dist Y Y' := by
  have k (X Y X' Y' : SumSubobject W ι) : excess X Y - excess X' Y' ≤ dist X X' + dist Y' Y := by
    linarith [excess_triangle X X' Y, excess_triangle X' Y' Y, excess_le_dist X X', excess_le_dist Y' Y]
  exact abs_sub_le_iff.2 ⟨dist_comm Y Y' ▸ k .., dist_comm X X' ▸ k ..⟩

theorem excess_im (f : ι → (A ⟶ W)) (X : SumSubobject W ι) : excess (im f) X = rank A - rnk (auxiliaryTransform (back f X)) := by
  rw [size_ofSubobject, size_back rank, excess]; ring

theorem excess_congr {f : ι → (A ⟶ W)} {g : κ → (A ⟶ W')} {Y} (h : ∀ a, ev f a ∈ X ↔ ev g a ∈ Y) : excess (im f) X = excess (im g) Y := by
  rw [excess_im, excess_im, show back f X = back g Y from ext_elems (by simpa)]

theorem excess_im_le {f : ι → (A ⟶ W)} {g : κ → (A ⟶ W')} {Y} (h : ∀ a, ev f a ∈ X → ev g a ∈ Y) : excess (im g) Y ≤ excess (im f) X := by
  rw [excess_im, excess_im]; exact sub_le_sub_left (subobjectRank_mono (auxiliaryTransform.monotone (le_iff_elems.2 (by simpa)))) _

theorem excess_map (m : Mat ι κ) (X Y : SumSubobject W ι) : excess (X.map m) (Y.map m) ≤ excess X Y := by
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  rw [map_im]; exact excess_im_le fun a h => ⟨_, h, by simp⟩

theorem excess_push (u : W ⟶ W') (X Y : SumSubobject W ι) : excess (push u X) (push u Y) ≤ excess X Y := by
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  rw [push_im]; exact excess_im_le fun a h => ⟨_, h, by ext; simp⟩

theorem excess_along (g : ι → (A ⟶ W)) (X Y : SumSubobject A Unit) : excess (along g X) (along g Y) ≤ excess X Y := by
  obtain ⟨A, f, rfl⟩ := exists_im_unit X
  rw [along_im]; exact excess_im_le fun a h => ⟨_, h, by ext; simp⟩

theorem dist_map (m : Mat ι κ) (X Y : SumSubobject W ι) : dist (X.map m) (Y.map m) ≤ dist X Y := add_le_add (excess_map ..) (excess_map ..)
theorem dist_push (u : W ⟶ W') (X Y : SumSubobject W ι) : dist (push u X) (push u Y) ≤ dist X Y := add_le_add (excess_push ..) (excess_push ..)
theorem dist_along (g : ι → (A ⟶ W)) (X Y) : dist (along g X) (along g Y) ≤ dist X Y := add_le_add (excess_along ..) (excess_along ..)

@[simp] theorem dist_push_iso (u : W ⟶ W') [IsIso u] (X Y : SumSubobject W ι) : dist (push u X) (push u Y) = dist X Y :=
  (dist_push ..).antisymm (by simpa using dist_push (inv u) (push u X) (push u Y))

theorem excess_tensor (b : IsBundle W) (b' : IsBundle W') (X X' : SumSubobject W ι) (Y Y' : SumSubobject W' κ) :
    excess (X ⊠ Y) (X' ⊠ Y') ≤ excess X X' * rnk Y + rnk X * excess Y Y' := by
  have := mul_nonneg (excess_nonneg X X') (excess_nonneg Y Y')
  grw [excess_mono le_rfl (tensor_mono (inf_le_right (a := X)) (inf_le_right (a := Y))), excess_of_ge (tensor_mono inf_le_left inf_le_left)]
  simp only [excess_eq, subobjectRank_tensor b b'] at *; linarith

theorem _root_.GaussianFoundations.Bridge.Sat.le_of_excess (s : Sat Y ⊤) (h : excess X Y ≤ 0) : X ≤ Y :=
  s.le_of_null le_top (by rwa [excess, sup_comm, sub_nonpos] at h)

theorem _root_.GaussianFoundations.Bridge.Sat.eq_of_dist (s : Sat X ⊤) (t : Sat Y ⊤) (h : dist X Y = 0) : X = Y :=
  (t.le_of_excess (h ▸ excess_le_dist X Y)).antisymm (s.le_of_excess (h ▸ dist_comm X Y ▸ excess_le_dist Y X))

theorem sat_of_excess (h : ∀ X, excess X Y ≤ 0 → X ≤ Y) : Sat Y ⊤ := by
  obtain ⟨Z, l, r, s⟩ := exists_sat (le_top (a := Y))
  rwa [l.antisymm (h Z (by rw [excess_of_ge l, r, sub_self]))]

theorem _root_.GaussianFoundations.Bridge.Sat.inf_top (s : Sat X ⊤) (t : Sat Y ⊤) : Sat (X ⊓ Y) ⊤ := sat_of_excess fun _ h =>
  le_inf (s.le_of_excess ((excess_mono le_rfl inf_le_left).trans h)) (t.le_of_excess ((excess_mono le_rfl inf_le_right).trans h))

theorem _root_.GaussianFoundations.Bridge.Sat.comap_top (s : Sat X ⊤) (m : Mat κ ι) : Sat (X.comap m) ⊤ := sat_of_excess fun _ h =>
  Lin.Sub.map_le_iff.1 (s.le_of_excess ((excess_mono le_rfl ((Lin.Sub.gc m).l_u_le X)).trans ((excess_map ..).trans h)))

theorem _root_.GaussianFoundations.Bridge.Sat.back (s : Sat X ⊤) (f : ι → (A ⟶ W)) : Sat (auxiliaryTransform (back f X)) ⊤ := sat_of_excess fun Z h => by
  obtain ⟨B, g, rfl⟩ := exists_im_unit Z
  simpa [im_le, mem_ofSubobject_iff] using s.le_of_excess ((excess_im_le (g := fun i => g ≫ f i) (by simp [mem_ofSubobject_iff])).trans h)

theorem exists_saturation (X : SumSubobject W ι) : ∃ Y, Sat Y ⊤ ∧ X ≤ Y ∧ dist X Y = 0 ∧ dgr X ≤ dgr Y :=
  let ⟨Y, l, r, s⟩ := exists_sat (le_top (a := X)); ⟨Y, s, l, by rw [dist_eq_rank_sub_of_le l, r, sub_self], dgr_le_of_le_of_rnk_le l r.le⟩

theorem _root_.GaussianFoundations.Bridge.IsQuot.le_h₀ (h : IsQuot X' X Q) (b : IsBundle Q) (w) (l : X' ≤ Y) (l' : Y ≤ X) :
    dgr Y - dgr X' + w * (rnk Y - rnk X') ≤ h₀ Q w := by linarith [h.near_iff.1 ((h₀_le_iff (w := w) b).1 le_rfl) Y l l']

theorem _root_.GaussianFoundations.Bridge.IsQuot.exists_h₀ (h : IsQuot X' X Q) (b : IsBundle Q) (w) :
    ∃ Y, X' ≤ Y ∧ Y ≤ X ∧ h₀ Q w = dgr Y - dgr X' + w * (rnk Y - rnk X') := by
  obtain ⟨Z, e⟩ := (Rules.slopes_max w b).1
  obtain ⟨Y, l, k⟩ := h.exists_between Z
  exact ⟨Y, k.le, l, by rw [← k.size degree, ← k.size rank]; exact e.symm⟩

/-- Conditions for distance with fields `rank`, `degree`, `h₀_le`. See `Cat.Extends.of_quot`. -/
structure Extends (A B Q : C) : Prop where
  rank : rank B = rank A + rank Q
  degree : degree B = degree A + degree Q
  h₀_le : IsBundle A → IsBundle Q → IsBundle B ∧ ∀ w, h₀ B w ≤ h₀ A w + h₀ Q w

theorem Extends.of_quot (a : IsQuot X' Y A) (b : IsQuot X' X B) (q : IsQuot Y X Q) : Extends A B Q := by
  have e (χ : C → ℝ) [Adds χ] : χ B = χ A + χ Q := by rw [a.size χ, b.size χ, q.size χ]; ring
  refine ⟨e _, e _, fun ha hq => ?_⟩
  have hb := b.bundle_iff.2 ((a.bundle_iff.1 ha).trans (q.bundle_iff.1 hq))
  refine ⟨hb, fun w => ?_⟩
  obtain ⟨Z, l, l', e⟩ := b.exists_h₀ hb w
  linear_combination e + a.le_h₀ ha w (le_inf l a.le) inf_le_right + q.le_h₀ hq w le_sup_right (sup_le l' q.le) -
    size_modular Numbers.degree Z Y - w * size_modular Numbers.rank Z Y

theorem IsShortExact.extends {k : A ⟶ B} {q : B ⟶ Q} (h : IsShortExact k q) : Extends A B Q :=
  have := h.mono; .of_quot (isQuot_im (ev_unit_inj _)) (isQuot_im (ev_unit_inj _)) (h.isQuot (ev_unit_inj (𝟙 B)))

theorem _root_.GaussianFoundations.Bridge.IsQuot.h₀_eq (h : IsQuot X' X A) (k : IsQuot X' X B) (s : Sat X' X) (w) : h₀ A w = h₀ B w :=
  eq_of_forall_ge_iff fun m => by rw [h₀_le_iff (h.bundle_iff.2 s), h₀_le_iff (k.bundle_iff.2 s), h.near_iff, k.near_iff]

theorem _root_.GaussianFoundations.Bridge.IsQuot.h₁_eq (h : IsQuot X' X A) (k : IsQuot X' X B) (s : Sat X' X) (w) : h₁ A w = h₁ B w := by
  rw [Cat.h₁_eq (h.bundle_iff.2 s), Cat.h₁_eq (k.bundle_iff.2 s), h.h₀_eq k s, h.size rank, k.size rank, h.size degree, k.size degree]

theorem h₀_mono (b : IsBundle A) : Monotone (h₀ A) := fun v w l => (h₀_le_iff b).2 fun Y => by
  nlinarith [(h₀_le_iff (w := w) b).1 le_rfl Y, Rules.rank_nonneg (Y : C)]

theorem h₁_anti (b : IsBundle A) : Antitone (h₁ A) := fun v w l => by
  obtain ⟨Y, -, -, e⟩ := (isQuot_top A).exists_h₀ b w
  rw [h₁_eq b, h₁_eq b, (isQuot_top A).size rank]
  nlinarith [(isQuot_top A).le_h₀ (Y := Y) b v bot_le le_top, subobjectRank_mono (le_top (a := Y))]

/-- Construction for distance in terms of `Statement.Numbers`, `Statement.Rules`. -/
def flat (c : IsConstant W) : Class (lin W) where
  Mem X := dgr X = 0
  top := by simp [(constant_iff.1 c).2.1]
  inf {_ _ X Y} h k := by linarith [size_modular degree X Y, dgr_nonpos_of_isConstant c (X ⊔ Y), dgr_nonpos_of_isConstant c (X ⊓ Y)]
  map {_ _ _ _ m X} h := by linarith [size_exact degree m X, dgr_nonpos_of_isConstant c (X.map m), dgr_nonpos_of_isConstant c (X ⊓ .ker m)]
  comap {_ _ _ _ m X} h := (dgr_nonpos_of_isConstant c _).antisymm (by simp [size_comap, h, (constant_iff.1 c).2.1, dgr_nonpos_of_isConstant c])

theorem sat_top_of_dgr_eq_zero (c : IsConstant W) (h : dgr X = 0) : Sat X ⊤ := ⟨le_top, fun Z _ _ _ => h ▸ dgr_nonpos_of_isConstant c Z⟩

theorem dgr_im_eq_zero (a : IsConstant A) (c : IsConstant W) (f : ι → (A ⟶ W)) : dgr (im f) = 0 := (dgr_nonpos_of_isConstant c _).antisymm <| by
  obtain ⟨B, g, h⟩ := exists_im (im f)
  obtain ⟨u, _, -⟩ := exists_epi h
  obtain ⟨K, k, _, e⟩ := exists_ker u
  rw [← h.2, size_im _ h.1]
  linarith [adds degree e, (constant_iff.1 a).2.1, size_im degree (ev_unit_inj k), dgr_nonpos_of_isConstant a (im fun _ : Unit => k)]

theorem dgr_shf_back_eq_zero (a : IsConstant A) (c : IsConstant W) (f : ι → (A ⟶ W)) (h : dgr X = 0) : dgr (auxiliaryTransform (back f X)) = 0 := by
  rw [size_ofSubobject, size_back degree, h, (constant_iff.1 a).2.1, (flat c).sup (dgr_im_eq_zero a c f) h]; simp

end GaussianFoundations.Cat
