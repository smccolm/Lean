-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.StrictConstants.Realisation
import GaussianModel.Foundations.Categories.FirstLimit.DirectSums

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Statement Bridge Lin.Sub
variable {D : Type} [SmallCategory D] [Abelian D] {A E W W' : D} {α κ ν : Type} [Finite α] [Finite κ] [Finite ν]

/-- Construction for strict subspaces used in `Cat.Frames.spread_im`, `Cat.Frames.mem_spread`. -/
def spread (n : α → (E ⟶ W)) (X : SumSubobject E κ) : SumSubobject W (α × κ) := ⟨X.group.map (.mk' (fun x p => el (n p.1) (x p.2)) fun _ _ => by ext; simp), by
  obtain ⟨_, A, f, rfl⟩ := X
  exact ⟨A, fun p => f p.2 ≫ n p.1, by rw [AddMonoidHom.map_range]; congr 1; ext; simp⟩⟩

/-- Predicate for strict subspaces used in `Cat.Frames.exists_cut`, `Cat.Frames.Cuts.spread`. -/
def Cuts (n : α → (E ⟶ W)) (Y : SumSubobject W (α × κ)) (X : SumSubobject E κ) : Prop := ∀ x, x ∈ X ↔ (fun p => el (n p.1) (x p.2)) ∈ Y

section
variable {n : α → (E ⟶ W)} {X X' : SumSubobject E κ} {Y : SumSubobject W (α × κ)}

omit [Finite α] [Finite κ] in
theorem mem_spread {y} : y ∈ spread n X ↔ ∃ x ∈ X, (fun p => el (n p.1) (x p.2)) = y := .rfl
omit [Finite α] [Finite κ] in
theorem spread_im (f : κ → (A ⟶ E)) : spread n (im f) = im fun p => f p.2 ≫ n p.1 := by ext; simp [mem_spread, mem_im, ev]
omit [Finite α] [Finite κ] in
theorem spread_push (u : A ⟶ E) (X : SumSubobject A κ) : spread n (push u X) = spread (fun i => u ≫ n i) X := by ext; simp [mem_spread, mem_push]
theorem spread_map (f : Mat κ ν) : spread n (X.map f) = (spread n X).map (f.right α) := by ext; simp [mem_spread, Mat.app_natural]

theorem spread_top : spread n ⊤ = (im n).left κ := by
  ext; simp [mem_spread, mem_im, Classical.skolem, funext_iff, forall_comm (α := κ)]

theorem Cuts.spread (h : Cuts n Y X) : spread n X = Y ⊓ (im n).left κ := by rw [← spread_top]; ext; simp only [mem_spread, Lin.Sub.mem_inf, h _]; aesop

variable (i : Injective (ev n))
include i

omit [Finite α] [Finite κ] in
theorem spread_inj {x y : κ → FreydMitchellElements E} : (fun p : α × κ => el (n p.1) (x p.2)) = (fun p => el (n p.1) (y p.2)) ↔ x = y :=
  ⟨fun e => funext fun k => i (funext fun a => congrFun e (a, k)), (· ▸ rfl)⟩

theorem cuts_of_spread (e : spread n X = Y ⊓ spread n ⊤) : Cuts n Y X := fun x => by
  simpa [mem_spread, spread_inj i] using SetLike.ext_iff.1 e fun p => el (n p.1) (x p.2)

theorem spread_inf : spread n (X ⊓ X') = spread n X ⊓ spread n X' := by
  ext; exact ⟨fun ⟨x, h, e⟩ => ⟨⟨x, h.1, e⟩, x, h.2, e⟩, fun ⟨⟨x, h, e⟩, y, k, e'⟩ => ⟨x, ⟨h, (spread_inj i).1 (e'.trans e.symm) ▸ k⟩, e⟩⟩

theorem size_spread (χ : D → ℝ) [Bridge.Adds χ] : size χ (spread n X) = size χ X := by
  obtain ⟨A, f, j, rfl⟩ := exists_im X
  rw [spread_im, size_im χ j, size_im χ fun _ _ e => j ((spread_inj i).1 (by simpa [ev] using e))]

end

variable [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]

theorem tensor_top (b : IsBundle A) (b' : IsBundle W') (f : κ → (A ⟶ W)) : im f ⊠ (⊤ : SumSubobject W' ν) = (im fun i => f i ▷ W').left ν := by
  have e : up A (⊤ : SumSubobject W' ν) = ⊤ := by
    refine eq_of_size le_top (le_of_eq ?_) (le_of_eq ?_) <;>
      simp [up, times, subobjectRank_tensor b b', degree_tensor₂ b b', Rules.rank_tensor _ b, Rules.degree_tensor _ b] <;> ring
  obtain ⟨B, g, -, t⟩ := exists_im (⊤ : SumSubobject W' ν)
  rw [← spread_top, ← e, ← t, up_im, spread_im, im_tensor]; simp only [tensorHom_def']

theorem tensor_comm (X : SumSubobject W κ) (Y : SumSubobject W' ν) : X ⊠ Y = (push (β_ W' W).hom (Y ⊠ X)).reindex (.prodComm ..) := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, -, rfl⟩ := And.intro (exists_im X) (exists_im Y)
  rw [im_tensor, im_tensor, push_im, reindex_im]; exact (im_eq_im (β_ B A).hom (by simp)).symm

theorem tensor_eq_inf (b : IsBundle W) (b' : IsBundle W') (X : SumSubobject W κ) {Y : SumSubobject W' ν} (s : Sat Y ⊤) : X ⊠ Y = X ⊠ ⊤ ⊓ ⊤ ⊠ Y := by
  have l : X ⊠ Y ≤ X ⊠ ⊤ ⊓ ⊤ ⊠ Y := le_inf (tensor_mono le_rfl le_top) (tensor_mono le_top le_rfl)
  refine l.antisymm ((Sat.tensor' b b' ⟨le_refl X, fun _ l k _ => l.antisymm k ▸ le_rfl⟩ s).le_of_null inf_le_left ?_)
  obtain ⟨Z, k, r, t⟩ := exists_sat (le_top : X ≤ ⊤)
  have e := (size_tensor b b' t s.le).1
  have m := size_modular rank (Z ⊠ ⊤) (⊤ ⊠ Y)
  have := subobjectRank_mono (inf_le_inf_right (⊤ ⊠ Y) (tensor_mono k (le_refl ⊤)))
  simp only [sup_eq_right.2 l, subobjectRank_tensor b b', r] at e m ⊢; linarith

variable {S : Type} [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] (ι : S ⥤ D) [ι.Monoidal] [Sorts.Sorted ι] {U U' V V' : S}

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [SymmetricCategory S] [ι.Monoidal] in
omit [Finite κ] in
theorem sim_fibre (m : κ → (U ⟶ V)) (p : ν → (U ⟶ V')) (g : ν → (U' ⟶ V')) (F : _ → _) (e : ∀ a, ev (fun i => ι.map (p i)) a = F (ev (fun i => ι.map (m i)) a)) :
    ∃ (G : S) (m' : κ → (G ⟶ V)), ∀ x, x ∈ sim ι m' ↔ x ∈ sim ι m ∧ F x ∈ sim ι g := by
  obtain ⟨_, ⟨G, u, rfl⟩, h⟩ := Sorts.Sorted.pull (ι := ι) p g
  simp only [e, mem_img, Cat.mem_top, true_and] at h
  refine ⟨G, fun i => u ≫ m i, fun x => ?_⟩
  rw [sim, sim]; simp only [mem_im, ι.map_comp, ev_comp]
  exact ⟨by rintro ⟨a, rfl⟩; exact ⟨⟨_, rfl⟩, (h _).1 ⟨a, rfl⟩⟩, by rintro ⟨⟨a, rfl⟩, k⟩; exact ((h a).2 k).imp fun _ => congrArg _⟩

variable [Preadditive S] [HasFiniteBiproducts S] [ι.Additive]

/-- Construction for strict subspaces used in `Cat.Frames.strict_sim`, `Cat.Frames.strict_sat`. -/
def strict (V : S) : Class (lin (ι.obj V)) :=
  let Mem {κ : Type} [Finite κ] (X : SumSubobject (ι.obj V) κ) := ∃ (U : S) (m : κ → (U ⟶ V)), sim ι m = X
  have top {κ : Type} [Finite κ] : Mem (⊤ : SumSubobject _ κ) := ⟨_, _, top_unique fun x _ => (ev_map_sum ι V).2 x⟩
  have fibre {κ ν : Type} [Finite κ] [Finite ν] (f : Mat κ ν) {X Y} : Mem X → Mem Y → Mem (X ⊓ comap f Y) := by
    rintro ⟨_, m, rfl⟩ ⟨_, g, rfl⟩
    obtain ⟨G, m', h⟩ := sim_fibre ι m (f.app m) g f.app (by simp [map_app])
    exact ⟨G, m', SetLike.ext h⟩
  { Mem, top
    inf h k := by simpa using fibre 1 h k
    comap {_ _ _ _ f _} h := by simpa using fibre f top h
    map := fun {_ _ _ _ f _} ⟨U, m, e⟩ => ⟨U, f.app m, by simp [← e, sim, map_im, map_app]⟩ }

variable {ι} {X : SumSubobject (ι.obj V) κ}

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [MonoidalCategory S] [SymmetricCategory S] [ι.Monoidal] [Sorts.Sorted ι] [Preadditive S] [HasFiniteBiproducts S] [ι.Additive] in
omit [Finite α] [Finite κ] in
theorem spread_sim (n : α → (V ⟶ V')) (m : κ → (U ⟶ V)) : spread (fun i => ι.map (n i)) (sim ι m) = sim ι fun p => m p.2 ≫ n p.1 := by
  simp [sim, spread_im]

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [SymmetricCategory S] [ι.Monoidal] in
theorem strict_sim (m : κ → (U ⟶ V)) : strict ι V (sim ι m) := ⟨U, m, rfl⟩
omit [SymmetricCategory S] [ι.Monoidal] in
theorem strict_sat : strict ι V X → Sat X ⊤ := fun ⟨U, _, e⟩ => sat_top_of_dgr_eq_zero (Sorts.Sorted.const V) (e ▸ dgr_im_eq_zero (Sorts.Sorted.const U) (Sorts.Sorted.const V) _)
omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [SymmetricCategory S] [ι.Monoidal] in
theorem strict_push (f : V ⟶ V') : strict ι V X → strict ι V' (push (ι.map f) X) := fun ⟨U, m, e⟩ => ⟨U, fun i => m i ≫ f, by simp [← e, sim]⟩

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [SymmetricCategory S] [ι.Monoidal] in
theorem strict_of_push (f : V ⟶ V') [Mono (ι.map f)] : strict ι V' (push (ι.map f) X) → strict ι V X := fun ⟨_, g, e⟩ => by
  obtain ⟨_, m, t⟩ := (strict ι V).top (ι := κ)
  obtain ⟨G, m', h⟩ := sim_fibre ι m (fun i => m i ≫ f) g (fun x i => el (ι.map f) (x i)) (by simp [ev])
  refine ⟨G, m', SetLike.ext fun x => ?_⟩
  rw [h, t, e]; exact ⟨fun ⟨_, y, k, e⟩ => (funext fun i => el_injective₂ _ (congrFun e i) : y = x) ▸ k, fun k => ⟨trivial, x, k, rfl⟩⟩

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [SymmetricCategory S] [ι.Monoidal] in
theorem exists_cut (n : α → (V ⟶ V')) {Y : SumSubobject _ (α × κ)} : strict ι V' Y → ∃ X, strict ι V X ∧ Cuts (fun i => ι.map (n i)) Y X := fun ⟨_, g, e⟩ => by
  obtain ⟨_, m, t⟩ := (strict ι V).top (ι := κ)
  obtain ⟨G, m', h⟩ := sim_fibre ι m (fun p => m p.2 ≫ n p.1) g (fun x p => el (ι.map (n p.1)) (x p.2)) (by simp [ev])
  exact ⟨_, strict_sim m', fun x => by simp [h, t, e]⟩

end GaussianFoundations.Cat.Frames
