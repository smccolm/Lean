-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.LinearRelations

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι ι' κ κ' μ ν α β : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] [Finite μ] [Finite ν] [Finite α] [Finite β]

/-- Structure for graph maps with fields `toFun`, `exists_graph`. See `Lin.Map.gc`. -/
structure Lin.Map (L : Lin) (ι κ : Type) where
  /-- Field of `Map` used by `Lin.Map.graph`. -/
  toFun : (ι → L.M) → κ → L.M
  exists_graph : ∃ R : L.Sub (ι ⊕ κ), ∀ x y, R.Rel x y ↔ toFun x = y

namespace Lin.Map

instance : FunLike (L.Map ι κ) (ι → L.M) (κ → L.M) := ⟨toFun, by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl⟩

omit [Finite ι] [Finite κ] in
@[ext] theorem ext {f g : L.Map ι κ} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

/-- `f.exists_graph.choose`, as used in `Lin.Map.rk_graph`, `Lin.Map.rel_graph`. -/
def graph (f : L.Map ι κ) : L.Sub (ι ⊕ κ) := f.exists_graph.choose

omit [Finite ι] [Finite κ] in
@[simp] theorem rel_graph {f : L.Map ι κ} {x y} : f.graph.Rel x y ↔ f x = y := f.exists_graph.choose_spec x y
omit [Finite ι] [Finite κ] in
theorem mem_graph {f : L.Map ι κ} {v} : v ∈ f.graph ↔ (f fun i => v (.inl i)) = fun k => v (.inr k) := mem_iff_rel.trans rel_graph
omit [Finite ι] [Finite κ] in
theorem graph_injective : Function.Injective (graph : L.Map ι κ → _) := fun f g h => ext fun x => by rw [← rel_graph, h, rel_graph]

instance : AddMonoidHomClass (L.Map ι κ) (ι → L.M) (κ → L.M) where
  map_add _ _ _ := rel_graph.1 ((rel_graph.2 rfl).add (rel_graph.2 rfl))
  map_zero _ := rel_graph.1 .zero

omit [Finite ι] [Finite κ] in
@[simp] theorem map_fun_zero (f : L.Map ι κ) : (f fun _ => 0) = 0 := map_zero f

/-- Construction for graph maps used in `Lin.Map.copy_apply`. -/
def copy (f : L.Map ι κ) (F : (ι → L.M) → κ → L.M) (h : ∀ x, f x = F x) : L.Map ι κ := ⟨F, f.graph, by simp [h]⟩

/-- Construction for graph maps used in `Lin.Map.graph_ofGraph`, `PHom.onMap`. -/
def ofGraph (R : L.Sub (ι ⊕ κ)) (total : R.map .fst = ⊤) (functional : R.comap .inr = ⊥) : L.Map ι κ :=
  have h x : ∃ y, R.Rel x y := mem_map_fst.1 (total ▸ mem_top)
  ⟨fun x => (h x).choose, R, fun x y => ⟨fun r => by
    rw [← sub_eq_zero, ← mem_bot, ← functional, ← relImage_bot]; simpa using (h x).choose_spec.sub r, fun e => e ▸ (h x).choose_spec⟩⟩

@[simp] theorem graph_ofGraph (R : L.Sub (ι ⊕ κ)) (t u) : (ofGraph R t u).graph = R := by
  have h x : R.Rel x (ofGraph R t u x) := (mem_map_fst.1 (t ▸ mem_top)).choose_spec
  refine rel_ext fun x y => rel_graph.trans ⟨fun e => e ▸ h x, fun r => ?_⟩
  have := (h x).sub r
  rw [sub_self, Sub.Rel] at this
  exact sub_eq_zero.1 (u.le (by simpa using this))

@[simp] theorem graph_total (f : L.Map ι κ) : f.graph.map .fst = ⊤ := by ext; simp [← relPreimage_top]
@[simp] theorem graph_functional (f : L.Map ι κ) : f.graph.comap .inr = ⊥ := by ext; simp [← relImage_bot, eq_comm]

/-- Construction for graph maps used in `Lin.Map.ofMat_one`, `Lin.Map.ofMat_zero`. -/
def ofMat (f : Mat ι κ) : L.Map ι κ := ⟨f.app, relOfMat f, by simp⟩
/-- Construction for graph maps used in `Lin.Map.comp_one`, `Lin.Map.one_comp`. -/
def comp (g : L.Map κ μ) (f : L.Map ι κ) : L.Map ι μ := ⟨fun x => g (f x), g.graph.relComp f.graph, by simp⟩

/-- Construction for graph maps used in `Lin.Map.prod_apply`, `Lin.Map.graph_prod`. -/
def prod (f : L.Map ι ι') (g : L.Map κ κ') : L.Map (ι ⊕ κ) (ι' ⊕ κ') :=
  ⟨fun x => Sum.elim (f fun i => x (.inl i)) (g fun k => x (.inr k)), f.graph.relProd g.graph, by simp [funext_iff]⟩

/-- Construction for graph maps used in `Lin.Map.tuple_apply`, `Lin.Map.graph_tuple`. -/
def tuple (f : α → L.Map ι κ) : L.Map ι (α × κ) :=
  ⟨fun x p => f p.1 x p.2, inter fun a => (f a).graph.comap (.prod 1 (.pull (a, ·))), fun x y => by simp [Sub.Rel, mem_graph, funext_iff]⟩

omit [Finite ι] [Finite κ] in
@[simp] theorem copy_apply (f : L.Map ι κ) (F h x) : f.copy F h x = F x := rfl
@[simp] theorem ofMat_apply (f : Mat ι κ) (x : ι → L.M) : ofMat f x = f.app x := rfl
@[simp] theorem comp_apply (g : L.Map κ μ) (f : L.Map ι κ) (x) : g.comp f x = g (f x) := rfl
@[simp] theorem prod_apply (f : L.Map ι ι') (g : L.Map κ κ') (x) : f.prod g x = Sum.elim (f fun i => x (.inl i)) (g fun k => x (.inr k)) := rfl
@[simp] theorem tuple_apply (f : α → L.Map ι κ) (x) : tuple f x = fun p => f p.1 x p.2 := rfl

/-- `(f.prod g).comp (ofMat (.pair 1 1))`, as used in `Lin.Map.pair_apply`, `Lin.Map.Mor.pair`. -/
def pair (f : L.Map ι κ) (g : L.Map ι μ) : L.Map ι (κ ⊕ μ) := (f.prod g).comp (ofMat (.pair 1 1))
/-- `(ofMat (.fst + .snd)).comp (f.prod g)`, as used in `Lin.Map.copair_apply`, `Lin.Map.Mor.copair`. -/
def copair (f : L.Map ι μ) (g : L.Map κ μ) : L.Map (ι ⊕ κ) μ := (ofMat (.fst + .snd)).comp (f.prod g)

/-- Construction for graph maps used in `Lin.Map.pi_apply`, `Lin.Map.image_pi`. -/
def pi (f : α → L.Map ι κ) : L.Map (α × ι) (α × κ) := tuple fun a => (f a).comp (ofMat (.pull (a, ·)))

/-- `(ofMat (.sumFst α)).comp (pi f)`, as used in `Lin.Map.cotuple_apply`, `Lin.Map.Mor.cotuple`. -/
def cotuple (f : α → L.Map ι κ) : L.Map (α × ι) κ := (ofMat (.sumFst α)).comp (pi f)

/-- Construction for graph maps used in `Lin.Map.matrix_apply`, `Lin.Map.Mor.matrix`. -/
def matrix (f : β → α → L.Map ι κ) : L.Map (α × ι) (β × κ) := tuple fun b => cotuple (f b)

/-- Construction for graph maps used in `Lin.Map.right_apply`, `Lin.Map.image_right`. -/
def right (α : Type) [Finite α] (f : L.Map ι κ) : L.Map (α × ι) (α × κ) := pi fun _ => f

/-- Construction for graph maps used in `Lin.Map.left_apply`, `Lin.Map.image_left`. -/
def left (α : Type) [Finite α] (f : L.Map ι κ) : L.Map (ι × α) (κ × α) := (ofMat (.pull .swap)).comp ((f.right α).comp (ofMat (.pull .swap)))

@[simp] theorem pair_apply (f : L.Map ι κ) (g : L.Map ι μ) (x) : f.pair g x = Sum.elim (f x) (g x) := by simp [pair]
@[simp] theorem copair_apply (f : L.Map ι μ) (g : L.Map κ μ) (x) : f.copair g x = (f fun i => x (.inl i)) + g fun k => x (.inr k) := by
  simp [copair]
@[simp] theorem pi_apply (f : α → L.Map ι κ) (x) : pi f x = fun p => f p.1 (fun i => x (p.1, i)) p.2 := by simp [pi]
@[simp] theorem cotuple_apply [Fintype α] (f : α → L.Map ι κ) (x) : cotuple f x = fun k => ∑ a, f a (fun i => x (a, i)) k := by simp [cotuple]
@[simp] theorem matrix_apply [Fintype α] (f : β → α → L.Map ι κ) (x) : matrix f x = fun p => ∑ a, f p.1 a (fun i => x (a, i)) p.2 := by
  simp [matrix]
@[simp] theorem right_apply (f : L.Map ι κ) (x) : f.right α x = fun p => f (fun i => x (p.1, i)) p.2 := pi_apply ..
@[simp] theorem left_apply (f : L.Map ι κ) (x) : f.left α x = fun p => f (fun i => x (i, p.2)) p.1 := by simp [left]

instance instZero : Zero (L.Map ι κ) := ⟨(ofMat 0).copy (fun _ => 0) (by simp)⟩
instance instAdd : Add (L.Map ι κ) := ⟨fun f g => ((ofMat (.fst + .snd)).comp (f.pair g)).copy (fun x => f x + g x) (by simp)⟩
instance instSub : _root_.Sub (L.Map ι κ) := ⟨fun f g => ((ofMat (.fst - .snd)).comp (f.pair g)).copy (fun x => f x - g x) (by simp)⟩
instance instNeg : Neg (L.Map ι κ) := ⟨fun f => ((ofMat (-1)).comp f).copy (fun x => -f x) (by simp)⟩
instance instSMulNat : SMul ℕ (L.Map ι κ) := ⟨fun n f => ((ofMat (n • 1)).comp f).copy (fun x => n • f x) (by simp)⟩
instance instSMulInt : SMul ℤ (L.Map ι κ) := ⟨fun n f => ((ofMat (n • 1)).comp f).copy (fun x => n • f x) (by simp)⟩
instance instAddCommGroup : AddCommGroup (L.Map ι κ) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instRing : Ring (L.Map ι ι) where
  __ := (inferInstance : AddCommGroup (L.Map ι ι))
  one := (ofMat 1).copy (fun x => x) (by simp)
  mul := comp
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  zero_mul _ := rfl
  mul_zero f := ext fun _ => map_zero f
  left_distrib f _ _ := ext fun _ => map_add f ..
  right_distrib _ _ _ := rfl

section
variable (f f' : L.Map ι κ) (g g' : L.Map κ μ) (x : ι → L.M)

@[simp] theorem zero_apply : (0 : L.Map ι κ) x = 0 := rfl
@[simp] theorem add_apply : (f + f') x = f x + f' x := rfl
@[simp] theorem sub_apply : (f - f') x = f x - f' x := rfl
@[simp] theorem neg_apply : (-f) x = -f x := rfl
@[simp] theorem nsmul_apply (n : ℕ) : (n • f) x = n • f x := rfl
@[simp] theorem zsmul_apply (n : ℤ) : (n • f) x = n • f x := rfl
@[simp] theorem one_apply : (1 : L.Map ι ι) x = x := rfl
@[simp] theorem mul_apply (f g : L.Map ι ι) : (f * g) x = f (g x) := rfl
@[simp] theorem sum_apply {β : Type*} (s : Finset β) (f : β → L.Map ι κ) : (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  induction s using Finset.cons_induction <;> simp [*]

theorem mul_eq_comp (f g : L.Map ι ι) : f * g = f.comp g := rfl
theorem comp_assoc (h : L.Map μ ν) : (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp] theorem comp_one : f.comp 1 = f := rfl
@[simp] theorem one_comp : comp 1 f = f := rfl
@[simp] theorem zero_comp : (0 : L.Map κ μ).comp f = 0 := rfl
@[simp] theorem comp_zero : g.comp (0 : L.Map ι κ) = 0 := by ext; simp
theorem add_comp : (g + g').comp f = g.comp f + g'.comp f := rfl
theorem sub_comp : (g - g').comp f = g.comp f - g'.comp f := rfl
theorem comp_add : g.comp (f + f') = g.comp f + g.comp f' := by ext; simp
theorem comp_sub : g.comp (f - f') = g.comp f - g.comp f' := by ext; simp
@[simp] theorem ofMat_zero : (ofMat 0 : L.Map ι κ) = 0 := by ext; simp
@[simp] theorem ofMat_one : (ofMat 1 : L.Map ι ι) = 1 := by ext; simp

theorem graph_ofMat (f : Mat ι κ) : (ofMat f : L.Map ι κ).graph = relOfMat f := rel_ext (by simp)
theorem graph_comp : (g.comp f).graph = g.graph.relComp f.graph := rel_ext (by simp)
theorem graph_prod (g : L.Map ι' κ') : (f.prod g).graph = f.graph.relProd g.graph := rel_ext (by simp [funext_iff])
theorem graph_tuple (f : α → L.Map ι κ) : (tuple f).graph = inter fun a => (f a).graph.comap (.prod 1 (.pull (a, ·))) := by
  ext; simp [mem_graph, funext_iff]

/-- Construction for graph maps used in `Lin.Map.inv_comp`, `Lin.Map.comp_inv`. -/
def inv (h : Function.Bijective f) : L.Map κ ι :=
  ⟨(Equiv.ofBijective f h).symm, f.graph.relSymm, fun x y => by rw [Equiv.symm_apply_eq, eq_comm]; simp⟩

@[simp] theorem inv_apply_apply (h) : f.inv h (f x) = x := (Equiv.ofBijective f h).symm_apply_apply x
@[simp] theorem apply_inv_apply (h y) : f (f.inv h y) = y := (Equiv.ofBijective f h).apply_symm_apply y
@[simp] theorem inv_comp (h) : (f.inv h).comp f = 1 := by ext; simp
@[simp] theorem comp_inv (h) : f.comp (f.inv h) = 1 := by ext; simp
theorem graph_inv (h) : (f.inv h).graph = f.graph.relSymm := rel_ext fun _ _ => by simp; constructor <;> rintro rfl <;> simp
theorem isUnit_iff {f : L.Map ι ι} : IsUnit f ↔ Function.Bijective f := isUnit_iff_exists.trans
  ⟨fun ⟨g, a, b⟩ => Function.bijective_iff_has_inverse.2 ⟨g, DFunLike.congr_fun b, DFunLike.congr_fun a⟩, fun h => ⟨_, f.comp_inv h, f.inv_comp h⟩⟩

/-- `f.graph.relImage X`, as used in `Lin.Map.image_pi`, `Lin.Map.rk_image`. -/
def image (X : L.Sub ι) : L.Sub κ := f.graph.relImage X
/-- `f.graph.relPreimage Y`, as used in `Lin.Map.preimage_pi`, `Lin.Map.rk_preimage`. -/
def preimage (Y : L.Sub κ) : L.Sub ι := f.graph.relPreimage Y
/-- `f.preimage ⊥`, as used in `Lin.Map.rk_ker_add_range`, `Lin.Map.rk_exact`. -/
abbrev ker : L.Sub ι := f.preimage ⊥
/-- `f.image ⊤`, as used in `Lin.Map.rk_ker_add_range`, `Lin.Map.dist_graph`. -/
abbrev range : L.Sub κ := f.image ⊤

@[simp] theorem mem_image {f : L.Map ι κ} {X y} : y ∈ f.image X ↔ ∃ x ∈ X, f x = y := by simp [image]
@[simp] theorem mem_preimage {f : L.Map ι κ} {Y x} : x ∈ f.preimage Y ↔ f x ∈ Y := by simp [preimage]

variable (X X' : L.Sub ι) (Y Y' : L.Sub κ)

theorem gc : GaloisConnection f.image f.preimage := fun X Y => by simp [SetLike.le_def]
theorem image_le_iff {f : L.Map ι κ} {X Y} : f.image X ≤ Y ↔ X ≤ f.preimage Y := f.gc X Y
@[gcongr] theorem image_mono {X X'} (h : X ≤ X') : f.image X ≤ f.image X' := f.gc.monotone_l h
@[gcongr] theorem preimage_mono {Y Y'} (h : Y ≤ Y') : f.preimage Y ≤ f.preimage Y' := f.gc.monotone_u h
theorem image_sup : f.image (X ⊔ X') = f.image X ⊔ f.image X' := f.gc.l_sup
theorem preimage_inf : f.preimage (Y ⊓ Y') = f.preimage Y ⊓ f.preimage Y' := f.gc.u_inf
@[simp] theorem image_bot : f.image ⊥ = ⊥ := f.gc.l_bot
@[simp] theorem preimage_top : f.preimage ⊤ = ⊤ := f.gc.u_top
@[simp] theorem image_ofMat (f : Mat ι κ) : (ofMat f).image X = X.map f := by ext; simp
@[simp] theorem preimage_ofMat (f : Mat ι κ) : (ofMat f).preimage Y = Y.comap f := by ext; simp
@[simp] theorem image_one : image 1 X = X := by ext; simp
@[simp] theorem preimage_one : preimage 1 X = X := by ext; simp
@[simp] theorem image_zero : (0 : L.Map ι κ).image X = ⊥ := by rw [← ofMat_zero, image_ofMat, map_zero_mat]
@[simp] theorem image_comp : (g.comp f).image X = g.image (f.image X) := by ext; simp
@[simp] theorem preimage_comp (Z) : (g.comp f).preimage Z = f.preimage (g.preimage Z) := by ext; simp
theorem image_inf_preimage : f.image (X ⊓ f.preimage Y) = f.image X ⊓ Y := by ext; aesop
theorem image_preimage : f.image (f.preimage Y) = f.range ⊓ Y := by simp [← image_inf_preimage]
theorem preimage_image : f.preimage (f.image X) = X ⊔ f.ker := by
  ext x; simp only [mem_sup, ← eq_sub_iff_add_eq']; simp [sub_eq_zero, eq_comm (a := f x)]
theorem image_inv (h) : (f.inv h).image Y = f.preimage Y := by simp [image, preimage, graph_inv]
theorem preimage_inv (h) : (f.inv h).preimage X = f.image X := by simp [image, preimage, graph_inv]
theorem injective_iff : Function.Injective f ↔ f.ker = ⊥ := by simp [injective_iff_map_eq_zero', SetLike.ext_iff]
theorem surjective_iff : Function.Surjective f ↔ f.range = ⊤ := by simp [Function.Surjective, SetLike.ext_iff]
theorem image_add_le : (f + f').image X ≤ f.image X ⊔ f'.image X :=
  image_le_iff.2 fun x h => mem_preimage.2 (mem_sup.2 ⟨_, mem_image.2 ⟨x, h, rfl⟩, _, mem_image.2 ⟨x, h, rfl⟩, rfl⟩)

@[simp] theorem image_prod (g : L.Map ι' κ') (Y) : (f.prod g).image (X.prod Y) = (f.image X).prod (g.image Y) := by simp [image, graph_prod]
@[simp] theorem image_pi (f : α → L.Map ι κ) (X : α → L.Sub ι) : (pi f).image (.pi X) = .pi fun a => (f a).image (X a) := by
  ext x; simp only [mem_pi, mem_image]
  exact ⟨fun ⟨y, h, h'⟩ a => ⟨_, h a, by simp [← h']⟩, fun h => by choose y h h' using h; exact ⟨fun p => y p.1 p.2, h, by simp [h']⟩⟩
@[simp] theorem image_right : (f.right α).image (X.right α) = (f.image X).right α := image_pi ..
@[simp] theorem image_left : (f.left α).image (X.left α) = (f.image X).left α := by
  ext x; simp only [mem_left, mem_image]
  exact ⟨fun ⟨y, h, h'⟩ a => ⟨_, h a, by simp [← h']⟩, fun h => by choose y h h' using h; exact ⟨fun p => y p.2 p.1, h, by simp [h']⟩⟩
@[simp] theorem preimage_prod (g : L.Map ι' κ') (Z) : (f.prod g).preimage (Y.prod Z) = (f.preimage Y).prod (g.preimage Z) := by ext; simp
@[simp] theorem preimage_pi (f : α → L.Map ι κ) (Y : α → L.Sub κ) : (pi f).preimage (.pi Y) = .pi fun a => (f a).preimage (Y a) := by ext; simp
@[simp] theorem preimage_right : (f.right α).preimage (Y.right α) = (f.preimage Y).right α := preimage_pi ..
@[simp] theorem preimage_left : (f.left α).preimage (Y.left α) = (f.preimage Y).left α := by ext; simp

variable [Ranked L]

@[simp] theorem rk_graph : rk f.graph = Nat.card ι := by simp [← rk_map_fst_add f.graph]
theorem rk_exact : rk (X ⊓ f.ker) + rk (f.image X) = rk X := by simp [image, rk_relImage, ker, preimage, relPreimage_bot]
theorem rk_ker_add_range : rk f.ker + rk f.range = Nat.card ι := by simpa using f.rk_exact ⊤
theorem rk_image : rk (f.image X) = exc X f.ker := by rw [excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact X]
theorem rk_image_le : rk (f.image X) ≤ rk X := f.rk_image X ▸ excess_le_rk₂ ..
theorem rk_image_eq (h : Function.Injective f) : rk (f.image X) = rk X := by rw [rk_image, f.injective_iff.1 h, excess_bot₂]
theorem rk_preimage : rk (f.preimage Y) = Nat.card ι - exc f.range Y := by
  have h := f.rk_exact (f.preimage Y)
  rw [image_preimage, inf_eq_right.2 (f.preimage_mono bot_le)] at h; rw [excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_ker_add_range]
theorem excess_image_le₄ : exc (f.image X) (f.image X') ≤ exc X X' := (exc_relImage_le₂ ..).trans (by simp)
theorem excess_preimage_le₄ : exc (f.preimage Y) (f.preimage Y') ≤ exc Y Y' := (excess_relPreimage_le ..).trans (by simp)
theorem dist_image_le : dist (f.image X) (f.image X') ≤ dist X X' := (dist_relImage ..).trans (by simp)
theorem dist_preimage_le : dist (f.preimage Y) (f.preimage Y') ≤ dist Y Y' := (dist_relPreimage ..).trans (by simp)
@[fun_prop] theorem continuous_image : Continuous f.image := (LipschitzWith.mk_one (f.dist_image_le · ·)).continuous
@[fun_prop] theorem continuous_preimage : Continuous f.preimage := (LipschitzWith.mk_one (f.dist_preimage_le · ·)).continuous
theorem rk_image_add_le : rk ((f + f').image X) ≤ rk (f.image X) + rk (f'.image X) := (rk_mono (image_add_le f f' X)).trans (rk_sup_le ..)
theorem excess_image_le_rk_sub : exc (f.image X) (f'.image X) ≤ rk ((f - f').image X) := by
  have := excess_mono₃ (image_add_le (f - f') f' X) (le_refl (f'.image X))
  rw [sub_add_cancel] at this; grw [this, excess_sup_le₂, excess_self₃, add_zero, excess_le_rk₂]

theorem injective_iff_surjective (h : Nat.card ι = Nat.card κ) : Function.Injective f ↔ Function.Surjective f := by
  rw [injective_iff, surjective_iff, ← rk_eq_zero, ← rk_eq_card, ← h, ← f.rk_ker_add_range, right_eq_add]

theorem dist_graph : dist f.graph f'.graph = 2 * rk (f - f').range := by
  have h := rk_map_fst_add (f.graph ⊓ f'.graph)
  rw [comap_inf, graph_functional, bot_inf_eq, rk_bot, rk_inf_eq_dist f.graph, rk_graph, rk_graph,
    show (f.graph ⊓ f'.graph).map .fst = (f - f').ker by ext x; rw [mem_map_fst]; simp [sub_eq_zero, eq_comm (a := f' x)]] at h
  linarith [(f - f').rk_ker_add_range]

end
end Lin.Map
end GaussianFoundations
