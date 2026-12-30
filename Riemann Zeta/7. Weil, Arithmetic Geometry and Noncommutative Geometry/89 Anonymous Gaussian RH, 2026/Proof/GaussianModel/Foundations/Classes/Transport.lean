-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.GraphMaps

noncomputable section
namespace GaussianFoundations
open Lin.Map
variable {L L' : Lin} {ι ι' κ κ' μ α β : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] [Finite μ] [Finite α] [Finite β]
variable {P Q : Class L} {f f' : L.Map ι κ} {g : L.Map κ μ} {X : L.Sub ι} {Y : L.Sub κ}

theorem Lin.Map.add_eq (f f' : L.Map ι κ) : f + f' = (ofMat (.fst + .snd)).comp (f.pair f') := by ext; simp
theorem Lin.Map.zsmul_eq (n : ℤ) (f : L.Map ι κ) : n • f = (ofMat (n • 1)).comp f := by ext; simp

/-- `P f.graph`, as used in `Class.HasMap.pi`, `Class.HasMap.top`. -/
def Class.HasMap (P : Class L) (f : L.Map ι κ) : Prop := P f.graph

namespace Class.HasMap

theorem mono (h : P.HasMap f) (l : P ≤ Q) : Q.HasMap f := l h
@[simp] theorem top : (⊤ : Class L).HasMap f := trivial
theorem image (h : P.HasMap f) (x : P X) : P (f.image X) := P.relImage h x
theorem preimage (h : P.HasMap f) (y : P Y) : P (f.preimage Y) := P.relPreimage h y
@[simp] theorem ofMat (m : Mat ι κ) : P.HasMap (ofMat m) := by simp [HasMap, graph_ofMat]
theorem comp (h : P.HasMap g) (h' : P.HasMap f) : P.HasMap (g.comp f) := by rw [HasMap, graph_comp]; exact P.relComp h h'
theorem prod {g : L.Map ι' κ'} (h : P.HasMap f) (h' : P.HasMap g) : P.HasMap (f.prod g) := by rw [HasMap, graph_prod]; exact P.relProd h h'
theorem inv (h : P.HasMap f) (b) : P.HasMap (f.inv b) := by rw [HasMap, graph_inv]; exact P.relSymm h
theorem tuple {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : P.HasMap (tuple f) := by
  rw [HasMap, graph_tuple]; exact P.inter fun a => P.comap (h a)
theorem pair {g : L.Map ι μ} (h : P.HasMap f) (h' : P.HasMap g) : P.HasMap (f.pair g) := (h.prod h').comp (ofMat _)
theorem copair {g : L.Map μ κ} (h : P.HasMap f) (h' : P.HasMap g) : P.HasMap (f.copair g) := (ofMat _).comp (h.prod h')
theorem pi {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : P.HasMap (.pi f) := tuple fun a => (h a).comp (ofMat _)
theorem cotuple {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : P.HasMap (.cotuple f) := (ofMat _).comp (pi h)
theorem matrix {f : β → α → L.Map ι κ} (h : ∀ b a, P.HasMap (f b a)) : P.HasMap (.matrix f) := tuple fun b => cotuple (h b)
theorem right (h : P.HasMap f) : P.HasMap (f.right α) := pi fun _ => h
theorem left (h : P.HasMap f) : P.HasMap (f.left α) := (ofMat _).comp (h.right.comp (ofMat _))
@[simp] theorem zero : P.HasMap (0 : L.Map ι κ) := ofMat_zero (L := L) (ι := ι) (κ := κ) ▸ ofMat 0
@[simp] theorem one : P.HasMap (1 : L.Map ι ι) := ofMat_one (L := L) (ι := ι) ▸ ofMat 1
theorem add (h : P.HasMap f) (h' : P.HasMap f') : P.HasMap (f + f') := add_eq f f' ▸ (ofMat _).comp (h.pair h')
theorem zsmul (h : P.HasMap f) (n : ℤ) : P.HasMap (n • f) := zsmul_eq n f ▸ (ofMat _).comp h
theorem neg (h : P.HasMap f) : P.HasMap (-f) := by simpa using h.zsmul (-1)
theorem sub (h : P.HasMap f) (h' : P.HasMap f') : P.HasMap (f - f') := sub_eq_add_neg f f' ▸ h.add h'.neg
theorem sum {β : Type*} {s : Finset β} {f : β → L.Map ι κ} (h : ∀ a ∈ s, P.HasMap (f a)) : P.HasMap (∑ a ∈ s, f a) :=
  Finset.sum_induction f P.HasMap (fun _ _ => add) zero h

end Class.HasMap

/-- Construction for transport used in `Class.mem_subring`. -/
def Class.subring (P : Class L) (ι : Type) [Finite ι] : Subring (L.Map ι ι) where
  carrier := {f | P.HasMap f}
  mul_mem' := HasMap.comp
  one_mem' := HasMap.one
  add_mem' := HasMap.add
  zero_mem' := HasMap.zero
  neg_mem' := HasMap.neg

@[simp] theorem Class.mem_subring {f : L.Map ι ι} : f ∈ P.subring ι ↔ P.HasMap f := .rfl

namespace PHom
variable (φ : PHom P L')

open Classical in
/-- Construction for transport used in `PHom.onMap_pi`, `PHom.onMap_one`. -/
def onMap (f : L.Map ι κ) : L'.Map ι κ :=
  if h : P.HasMap f then .ofGraph (φ f.graph) (by rw [← φ.map_map _ h]; simp) (by rw [← φ.map_comap _ h]; simp) else 0

theorem graph_onMap (h : P.HasMap f) : (φ.onMap f).graph = φ f.graph := by simp [onMap, h]
@[simp] theorem map_image (h : P.HasMap f) (x : P X) : φ (f.image X) = (φ.onMap f).image (φ X) := by
  rw [image, φ.map_relImage h x, ← φ.graph_onMap h]; rfl
@[simp] theorem map_preimage (h : P.HasMap f) (y : P Y) : φ (f.preimage Y) = (φ.onMap f).preimage (φ Y) := by
  rw [Lin.Map.preimage, φ.map_relPreimage h y, ← φ.graph_onMap h]; rfl
@[simp] theorem onMap_ofMat (m : Mat ι κ) : φ.onMap (ofMat m) = ofMat m := graph_injective (by simp [graph_onMap, graph_ofMat])
@[simp] theorem onMap_comp (h : P.HasMap g) (h' : P.HasMap f) : φ.onMap (g.comp f) = (φ.onMap g).comp (φ.onMap f) :=
  graph_injective (by simp only [graph_onMap, graph_comp, h, h', h.comp h', φ.map_relComp h h'])
@[simp] theorem onMap_prod {g : L.Map ι' κ'} (h : P.HasMap f) (h' : P.HasMap g) : φ.onMap (f.prod g) = (φ.onMap f).prod (φ.onMap g) :=
  graph_injective (by simp only [graph_onMap, graph_prod, h, h', h.prod h', φ.map_relProd h h'])
@[simp] theorem onMap_tuple {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : φ.onMap (tuple f) = tuple fun a => φ.onMap (f a) :=
  graph_injective (by simp only [graph_onMap, graph_tuple, h, Class.HasMap.tuple h, φ.map_inter fun a => P.comap (f := .prod 1 (.pull (a, ·))) (h a), φ.map_comap _ (h _)])
@[simp] theorem onMap_pair {g : L.Map ι μ} (h : P.HasMap f) (h' : P.HasMap g) : φ.onMap (f.pair g) = (φ.onMap f).pair (φ.onMap g) := by
  simp [pair, h, h', h.prod h']
@[simp] theorem onMap_copair {g : L.Map μ κ} (h : P.HasMap f) (h' : P.HasMap g) : φ.onMap (f.copair g) = (φ.onMap f).copair (φ.onMap g) := by
  simp [copair, h, h', h.prod h']
@[simp] theorem onMap_pi {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : φ.onMap (pi f) = pi fun a => φ.onMap (f a) := by
  simp [pi, h, Class.HasMap.comp]
@[simp] theorem onMap_cotuple {f : α → L.Map ι κ} (h : ∀ a, P.HasMap (f a)) : φ.onMap (cotuple f) = cotuple fun a => φ.onMap (f a) := by
  simp [cotuple, h, Class.HasMap.pi]
@[simp] theorem onMap_matrix {f : β → α → L.Map ι κ} (h : ∀ b a, P.HasMap (f b a)) : φ.onMap (matrix f) = matrix fun b a => φ.onMap (f b a) := by
  simp [matrix, h, Class.HasMap.cotuple]
@[simp] theorem onMap_right (h : P.HasMap f) : φ.onMap (f.right α) = (φ.onMap f).right α := φ.onMap_pi fun _ => h
@[simp] theorem onMap_left (h : P.HasMap f) : φ.onMap (f.left α) = (φ.onMap f).left α := by simp [left, h, h.right, Class.HasMap.comp]
@[simp] theorem onMap_zero : φ.onMap (0 : L.Map ι κ) = 0 := by simpa only [ofMat_zero] using φ.onMap_ofMat (0 : Mat ι κ)
@[simp] theorem onMap_one : φ.onMap (1 : L.Map ι ι) = 1 := by simpa only [ofMat_one] using φ.onMap_ofMat (1 : Mat ι ι)
@[simp] theorem onMap_add (h : P.HasMap f) (h' : P.HasMap f') : φ.onMap (f + f') = φ.onMap f + φ.onMap f' := by simp [add_eq, h, h', h.pair h']
@[simp] theorem onMap_zsmul (h : P.HasMap f) (n : ℤ) : φ.onMap (n • f) = n • φ.onMap f := by simp [zsmul_eq, h]
@[simp] theorem onMap_neg (h : P.HasMap f) : φ.onMap (-f) = -φ.onMap f := by simpa only [neg_one_zsmul] using φ.onMap_zsmul h (-1)
@[simp] theorem onMap_sub (h : P.HasMap f) (h' : P.HasMap f') : φ.onMap (f - f') = φ.onMap f - φ.onMap f' := by
  simp [sub_eq_add_neg, h, h', h'.neg]

theorem onMap_bijective (h : P.HasMap f) (b : Function.Bijective f) : Function.Bijective (φ.onMap f) := by
  simp only [Function.Bijective, injective_iff, surjective_iff] at *
  exact ⟨by simpa [h] using congrArg (fun X => φ X) b.1, by simpa [h] using congrArg (fun X => φ X) b.2⟩
@[simp] theorem onMap_inv (h : P.HasMap f) (b) : φ.onMap (f.inv b) = (φ.onMap f).inv (φ.onMap_bijective h b) :=
  graph_injective (by simp only [graph_onMap, graph_inv, h, h.inv b, φ.map_relSymm h])

theorem onMap_eq_self (φ : PHom P L) (h : P.HasMap f) (e : φ f.graph = f.graph) : φ.onMap f = f := graph_injective ((φ.graph_onMap h).trans e)

end PHom

namespace Hom
variable (φ : Hom L L')

/-- `(φ.toPHom ⊤).onMap f`, as used in `Hom.onMap_pi`, `Hom.onMap_mul`. -/
def onMap (f : L.Map ι κ) : L'.Map ι κ := (φ.toPHom ⊤).onMap f

@[simp] theorem map_graph : φ f.graph = (φ.onMap f).graph := ((φ.toPHom ⊤).graph_onMap .top).symm
@[simp] theorem map_image : φ (f.image X) = (φ.onMap f).image (φ X) := by simp [image]
@[simp] theorem map_preimage : φ (f.preimage Y) = (φ.onMap f).preimage (φ Y) := by simp [preimage]
@[simp] theorem onMap_ofMat (m : Mat ι κ) : φ.onMap (ofMat m) = ofMat m := by simp [onMap]
@[simp] theorem onMap_comp : φ.onMap (g.comp f) = (φ.onMap g).comp (φ.onMap f) := by simp [onMap]
@[simp] theorem onMap_mul {f g : L.Map ι ι} : φ.onMap (g * f) = φ.onMap g * φ.onMap f := φ.onMap_comp
@[simp] theorem onMap_prod {g : L.Map ι' κ'} : φ.onMap (f.prod g) = (φ.onMap f).prod (φ.onMap g) := by simp [onMap]
@[simp] theorem onMap_pair {g : L.Map ι μ} : φ.onMap (f.pair g) = (φ.onMap f).pair (φ.onMap g) := by simp [onMap]
@[simp] theorem onMap_copair {g : L.Map μ κ} : φ.onMap (f.copair g) = (φ.onMap f).copair (φ.onMap g) := by simp [onMap]
@[simp] theorem onMap_tuple {f : α → L.Map ι κ} : φ.onMap (tuple f) = tuple fun a => φ.onMap (f a) := by simp [onMap]
@[simp] theorem onMap_cotuple {f : α → L.Map ι κ} : φ.onMap (cotuple f) = cotuple fun a => φ.onMap (f a) := by simp [onMap]
@[simp] theorem onMap_pi {f : α → L.Map ι κ} : φ.onMap (pi f) = pi fun a => φ.onMap (f a) := by simp [onMap]
@[simp] theorem onMap_matrix {f : β → α → L.Map ι κ} : φ.onMap (matrix f) = matrix fun b a => φ.onMap (f b a) := by simp [onMap]
@[simp] theorem onMap_right : φ.onMap (f.right α) = (φ.onMap f).right α := by simp [onMap]
@[simp] theorem onMap_left : φ.onMap (f.left α) = (φ.onMap f).left α := by simp [onMap]
@[simp] theorem onMap_zero : φ.onMap (0 : L.Map ι κ) = 0 := by simp [onMap]
@[simp] theorem onMap_one : φ.onMap (1 : L.Map ι ι) = 1 := by simp [onMap]
@[simp] theorem onMap_add : φ.onMap (f + f') = φ.onMap f + φ.onMap f' := by simp [onMap]
@[simp] theorem onMap_sub : φ.onMap (f - f') = φ.onMap f - φ.onMap f' := by simp [onMap]
@[simp] theorem onMap_neg : φ.onMap (-f) = -φ.onMap f := by simp [onMap]
@[simp] theorem onMap_zsmul (n : ℤ) : φ.onMap (n • f) = n • φ.onMap f := by simp [onMap]
@[simp] theorem onMap_sum {β : Type*} (s : Finset β) (f : β → L.Map ι κ) : φ.onMap (∑ a ∈ s, f a) = ∑ a ∈ s, φ.onMap (f a) := by
  induction s using Finset.cons_induction <;> simp [*]
theorem onMap_bijective (b : Function.Bijective f) : Function.Bijective (φ.onMap f) := PHom.onMap_bijective _ .top b
@[simp] theorem onMap_inv (b) : φ.onMap (f.inv b) = (φ.onMap f).inv (φ.onMap_bijective b) := PHom.onMap_inv _ .top b

/-- Construction for transport used in `Hom.onEnd_apply`. -/
def onEnd (ι : Type) [Finite ι] : L.Map ι ι →+* L'.Map ι ι := ⟨⟨⟨φ.onMap, φ.onMap_one⟩, fun _ _ => φ.onMap_mul⟩, φ.onMap_zero, fun _ _ => φ.onMap_add⟩

@[simp] theorem onEnd_apply (f : L.Map ι ι) : φ.onEnd ι f = φ.onMap f := rfl

end Hom

theorem Emb.onMap_injective [Ranked L] [Ranked L'] (φ : Emb L L') : Function.Injective (φ.onMap : L.Map ι κ → _) :=
  fun f g h => graph_injective (φ.eq_iff.1 (by simp [h]))

end GaussianFoundations
