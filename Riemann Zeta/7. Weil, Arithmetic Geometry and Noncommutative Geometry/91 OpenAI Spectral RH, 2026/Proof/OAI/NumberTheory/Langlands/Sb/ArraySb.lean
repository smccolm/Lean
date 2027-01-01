-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.CopiesIndex
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Array cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sb

open bipro

variable {C : Ac} [Abel C] {E : C}
  {I J K : Type*} [Finite I] [Finite J] [Finite K]
  {A : I → Type*} [∀ i, Finite (A i)]

theorem ext_tuple {X : I → C} {V W : Sb (bipro X)}
    (h : ∀ x, tuple x ∈ V ↔ tuple x ∈ W) : V = W :=
  ext fun x => by rw [← tuple_eta x]; exact h _

theorem ext_tuple₂ {X : (i : I) → A i → C} {V W : Sb (bipro fun i => bipro (X i))}
    (h : ∀ x : ∀ i j, El (X i j), tuple (fun i => tuple (x i)) ∈ V ↔
                                     tuple (fun i => tuple (x i)) ∈ W) :
    V = W := by
  apply ext_tuple
  intro x
  simpa only [tuple_eta] using h (fun i j => bipro.proj (X i) j (x i))

variable (V : Sb (copies I E))

/-- In array sb, `reindex` denotes `(copies.reindex E e).sub V`. See `Sb.tile_eq`, `Sb.mem_reindex`. -/
def reindex (e : I ≃ J) : Sb (copies J E) :=
  (copies.reindex E e).sub V

/-- In array sb, `pack` denotes `(copies.pack E e).sub (prodPi W)`. See `Sb.mem_pack`, `Score.ge_pack`. -/
def pack (W : ∀ i, Sb (copies (A i) E)) (e : K ≃ (Σ i, A i)) : Sb (copies K E) :=
  (copies.pack E e).sub (prodPi W)

/-- In array sb, `packProd` denotes `(copies.packProd E e).sub (prodPi W)`. See `Sb.mem_packProd`, `Sb.group_packProd`. -/
def packProd (W : J → Sb (copies I E)) (e : K ≃ J × I) : Sb (copies K E) :=
  (copies.packProd E e).sub (prodPi W)

/-- In array sb, `tile` denotes `packProd (fun _ => V) e`. See `Sb.tile_eq`, `Sb.mem_tile`. -/
def tile (e : K ≃ J × I) : Sb (copies K E) :=
  packProd (fun _ => V) e

/-- In array sb, `replicate` denotes `V.tile (Equiv.refl _)`. See `Sb.tile_eq`, `Sb.mem_replicate`. -/
def replicate (J : Type*) [Finite J] : Sb (copies (J × I) E) :=
  V.tile (Equiv.refl _)

/-- In array sb, `group` denotes `(copies.packProd E e).symm.sub V`. See `Sb.mem_group`, `Sb.group_tile`. -/
def group (e : I ≃ J × K) : Sb (copies J (copies K E)) :=
  (copies.packProd E e).symm.sub V

/-- In array sb, `mix` denotes `(copies.mix I X).sub (prodPi W)`. See `Sb.mem_mix`, `Score.ge_mix`. -/
def mix {X : J → C} (W : ∀ j, Sb (copies I (X j))) : Sb (copies I (bipro X)) :=
  (copies.mix I X).sub (prodPi W)

@[simp] theorem mem_reindex (e : I ≃ J) (x : J → El E) :
    tuple x ∈ V.reindex e ↔ tuple (fun i => x (e i)) ∈ V := by
  rw [reindex, IsoA.mem_sub, copies.reindex_inv_tuple]

@[simp] theorem mem_pack (W : ∀ i, Sb (copies (A i) E)) (e : K ≃ (Σ i, A i)) (x : K → El E) :
    tuple x ∈ pack W e ↔ ∀ i, tuple (fun j => x (e.symm ⟨i,j⟩)) ∈ W i := by
  rw [pack, IsoA.mem_sub, copies.pack_inv_tuple, tuple_mem_prodPi]

@[simp] theorem mem_packProd (W : J → Sb (copies I E)) (e : K ≃ J × I) (x : K → El E) :
    tuple x ∈ packProd W e ↔ ∀ j, tuple (fun i => x (e.symm (j,i))) ∈ W j := by
  rw [packProd, IsoA.mem_sub, copies.packProd_inv_tuple, tuple_mem_prodPi]

@[simp] theorem mem_tile (e : K ≃ J × I) (x : K → El E) :
    tuple x ∈ V.tile e ↔ ∀ j, tuple (fun i => x (e.symm (j,i))) ∈ V :=
  mem_packProd ..

@[simp] theorem mem_replicate (x : J × I → El E) :
    tuple x ∈ V.replicate J ↔ ∀ j, tuple (fun i => x (j,i)) ∈ V :=
  mem_tile ..

@[simp] theorem mem_group (e : I ≃ J × K) (x : J → K → El E) :
    tuple (fun j => tuple (x j)) ∈ V.group e ↔ tuple (fun i => x (e i).1 (e i).2) ∈ V := by
  rw [group, IsoA.mem_sub, IsoA.symm_inv, copies.packProd_hom_tuple]

@[simp] theorem mem_mix {X : J → C} (W : ∀ j, Sb (copies I (X j))) (x : I → ∀ j, El (X j)) :
    tuple (fun i => tuple (x i)) ∈ mix W ↔ ∀ j, tuple (fun i => x i j) ∈ W j := by
  rw [mix, IsoA.mem_sub, copies.mix_inv_tuple, tuple_mem_prodPi]

end OAI.NumberTheory.Langlands.Sb
