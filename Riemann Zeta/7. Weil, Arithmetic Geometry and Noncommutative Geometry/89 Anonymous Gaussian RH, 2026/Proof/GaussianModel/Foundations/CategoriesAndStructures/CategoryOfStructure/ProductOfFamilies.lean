-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.SymmetricFamilies

noncomputable section
namespace GaussianFoundations.Converse
open Lin.Sub Sheaf Function Equiv
open Shape (Map shift split)
variable {L : Lin} [World L] [Sheaves L] {s t u v : Shape} {T : Grade} {α κ : Type} [Fintype α] [Finite κ]

theorem sigma_product {ι : α → Type} [∀ a, Finite (ι a)] {F : ∀ a, L.Sheaf (ι a)} {G : L.Sheaf κ} (h : ∀ a, Sheaf.Apart (F a) G) :
    sigma F ⊠ G = (sigma fun a => F a ⊠ G).reindex (sigmaProdDistrib ι κ).symm := by
  have k : Sheaf.Apart (sigma F) G := (ApartFrom G).sigma h
  have l : sigma F ⊠ G ≤ (sigma fun a => F a ⊠ G).reindex (sigmaProdDistrib ι κ).symm := fun x m => mem_reindex.2 <| mem_sigma.2 fun a => by
    rw [← map_pull_sigma F a, map_product _ k]; exact ⟨x, m, by simp⟩
  refine eq_of_le l (sat_eq_of_rk_le l ?_).ge ?_
  · simp [rk_product k, rk_product (h _), Finset.sum_mul]
  · simp [height_product k, height_product (h _), Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

namespace Fam
variable (X X' : Fam L s) (Y Y' : Fam L t) (Z : Fam L u)

theorem lies_compl (d : Split T) : Lies (sites d.1.1)ᶜ (Y.fib d.2) := Lies.compl (Y.lies _) (Good.disjoint (d.add ▸ T.2))
theorem apart (d : Split T) : Sheaf.Apart (X.fib d.1) (Y.fib d.2) := ⟨_, X.lies _, Y.lies_compl d⟩

/-- Construction for product of families used in `Converse.Fam.fib_prod`, `Converse.Fam.bot_prod`. -/
def prod : Fam L (s.prod t) := ⟨fun T => (sigma fun d : Split T => X.fib d.1 ⊠ Y.fib d.2).reindex split, fun {g T T'} h x m => by
  simp only [Lax.map_reindex, Lax.map_sigma, move_product, mem_reindex, mem_sigma] at m ⊢
  intro d
  have := m ⟨d.1.move g, d.2.move g, by simp [← h, ← d.add, Grade.move]⟩
  rwa [X.fib_move (T := d.1) (g := g) rfl, Y.fib_move (T := d.2) (g := g) rfl, reindex_product_left, reindex_product_right, mem_reindex, mem_reindex] at this⟩

theorem fib_prod : (X.prod Y).fib T = (sigma fun d : Split T => X.fib d.1 ⊠ Y.fib d.2).reindex split := rfl

@[simp] theorem bot_prod : (⊥ : Fam L s).prod Y = ⊥ := ext_fib (by simp [fib_prod])
@[simp] theorem prod_bot : X.prod (⊥ : Fam L t) = ⊥ := ext_fib (by simp [fib_prod])

theorem sup_prod : (X ⊔ X').prod Y = X.prod Y ⊔ X'.prod Y :=
  ext_fib (by simp [fib_prod, sup_product (X.apart Y _) (X'.apart Y _), sigma_sup, reindex_sup])

theorem prod_sup : X.prod (Y ⊔ Y') = X.prod Y ⊔ X.prod Y' :=
  ext_fib (by simp [fib_prod, product_sup (X.apart Y _) (X.apart Y' _), sigma_sup, reindex_sup])

theorem map_prod (p : Map u s) (q : Map v t) : (X.prod Y).map (p.prod q) = (X.map p).prod (Y.map q) := ext_fib fun T => by
  simp only [fib_map, fib_prod, map_product_map _ _ (X.apart Y _), sigma_map]
  ext x
  simp only [mem_reindex, Lin.Sub.mem_map, Mat.sigma_app, Mat.tens_app, Mat.pull_app]
  rw [(split (s := s) (t := t) (T := T)).injective.surjective_comp_right.exists]
  exact exists_congr fun y => .and .rfl split.surjective.injective_comp_right.eq_iff.symm

variable {X X' Y Y' Z}

@[gcongr] theorem prod_mono (h : X' ≤ X) (k : Y' ≤ Y) : X'.prod Y' ≤ X.prod Y := by
  rw [← sup_eq_right.2 h, ← sup_eq_right.2 k, sup_prod, prod_sup]; exact le_sup_left.trans le_sup_left

theorem mem_prod {z} : z ∈ X.prod Y ↔ ∀ T (d : Split T), (fun p => z T (split ⟨d, p⟩)) ∈ X.fib d.1 ⊠ Y.fib d.2 := by simp [mem_iff, fib_prod]

theorem swap_mem {z} (h : z ∈ X.prod Y) : pull .swap z ∈ Y.prod X := mem_prod.2 fun T d => by
  rw [product_comm, mem_reindex]; exact mem_prod.1 h T ⟨d.2, d.1, (add_comm ..).trans d.add⟩

theorem swap_mem_iff {z} : pull .swap z ∈ Y.prod X ↔ z ∈ X.prod Y := ⟨swap_mem, swap_mem⟩

theorem mem_triple {z} : z ∈ (X.prod Y).prod Z ↔ ∀ (T A B C : Grade) (h : A.1 + B.1 + C.1 = T.1),
    (fun p => z T ⟨((p.1.1.1, p.1.2.1), p.2.1), by simp [p.1.1.2, p.1.2.2, p.2.2, h]⟩) ∈ X.fib A ⊠ Y.fib B ⊠ Z.fib C := by
  refine mem_prod.trans (forall_congr' fun T => ?_)
  have a (d : Split T) (e : Split d.1) : Sheaf.Apart (X.fib e.1 ⊠ Y.fib e.2) (Z.fib d.2) := by
    rw [← map_pull_sigma (fun e : Split d.1 => X.fib e.1 ⊠ Y.fib e.2)]
    exact (ApartFrom _).map ((apart_reindex _).1 ((X.prod Y).apart Z d))
  simp only [fib_prod, reindex_product_left, sigma_product (a _), mem_reindex, mem_sigma]
  exact ⟨fun h A B C e => h (.of _ _ e) ⟨A, B, rfl⟩, fun h d e => h e.1 e.2 d.2 (by rw [e.add, d.add])⟩

theorem assoc_mem_iff {z} : pull .assoc z ∈ (X.prod Y).prod Z ↔ z ∈ X.prod (Y.prod Z) := by
  rw [← swap_mem_iff (z := z), mem_triple, mem_triple]
  have e A B C := (product_comm (Y.fib B ⊠ Z.fib C) (X.fib A)).trans (congrArg _ (product_assoc ..))
  refine ⟨fun h T B C A k => ?_, fun h T A B C k => ?_⟩
  · rw [e, mem_reindex, mem_reindex]; exact h T A B C ((add_rotate ..).trans k)
  · have := h T B C A ((add_rotate ..).symm.trans k); rwa [e, mem_reindex, mem_reindex] at this

theorem snd_mem_iff {x} : pull .snd x ∈ prod ⊤ X ↔ x ∈ X := by
  simp only [mem_prod, fib_top, top_product, mem_right]
  refine ⟨fun h T => h T (.of 0 T.1 (zero_add _)) ⟨(), rfl⟩, fun h T ⟨A, B, e⟩ i => ?_⟩
  obtain rfl : B = T := Grade.ext (by simpa [← show 0 = A.1 from i.2] using e)
  exact h B

theorem map_swap : (X.prod Y).map .swap = Y.prod X :=
  le_antisymm ((gc _).l_le fun _ h => mem_comap.2 (swap_mem h)) fun _ h => pull_mem .swap (swap_mem h)

theorem map_prodAssocInv : ((X.prod Y).prod Z).map .prodAssocInv = X.prod (Y.prod Z) :=
  le_antisymm ((gc _).l_le fun _ h => mem_comap.2 (assoc_mem_iff.1 h)) fun _ h => pull_mem .prodAssocInv (assoc_mem_iff.2 h)

theorem map_unit : (prod ⊤ X).map .unit = X :=
  le_antisymm ((gc _).l_le fun _ h => mem_comap.2 (snd_mem_iff.1 h)) fun _ h => pull_mem .unit (snd_mem_iff.2 h)

theorem mem_ker_prod {p : Map u s} {z} (h : z ∈ X.prod Y) (e : pull (p.prod .id) z = 0) : z ∈ (X ⊓ comap p ⊥).prod Y := mem_prod.2 fun T d => by
  have := inf_sheaf_product (X := ker (.pull (p.fib d.1))) (X.apart Y d) (by rw [sheaf_ker]; exact (comap p ⊥).apart Y d)
  rw [sheaf_ker] at this
  refine this.ge ⟨mem_prod.1 h T d, mem_left.2 fun k => ?_⟩
  rw [Lin.Sub.mem_comap, Mat.pull_app]; exact funext fun i => congrFun₂ e T (split ⟨d, i, k⟩)

theorem mem_of_pull_left {p : Map u s} {z} (h : z ∈ X.prod Y) (l : Z ≤ X.map p) (m : pull (p.prod .id) z ∈ Z.prod Y) : z ∈ (X ⊓ Z.comap p).prod Y := by
  have : (X ⊓ Z.comap p).map p = Z := ext_fib fun T => (map_inf_comap ..).trans (inf_eq_right.2 (le_iff.1 l T))
  obtain ⟨y, k, e⟩ := mem_map.1 (show pull (p.prod .id) z ∈ ((X ⊓ Z.comap p).prod Y).map (p.prod .id) by rwa [map_prod, this, map_id])
  have := mem_ker_prod (p := p) (sub_mem h (prod_mono inf_le_left le_rfl k)) (by simp [e])
  simpa using add_mem (prod_mono (inf_le_inf_left _ ((gc p).monotone_u bot_le)) le_rfl this) k

theorem mem_of_pull_right {p : Map u t} {z} (h : z ∈ X.prod Y) (l : Z ≤ Y.map p) (m : pull (.prod .id p) z ∈ X.prod Z) : z ∈ X.prod (Y ⊓ Z.comap p) :=
  swap_mem_iff.1 (mem_of_pull_left (swap_mem h) l (swap_mem m))

theorem exists_mem {x} (h : x ∈ X.fib T) : ∃ y ∈ X, y T = x := by
  classical exact ⟨Pi.single T x, fun T' => by obtain rfl | e := eq_or_ne T' T <;> simp [*], by simp⟩

theorem pull_add_pull {p q r : Map u t} (h : ∀ y ∈ Y, pull p y + pull q y = pull r y) {z} (m : z ∈ X.prod Y) :
    pull (.prod .id p) z + pull (.prod .id q) z = pull (.prod .id r) z := by
  ext T j; obtain ⟨⟨d, i, k⟩, rfl⟩ := split.surjective j
  obtain ⟨y, m, e⟩ := exists_mem (mem_right.1 (product_le_right _ _ (mem_prod.1 m T d)) i)
  have : y d.2 _ + y d.2 _ = y d.2 _ := congrFun₂ (h y m) d.2 k
  rwa [e] at this

/-- `∀ T, X.fib T ⊓ sheaf (sat (X'.fib T)) = X'.fib T`, as used in `Converse.Fam.Saturated.flat`, `Converse.law_grade`. -/
def Saturated (X' X : Fam L s) : Prop := ∀ T, X.fib T ⊓ sheaf (sat (X'.fib T)) = X'.fib T

theorem Saturated.flat (h : Saturated X' X) (l : Y' ≤ Y) {z} (a : z ∈ X.prod Y') (b : z ∈ X'.prod Y) : z ∈ X'.prod Y' :=
  swap_mem_iff.1 <| mem_prod.2 fun T d => by
    have k (Y : Fam L t) : Sheaf.Apart (Y.fib d.1) (sheaf (sat (X'.fib d.2))) := ⟨_, Y.lies _, lies_sheaf (Lies.on_sat (X'.lies_compl d))⟩
    have := product_inf_product (Y.apart X d) (Y'.apart X d) (k Y) (k Y') (le_iff.1 l _)
    rw [h] at this; exact this.le ⟨mem_prod.1 (swap_mem a) T d, mem_prod.1 (swap_mem b) T d⟩

end Fam
end GaussianFoundations.Converse
