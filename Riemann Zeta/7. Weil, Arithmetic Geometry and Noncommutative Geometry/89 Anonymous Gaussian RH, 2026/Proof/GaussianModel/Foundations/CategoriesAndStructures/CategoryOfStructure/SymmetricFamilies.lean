-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.SymmetricSequences
import GaussianModel.Foundations.Sheaves.Slopes.Product

noncomputable section
namespace GaussianFoundations.Converse
open Lin.Sub Sheaf Function Equiv
open Shape (Map shift)
variable {L : Lin} [World L] [Sheaves L] {s t u : Shape} {T T' : Grade} {g : Perm Site} {ι κ : Type} [Finite ι] [Finite κ]

variable (L) in
/-- Structure for symmetric families with fields `fib`, `le_move`. See `Converse.Fam.gc`. -/
structure Fam (s : Shape) where
  /-- Field of `Fam` used by `Converse.Fam.fib_le`, `Converse.Fam.ext_fib`. -/
  fib (T : Grade) : L.Sheaf (s.Fib T)
  le_move {g : Perm Site} {T T' : Grade} (h : T.1.map (g • ·) = T'.1) : fib T' ≤ (move g (fib T)).reindex (shift h)

variable (L) in
/-- `∀ T, s.Fib T → (Core.lin L).M`, as used in `Converse.pull_id`, `Converse.Fam.def`. -/
abbrev Vec (s : Shape) := ∀ T, s.Fib T → (Core.lin L).M

/-- Construction for symmetric families used in `Converse.pull_id`, `Converse.pull_inl`. -/
def pull (p : Map s t) : Vec L t →+ Vec L s := ⟨⟨fun x T i => x T (p.fib T i), rfl⟩, fun _ _ => rfl⟩

/-- Construction for symmetric families used in `Converse.join_pull`, `Converse.join_zero`. -/
def join (x : Vec L s) (y : Vec L t) : Vec L (s.sum t) := fun T i =>
  i.1.rec (motive := fun i => (s.sum t).supp i = T.1 → _) (fun i h => x T ⟨i, h⟩) (fun i h => y T ⟨i, h⟩) i.2

@[simp] theorem pull_id (x : Vec L s) : pull .id x = x := rfl
@[simp] theorem pull_comp (q : Map t u) (p : Map s t) (x : Vec L u) : pull (q.comp p) x = pull p (pull q x) := rfl
@[simp] theorem pull_inl (x : Vec L s) (y : Vec L t) : pull .inl (join x y) = x := rfl
@[simp] theorem pull_inr (x : Vec L s) (y : Vec L t) : pull .inr (join x y) = y := rfl
@[simp] theorem join_pull (x : Vec L (s.sum t)) : join (pull .inl x) (pull .inr x) = x := by ext T ⟨_ | _, _⟩ <;> rfl
@[simp] theorem join_zero : join (0 : Vec L s) (0 : Vec L t) = 0 := join_pull 0

namespace Fam
variable {X Y : Fam L s} {x : Vec L s}

theorem fib_move (X : Fam L s) (h : T.1.map (g • ·) = T'.1) : X.fib T' = (move g (X.fib T)).reindex (shift h) := by
  have k : T'.1.map (g⁻¹ • ·) = T.1 := by simp [← h]
  refine (X.le_move h).antisymm ((reindex_mono ((move g).mono (X.le_move k))).trans ?_)
  rw [Lax.map_reindex, move_move_inv, reindex_reindex, show (shift k).trans (shift h) = .refl (s.Fib T') from
    Equiv.ext fun i => Subtype.ext (s.move_inv (g := g⁻¹) i), reindex_refl]

theorem lies (X : Fam L s) (T : Grade) : Lies (sites T.1) (X.fib T) := by
  refine (lies_iff ((T.1.finite_toSet.countable.biUnion fun b _ => Set.countable_range b).mono fun x h => by simpa [sites] using h)).2 fun g e => ?_
  have h : T.1.map (g • ·) = T.1.map id := Multiset.map_congr rfl fun b m => Embedding.ext fun n => e _ ⟨b, m, n, rfl⟩
  rw [Multiset.map_id] at h
  have := X.fib_move h
  rwa [show shift h = .refl (s.Fib T) from Equiv.ext fun i => Subtype.ext (s.move_fixed i (by rwa [i.2])), reindex_refl, eq_comm] at this

theorem fib_le (h : ∀ x : Vec L s, (∀ T, x T ∈ X.fib T) → ∀ T, x T ∈ Y.fib T) (T) : X.fib T ≤ Y.fib T := fun x m => by
  classical
  simpa using h (Pi.single T x) (fun T' => by obtain rfl | e := eq_or_ne T' T <;> simp [*]) T

instance : SetLike (Fam L s) (Vec L s) where
  coe X := {x | ∀ T, x T ∈ X.fib T}
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h => by congr; exact funext fun T => (fib_le h.le T).antisymm (fib_le h.ge T)

instance : PartialOrder (Fam L s) := .ofSetLike (Fam L s) (Vec L s)

instance : AddSubgroupClass (Fam L s) (Vec L s) where
  add_mem {X} _ _ h k T := add_mem (s := X.fib T) (h T) (k T)
  zero_mem X T := zero_mem (X.fib T)
  neg_mem {X} _ h T := neg_mem (s := X.fib T) (h T)

theorem mem_iff : x ∈ X ↔ ∀ T, x T ∈ X.fib T := .rfl
theorem le_iff : X ≤ Y ↔ ∀ T, X.fib T ≤ Y.fib T := ⟨fib_le, fun h _ m T => h T (m T)⟩
theorem ext_fib (h : ∀ T, X.fib T = Y.fib T) : X = Y := SetLike.ext (by simp [mem_iff, h])

instance : Lattice (Fam L s) where
  inf X Y := ⟨X.fib ⊓ Y.fib, fun h => by rw [Pi.inf_apply, Pi.inf_apply, Hom.map_inf, reindex_inf]; exact inf_le_inf (X.le_move h) (Y.le_move h)⟩
  sup X Y := ⟨X.fib ⊔ Y.fib, fun h => by rw [Pi.sup_apply, Pi.sup_apply, Hom.map_sup, reindex_sup]; exact sup_le_sup (X.le_move h) (Y.le_move h)⟩
  inf_le_left _ _ := le_iff.2 fun _ => inf_le_left
  inf_le_right _ _ := le_iff.2 fun _ => inf_le_right
  le_inf _ _ _ h k _ m T := ⟨h m T, k m T⟩
  le_sup_left _ _ := le_iff.2 fun _ => le_sup_left
  le_sup_right _ _ := le_iff.2 fun _ => le_sup_right
  sup_le _ _ _ h k := le_iff.2 fun T => sup_le (le_iff.1 h T) (le_iff.1 k T)

instance : BoundedOrder (Fam L s) where
  top := ⟨⊤, by simp⟩
  bot := ⟨⊥, by simp⟩
  le_top _ _ _ _ := trivial
  bot_le _ := le_iff.2 fun _ => bot_le

/-- Construction for symmetric families used in `Converse.Fam.map_id`, `Converse.Fam.fib_map`. -/
def map (p : Map s t) (X : Fam L t) : Fam L s := ⟨fun T => (X.fib T).map (.pull (p.fib T)), fun h => by
  rintro _ ⟨x, m, rfl⟩
  rw [Hom.map_map, mem_reindex]; exact ⟨_, mem_reindex.1 (X.le_move h m), by simp⟩⟩

/-- Construction for symmetric families used in `Converse.Fam.fib_comap`, `Converse.Fam.mem_comap`. -/
def comap (p : Map s t) (X : Fam L s) : Fam L t := ⟨fun T => (X.fib T).comap (.pull (p.fib T)), fun h x m => by simpa using X.le_move h m⟩

@[simp] theorem fib_inf : (X ⊓ Y).fib T = X.fib T ⊓ Y.fib T := rfl
@[simp] theorem fib_sup : (X ⊔ Y).fib T = X.fib T ⊔ Y.fib T := rfl
@[simp] theorem fib_top : (⊤ : Fam L s).fib T = ⊤ := rfl
@[simp] theorem fib_bot : (⊥ : Fam L s).fib T = ⊥ := rfl
theorem fib_map {p : Map t s} : (X.map p).fib T = (X.fib T).map (.pull (p.fib T)) := rfl
theorem fib_comap {p : Map s t} : (X.comap p).fib T = (X.fib T).comap (.pull (p.fib T)) := rfl

@[simp] theorem mem_inf : x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := forall_and
@[simp] theorem mem_top : x ∈ (⊤ : Fam L s) := fun _ => trivial
@[simp] theorem mem_bot : x ∈ (⊥ : Fam L s) ↔ x = 0 := funext_iff.symm
@[simp] theorem mem_comap {p : Map s t} {y} : y ∈ X.comap p ↔ pull p y ∈ X := by simp [mem_iff, comap, pull]

theorem mem_map {p : Map t s} {y} : y ∈ X.map p ↔ ∃ x ∈ X, pull p x = y := by
  simp only [mem_iff, fib_map, Lin.Sub.mem_map, Classical.skolem, forall_and, Mat.pull_app]
  exact exists_congr fun _ => .and .rfl funext_iff.symm

theorem mem_sup : x ∈ X ⊔ Y ↔ ∃ y ∈ X, x - y ∈ Y := by simp only [mem_iff, fib_sup, mem_sup_iff_sub, Classical.skolem, forall_and]; rfl

theorem gc (p : Map s t) : GaloisConnection (map (L := L) p) (comap p) := fun _ _ => by simp only [le_iff]; exact forall_congr' fun _ => map_le_iff
theorem pull_mem (p : Map t s) (h : x ∈ X) : pull p x ∈ X.map p := mem_map.2 ⟨x, h, rfl⟩
@[simp] theorem map_id : X.map .id = X := SetLike.ext (by simp [mem_map])

theorem fib_eq_bot (X : Fam L s) (h : s.bound ≤ T.card) : X.fib T = ⊥ := le_bot_iff.1 fun _ _ => funext (s.isEmpty h).elim

end Fam

/-- Structure for symmetric families with fields `of`, `exact`, `move`. See `Converse.Number.of_bot`. -/
structure Number (L : Lin) [World L] [Sheaves L] where
  /-- Field of `Number` used by `Converse.Number.of_bot`, `Converse.Number.of_grade`. -/
  of {ι : Type} [Finite ι] : L.Sheaf ι → ℝ
  exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : of (F ⊓ ker f) + of (F.map f) = of F
  move {ι κ : Type} [Finite ι] [Finite κ] (g : Perm Site) (e : ι ≃ κ) (F : L.Sheaf ι) : of ((move g F).reindex e) = of F

/-- Construction for symmetric families used in `Converse.rank_of_eq_rk_sat`, `Converse.rank_def`. -/
def rnk : Number L := ⟨fun F => rk (sat F), by simp [rk_exact], by simp⟩
/-- Construction for symmetric families used in `Converse.of_eq_height`, `Converse.hgt_size_prod`. -/
def hgt : Number L := ⟨height, height_exact, by simp⟩

@[simp] theorem rank_of_eq_rk_sat (F : L.Sheaf ι) : rnk.of F = rk (sat F) := rfl
@[simp] theorem of_eq_height (F : L.Sheaf ι) : hgt.of F = height F := rfl

namespace Number
variable (χ : Number L) {X Y : Fam L s}

/-- Construction for symmetric families used in `Converse.Number.size_eq`, `Converse.Number.size_sub`. -/
def size (X : Fam L s) : ℝ := total fun T => χ.of (X.fib T)

@[simp] theorem of_bot : χ.of (⊥ : L.Sheaf ι) = 0 := by simpa using χ.exact (1 : Mat ι ι) ⊥

theorem of_grade (X : Fam L s) (T : Grade) : χ.of (X.fib (grade T.card)) = χ.of (X.fib T) :=
  (Grade.exists_move (card_grade T.card)).elim fun g h => by rw [X.fib_move h, χ.move]

theorem size_eq (X : Fam L s) {N} (h : s.bound ≤ N) : χ.size X = ∑ n ∈ .range N, weight n * χ.of (X.fib (grade n)) :=
  total_eq fun T l => by rw [X.fib_eq_bot (h.trans l), of_bot]

theorem size_sub (X Y : Fam L s) : χ.size X - χ.size Y = total fun T => χ.of (X.fib T) - χ.of (Y.fib T) := by
  rw [total_eq (N := s.bound) fun T l => by simp [Fam.fib_eq_bot _ l], χ.size_eq X le_rfl, χ.size_eq Y le_rfl]; simp [NNReal.smul_def, mul_sub]

@[simp] theorem size_bot : χ.size (⊥ : Fam L s) = 0 := by simp [size, total]

theorem size_exact (p : Map t s) (X : Fam L s) : χ.size (X ⊓ .comap p ⊥) + χ.size (X.map p) = χ.size X := by
  simp only [χ.size_eq _ (le_max_left s.bound t.bound), χ.size_eq _ (le_max_right s.bound t.bound), ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (χ.exact ..)

theorem size_mono (h : ∀ T, χ.of (X.fib T) ≤ χ.of (Y.fib T)) : χ.size X ≤ χ.size Y := by
  rw [χ.size_eq X le_rfl, χ.size_eq Y le_rfl]; gcongr; exact h _

theorem le_of_size_le (h : ∀ T, χ.of (X.fib T) ≤ χ.of (Y.fib T)) (k : χ.size Y ≤ χ.size X) (T) : χ.of (Y.fib T) ≤ χ.of (X.fib T) := by
  obtain l | l := le_or_gt s.bound T.card
  · simp [Fam.fib_eq_bot _ l]
  contrapose! k
  rw [χ.size_eq X le_rfl, χ.size_eq Y le_rfl]
  refine Finset.sum_lt_sum (fun _ _ => by gcongr; exact h _) ⟨_, Finset.mem_range.2 l, ?_⟩
  rw [of_grade, of_grade]; exact mul_lt_mul_of_pos_left k (by unfold weight; positivity)

end Number

/-- `∃ X : Fam L s, ∀ x, x ∈ X ↔ P x`, as used in `Converse.Fam.def`, `Converse.Def.and`. -/
def Def (P : Vec L s → Prop) : Prop := ∃ X : Fam L s, ∀ x, x ∈ X ↔ P x

/-- Predicate for symmetric families used in `Converse.Def₂.app`, `Converse.Def₂.dom`. -/
def Def₂ (r : Vec L s → Vec L t → Prop) : Prop := Def (s := s.sum t) fun z => r (pull .inl z) (pull .inr z)

variable {P Q : Vec L s → Prop} {r : Vec L s → Vec L t → Prop}

theorem Fam.def (X : Fam L s) : Def (· ∈ X) := ⟨X, fun _ => .rfl⟩
theorem Def.and : Def P → Def Q → Def fun x => P x ∧ Q x := fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X ⊓ Y, by simp [h, k]⟩
theorem Def.app (h : Def P) (p : Map s t) : Def fun x => P (pull p x) := h.elim fun X h => ⟨X.comap p, by simp [h]⟩

theorem Def.sub (h : Def P) (p q : Map s t) : Def fun x => P (pull p x - pull q x) := h.elim fun X e =>
  ⟨⟨fun T => (X.fib T).comap (.pull (p.fib T) - .pull (q.fib T)), fun h x m => by simpa [Pi.sub_def] using X.le_move h m⟩, by simp [← e, Fam.mem_iff, pull]⟩

namespace Def₂

theorem app (h : Def₂ r) (p : Map s u) (q : Map t u) : Def fun x => r (pull p x) (pull q x) := Def.app h (p.elim q)
theorem flip (h : Def₂ r) : Def₂ fun y x => r x y := h.app .inr .inl

theorem dom : Def₂ r → Def fun x => ∃ y, r x y := fun ⟨X, h⟩ => ⟨X.map .inl, fun x => Fam.mem_map.trans
  ⟨fun ⟨z, m, e⟩ => e ▸ ⟨_, (h z).1 m⟩, fun ⟨y, m⟩ => ⟨join x y, (h _).2 m, rfl⟩⟩⟩

theorem comp {r' : Vec L t → Vec L u → Prop} (h : Def₂ r) (k : Def₂ r') : Def₂ fun x z => ∃ y, r x y ∧ r' y z :=
  dom (s := s.sum u) (r := fun w y => r (pull .inl w) y ∧ r' y (pull .inr w)) ((h.app (.comp .inl .inl) .inr).and (k.app .inr (.comp .inl .inr)))

theorem zero : Def₂ r → r 0 0 := fun ⟨X, h⟩ => (h 0).1 (zero_mem X)

theorem sub {x y x' y'} : Def₂ r → r x y → r x' y' → r (x - x') (y - y') := fun ⟨_, h⟩ a b =>
  (h _).1 (sub_mem ((h (join x y)).2 a) ((h (join x' y')).2 b))

theorem add {x y x' y'} (h : Def₂ r) (a : r x y) (b : r x' y') : r (x + x') (y + y') := by simpa using h.sub a (h.sub h.zero b)

end Def₂

theorem def_pull (p : Map t s) : Def₂ fun x y : Vec L _ => pull p x = y := by
  simpa [Def₂, sub_eq_zero] using (⊥ : Fam L t).def.sub (.comp .inl p) (.inr (s := s))

end GaussianFoundations.Converse
