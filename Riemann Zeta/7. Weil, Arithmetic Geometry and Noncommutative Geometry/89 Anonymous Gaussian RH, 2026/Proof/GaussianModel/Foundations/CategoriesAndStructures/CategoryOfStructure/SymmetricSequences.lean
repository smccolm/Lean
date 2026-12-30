-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sites.Supports

noncomputable section
namespace GaussianFoundations.Converse
open Function Equiv Finset
open scoped NNReal Nat

/-- `ℕ ↪ Site`, as used in `Converse.Good.map`, `Converse.Good.mono`. -/
abbrev Block := ℕ ↪ Site

instance : DecidableEq Block := Classical.decEq _

/-- Conditions for symmetric sequences with fields `nodup`, `eq`. See `Converse.Good.map`. -/
structure Good (T : Multiset Block) : Prop where
  nodup : T.Nodup
  eq : ∀ a ∈ T, ∀ b ∈ T, ∀ m n, a m = b n → a = b

theorem Good.mono {A T} (h : Good T) (l : A ≤ T) : Good A :=
  ⟨Multiset.nodup_of_le l h.1, fun a p b q => h.2 a (Multiset.mem_of_le l p) b (Multiset.mem_of_le l q)⟩

theorem Good.map {T} (h : Good T) (g : Perm Site) : Good (T.map (g • ·)) := ⟨h.1.map (MulAction.injective g), by
  simp only [Multiset.forall_mem_map_iff]; exact fun a p b q m n e => congrArg _ (h.2 a p b q m n (g.injective e))⟩

/-- Structure for symmetric sequences with fields `val`, `good`. See `Converse.total_eq`. -/
@[ext] structure Grade where
  /-- Field of `Grade` used by `Converse.Grade.exists_move`, `Converse.Shape.shift_val`. -/
  val : Multiset Block
  good : Good val

/-- `{x | ∃ b ∈ T, ∃ n, b n = x}`, as used in `Converse.Good.disjoint`, `Converse.Shape.move_fixed`. -/
def sites (T : Multiset Block) : Set Site := {x | ∃ b ∈ T, ∃ n, b n = x}

theorem Good.disjoint {A B} (h : Good (A + B)) : Disjoint (sites A) (sites B) := Set.disjoint_left.2 fun _ ⟨a, p, m, e⟩ ⟨b, q, n, e'⟩ =>
  Multiset.disjoint_left.1 (Multiset.disjoint_of_nodup_add h.1) p (h.2 a (by simp [p]) b (by simp [q]) m n (e.trans e'.symm) ▸ q)

namespace Grade

/-- `T.1.card`, as used in `Converse.Grade.exists_card`, `Converse.Grade.exists_move`. -/
abbrev card (T : Grade) : ℕ := T.1.card
/-- In the treatment of symmetric sequences, `move` denotes `⟨_, T.2.map g⟩`. -/
def move (g : Perm Site) (T : Grade) : Grade := ⟨_, T.2.map g⟩
/-- `⟨T.1, T.2.1⟩`, as used in `Converse.Split.equiv`. -/
def finset (T : Grade) : Finset Block := ⟨T.1, T.2.1⟩

theorem exists_card (n : ℕ) : ∃ T : Grade, T.card = n := by
  obtain ⟨u, i, -⟩ := Site.exists_new (ℕ × ℕ) Set.countable_empty
  let b k : Block := ⟨(u ⟨k, ·⟩), i.comp (Prod.mk_right_injective k)⟩
  have e {k l m n} (h : b k m = b l n) : k = l := congrArg Prod.fst (i h)
  exact ⟨⟨(Multiset.range n).map b, (Multiset.nodup_range n).map fun k l h => e (DFunLike.congr_fun h 0), by
    simp only [Multiset.forall_mem_map_iff]; exact fun _ _ _ _ _ _ h => congrArg b (e h)⟩, by simp [card]⟩

theorem exists_move {T T' : Grade} (h : T.card = T'.card) : ∃ g : Perm Site, T.1.map (g • ·) = T'.1 := by
  let e := equivOfCardEq (s := T.finset) (t := T'.finset) h
  have inj (T : Grade) : Injective fun p : T.finset × ℕ => p.1.1 p.2 := fun ⟨a, m⟩ ⟨b, n⟩ h => by
    obtain rfl := Subtype.ext (T.2.2 _ a.2 _ b.2 _ _ h); rw [a.1.injective (a₁ := m) h]
  obtain ⟨g, k⟩ := Site.exists_perm (u := fun p : T.finset × ℕ => p.1.1 p.2) (v := fun p => (e p.1).1 p.2)
    fun _ _ => (inj T).eq_iff.trans ((inj T').comp (e.injective.prodMap injective_id)).eq_iff.symm
  refine ⟨g, Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (T.2.map g).1).2 (Multiset.forall_mem_map_iff.2 fun b m => ?_)) (by simpa using h.ge)⟩
  rw [show g • b = e ⟨b, m⟩ from Embedding.ext fun n => k (⟨b, m⟩, n)]; exact (e _).2

end Grade

/-- `(Grade.exists_card n).choose`, as used in `Converse.card_grade`, `Converse.total_eq`. -/
def grade (n : ℕ) : Grade := (Grade.exists_card n).choose

@[simp] theorem card_grade (n : ℕ) : (grade n).card = n := (Grade.exists_card n).choose_spec

/-- Structure for symmetric sequences with fields `fst`, `snd`, `add`. See `Converse.total_split`. -/
@[ext] structure Split (T : Grade) where
  /-- Field of `Split` used by `Converse.total_split`, `Converse.Fam.apart`. -/
  fst : Grade
  /-- Field of `Split` used by `Converse.total_split`, `Converse.Fam.apart`. -/
  snd : Grade
  add : fst.1 + snd.1 = T.1

variable {T T' : Grade}

/-- Construction for symmetric sequences used in `Converse.Split.equiv`, `Converse.Shape.split`. -/
def Split.of (A B) (h : A + B = T.1) : Split T :=
  ⟨⟨A, T.2.mono (h ▸ Multiset.le_add_right ..)⟩, ⟨B, T.2.mono (h ▸ Multiset.le_add_left ..)⟩, h⟩

/-- Construction for symmetric sequences in terms of `Converse.Grade`, `Converse.Block`. -/
def Split.equiv : T.finset.powerset ≃ Split T where
  toFun A := .of A.1.1 _ (add_tsub_cancel_of_le (val_le_iff.2 (mem_powerset.1 A.2)))
  invFun d := ⟨d.1.finset, mem_powerset.2 (val_le_iff.1 ((Multiset.le_add_right ..).trans d.add.le))⟩
  right_inv d := Split.ext rfl (Grade.ext (by simp [of, Grade.finset, ← d.add]))

instance : Fintype (Split T) := .ofEquiv _ Split.equiv

variable {V : Type*} [AddCommMonoid V] [Module ℝ≥0 V]

/-- `(n ! : ℝ≥0)⁻¹`, as used in `Converse.total_eq`, `Converse.total_split`. -/
def weight (n : ℕ) : ℝ≥0 := (n ! : ℝ≥0)⁻¹
/-- `∑ᶠ n, weight n • c (grade n)`, as used in `Converse.total_eq`, `Converse.total_split`. -/
def total (c : Grade → V) : V := ∑ᶠ n, weight n • c (grade n)

theorem total_eq {c : Grade → V} {N : ℕ} (h : ∀ T : Grade, N ≤ T.card → c T = 0) : total c = ∑ n ∈ range N, weight n • c (grade n) :=
  finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun n m => by rw [h _ (by simpa using m), smul_zero])

theorem total_split (h : ℕ → ℕ → V) {M N : ℕ} (z : ∀ a b, M ≤ a ∨ N ≤ b → h a b = 0) :
    (total fun T => ∑ d : Split T, h d.1.card d.2.card) = ∑ a ∈ range M, ∑ b ∈ range N, (weight a * weight b) • h a b := by
  have e (T : Grade) : ∑ d : Split T, h d.1.card d.2.card = ∑ a ∈ range (T.card + 1), T.card.choose a • h a (T.card - a) := by
    refine .trans ?_ (sum_powerset_apply_card (x := T.finset) fun a => h a (T.card - a))
    rw [← sum_coe_sort T.finset.powerset, ← Split.equiv.sum_comp]
    exact sum_congr rfl fun A _ => congrArg _ (Multiset.card_sub (val_le_iff.2 (mem_powerset.1 A.2)))
  simp only [e]
  rw [total_eq (N := M + N) fun T l => sum_eq_zero fun a _ => by rw [z _ _ (by omega), smul_zero]]
  trans ∑ n ∈ range (M + N), ∑ a ∈ range (n + 1), (weight a * weight (n - a)) • h a (n - a)
  · simp only [card_grade, smul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun a m => ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul, Nat.cast_choose _ (mem_range_succ_iff.1 m)]; congr 1
    unfold weight; field_simp
  rw [sum_range_diag_flip _ fun a b => (weight a * weight b) • h a b]
  refine (sum_subset_zero_on_sdiff (by simp) (fun a m => sum_eq_zero fun b _ => ?_) fun a m => sum_subset (by grind) fun b _ m => ?_).symm
  all_goals rw [z _ _ (by grind), smul_zero]

/-- Shape in the construction of symmetric sequences. See `Converse.Shape.finite`. -/
inductive Shape | unit | block | sum (s t : Shape) | prod (s t : Shape)

namespace Shape

/-- Construction for symmetric sequences used in `Converse.Shape.card_lt`, `Converse.Shape.move_inv`. -/
@[reducible] def type : Shape → Type
  | unit => Unit
  | block => Block
  | sum s t => s.type ⊕ t.type
  | prod s t => s.type × t.type

instance : CoeSort Shape Type := ⟨type⟩

/-- Construction for symmetric sequences used in `Converse.Shape.supp_move`, `Converse.Shape.card_lt`. -/
@[simp] def supp : ∀ s : Shape, s → Multiset Block
  | unit => fun _ => 0
  | block => fun b => {b}
  | sum s t => Sum.elim s.supp t.supp
  | prod s t => fun p => s.supp p.1 + t.supp p.2

/-- Construction for symmetric sequences used in `Converse.Shape.move_inv`, `Converse.Shape.supp_move`. -/
@[simp] def move (g : Perm Site) : ∀ s : Shape, s ≃ s
  | unit => .refl _
  | block => MulAction.toPerm g
  | sum s t => (s.move g).sumCongr (t.move g)
  | prod s t => (s.move g).prodCongr (t.move g)

/-- Construction for symmetric sequences used in `Converse.Shape.card_lt`, `Converse.Shape.isEmpty`. -/
def bound : Shape → ℕ
  | unit => 1
  | block => 2
  | sum s t | prod s t => s.bound + t.bound

variable {s t u v : Shape} {g : Perm Site}

theorem card_lt (i : s) : (s.supp i).card < s.bound := by
  induction s with
  | sum s t h k => obtain i | i := i; exacts [(h i).trans_le le_self_add, (k i).trans_le le_add_self]
  | prod s t h k => exact (Multiset.card_add ..).trans_lt (add_lt_add (h _) (k _))
  | _ => simp [bound]

theorem supp_move (i : s) : s.supp (s.move g i) = (s.supp i).map (g • ·) := by
  induction s with
  | sum s t h k => obtain i | i := i; exacts [h i, k i]
  | _ => simp [*]

theorem move_inv (i : s) : s.move g⁻¹ (s.move g i) = i := by
  induction s with
  | sum s t h k => cases i <;> simp [*]
  | prod s t h k => exact Prod.ext (h _) (k _)
  | _ => simp

theorem move_fixed (i : s) (e : ∀ x ∈ sites (s.supp i), g x = x) : s.move g i = i := by
  replace e : ∀ b ∈ s.supp i, g • b = b := fun b m => Embedding.ext fun n => e _ ⟨b, m, n, rfl⟩
  induction s with
  | sum s t h k => obtain i | i := i; exacts [congrArg _ (h i e), congrArg _ (k i e)]
  | prod s t h k => exact Prod.ext (h _ fun b m => e b (by simp [m])) (k _ fun b m => e b (by simp [m]))
  | _ => simp_all

/-- `{i : s // s.supp i = T.1}`, as used in `Converse.Shape.finite`, `Converse.Shape.isEmpty`. -/
abbrev Fib (s : Shape) (T : Grade) := {i : s // s.supp i = T.1}

/-- Construction for symmetric sequences used in `Converse.fib_tensor`, `Converse.Fam.fib_prod`. -/
def split : (Σ d : Split T, s.Fib d.1 × t.Fib d.2) ≃ (s.prod t).Fib T where
  toFun p := ⟨(p.2.1, p.2.2), by simp [p.2.1.2, p.2.2.2, p.1.add]⟩
  invFun p := ⟨.of _ _ p.2, ⟨p.1.1, rfl⟩, p.1.2, rfl⟩
  left_inv := by rintro ⟨⟨⟨A, _⟩, ⟨B, _⟩, _⟩, ⟨i, (rfl : _ = A)⟩, k, (rfl : _ = B)⟩; rfl

instance finite : Finite (s.Fib T) := by
  induction s generalizing T with
  | unit => exact Subtype.finite
  | block => exact @Finite.of_subsingleton _ ⟨fun a b => Subtype.ext (by simpa using a.2.trans b.2.symm)⟩
  | sum s t h k => exact .of_equiv (s.Fib T ⊕ t.Fib T) (subtypeSum (p := fun i => (s.sum t).supp i = T.1)).symm
  | prod s t h k => exact .of_equiv _ split

instance : Finite (unit.Fib T) := unit.finite
instance : Finite (block.Fib T) := block.finite
instance : Finite ((s.sum t).Fib T) := (s.sum t).finite
instance : Finite ((s.prod t).Fib T) := (s.prod t).finite

theorem isEmpty (h : s.bound ≤ T.card) : IsEmpty (s.Fib T) := ⟨fun i => (card_lt i.1).not_ge (by rwa [i.2])⟩

/-- Construction for symmetric sequences used in `Converse.Shape.shift_val`, `Converse.Shape.Map.shift_fib`. -/
def shift (h : T.1.map (g • ·) = T'.1) : s.Fib T ≃ s.Fib T' :=
  (s.move g).subtypeEquiv fun i => by rw [supp_move, ← h, (Multiset.map_injective (MulAction.injective g)).eq_iff]

@[simp] theorem shift_val (h : T.1.map (g • ·) = T'.1) (i : s.Fib T) : (shift h i).1 = s.move g i := rfl

/-- Structure for symmetric sequences with fields `toFun`, `supp`, `move`. See `Converse.Shape.Map.shift_fib`. -/
structure Map (s t : Shape) where
  /-- Field of `Map` used by `Converse.Shape.Map.fib`, `Converse.Shape.Map.comp`. -/
  toFun : s → t
  supp (i) : t.supp (toFun i) = s.supp i
  move (g : Perm Site) (i) : t.move g (toFun i) = toFun (s.move g i)

namespace Map

/-- Construction for symmetric sequences used in `Converse.pull_id`, `Converse.id_selects`. -/
def id : Map s s := ⟨fun i => i, fun _ => rfl, fun _ _ => rfl⟩
/-- Construction for symmetric sequences used in `Converse.pull_comp`, `Converse.Arrow.Selects.comp`. -/
def comp (q : Map t u) (p : Map s t) : Map s u := ⟨fun i => q.1 (p.1 i), by simp [q.supp, p.supp], by simp [q.move, p.move]⟩
/-- Construction for symmetric sequences used in `Converse.pull_inl`, `Converse.spans`. -/
def inl : Map s (s.sum t) := ⟨.inl, fun _ => rfl, fun _ _ => rfl⟩
/-- Construction for symmetric sequences used in `Converse.pull_inr`, `Converse.spans`. -/
def inr : Map t (s.sum t) := ⟨.inr, fun _ => rfl, fun _ _ => rfl⟩
/-- Construction for symmetric sequences used in `Converse.exists_spans`. -/
def elim (p : Map s u) (q : Map t u) : Map (s.sum t) u := ⟨Sum.elim p.1 q.1, Sum.rec p.supp q.supp, fun g => Sum.rec (p.move g) (q.move g)⟩
/-- Construction for symmetric sequences used in `Converse.Fam.map_prod`, `Converse.Fam.mem_ker_prod`. -/
def prod (p : Map s u) (q : Map t v) : Map (s.prod t) (u.prod v) :=
  ⟨fun i => (p.1 i.1, q.1 i.2), by simp [q.supp, p.supp], by simp [q.move, p.move]⟩
/-- Construction for symmetric sequences used in `Converse.exists_swap`, `Converse.Fam.swap_mem`. -/
def swap : Map (s.prod t) (t.prod s) := ⟨Prod.swap, fun _ => add_comm _ _, fun _ _ => rfl⟩
/-- Construction for symmetric sequences used in `Converse.exists_assoc`, `Converse.Fam.assoc_mem_iff`. -/
def assoc : Map ((s.prod t).prod u) (s.prod (t.prod u)) := ⟨fun i => (i.1.1, i.1.2, i.2), fun _ => (add_assoc _ _ _).symm, fun _ _ => rfl⟩
/-- Construction for symmetric sequences used in `Converse.Fam.map_prodAssocInv`, `Converse.exists_assoc`. -/
def prodAssocInv : Map (s.prod (t.prod u)) ((s.prod t).prod u) := ⟨fun i => ((i.1, i.2.1), i.2.2), fun _ => add_assoc _ _ _, fun _ _ => rfl⟩
/-- Construction for symmetric sequences used in `Converse.Fam.map_unit`, `Converse.exists_unitor`. -/
def unit : Map s (unit.prod s) := ⟨((), ·), fun _ => zero_add _, fun _ _ => rfl⟩
/-- Construction for symmetric sequences used in `Converse.Fam.snd_mem_iff`, `Converse.exists_unitor`. -/
def snd : Map (Shape.unit.prod s) s := ⟨Prod.snd, fun _ => (zero_add _).symm, fun _ _ => rfl⟩

/-- `⟨p.1 i, (p.supp i).trans i.2⟩`, as used in `Converse.Shape.Map.shift_fib`, `Converse.Fam.fib_map`. -/
def fib (p : Map s t) (T : Grade) (i : s.Fib T) : t.Fib T := ⟨p.1 i, (p.supp i).trans i.2⟩

@[simp] theorem shift_fib (p : Map s t) (h : T.1.map (g • ·) = T'.1) (i) : shift h (p.fib T i) = p.fib T' (shift h i) := Subtype.ext (p.move ..)

end Map
end Shape
end GaussianFoundations.Converse
