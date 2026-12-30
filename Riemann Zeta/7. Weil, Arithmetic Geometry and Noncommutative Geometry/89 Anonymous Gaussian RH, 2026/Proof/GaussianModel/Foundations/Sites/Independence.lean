-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sites.Supports
import GaussianModel.Foundations.Classes.Metric
import GaussianModel.Foundations.Sites.Product

noncomputable section
namespace GaussianFoundations
open Lin.Sub Equiv
variable {L : Lin} {ι κ μ : Type} {α β : Type*} [Finite ι] [Finite κ] [Finite μ] {S T : Set Site}
  {X X' : L.Sub ι} {Y Y' : L.Sub κ} {Q Q' R R' : L.Sub Unit}

theorem tens_inf_tens (X X' : L.Sub ι) (Y Y' : L.Sub κ) : X.tens Y ⊓ X'.tens Y' = (X ⊓ X').tens (Y ⊓ Y') := (tens_inf ..).symm
theorem comap_inf_pow (X : L.Sub ι) (Q : L.Sub Unit) (f : Mat κ ι) : X.comap f ⊓ Q.pow κ = (X ⊓ Q.pow ι).comap f ⊓ Q.pow κ := by
  rw [comap_inf, inf_assoc, inf_eq_right.2 (pow_le_comap Q f)]
theorem comap_tens (X : L.Sub ι) (Y : L.Sub κ) (f : Mat μ ι) : (X.comap f).tens Y = (X.tens Y).comap (f.left κ) ⊓ Y.right μ := by
  rw [tens, tens, comap_inf, inf_assoc, inf_eq_right.2 (right_le_comap Y f), left_comap]
theorem tens_comap (X : L.Sub ι) (Y : L.Sub κ) (f : Mat μ κ) : X.tens (Y.comap f) = X.left μ ⊓ (X.tens Y).comap (f.right ι) := by
  rw [tens, tens, comap_inf, ← inf_assoc, inf_eq_left.2 (left_le_comap X f), right_comap]
theorem tens_inf_ker_left (X : L.Sub ι) (Y : L.Sub κ) (f : Mat ι μ) : X.tens Y ⊓ ker (f.left κ) = (X ⊓ ker f).tens Y := by
  simp only [tens, left_inf, left_comap, left_bot]; exact inf_right_comm ..
theorem tens_inf_ker_right (X : L.Sub ι) (Y : L.Sub κ) (f : Mat κ μ) : X.tens Y ⊓ ker (f.right ι) = X.tens (Y ⊓ ker f) := by
  simp only [tens, right_inf, right_comap, right_bot]; exact inf_assoc ..

section
variable [Sited L]

/-- `∃ S, On S X ∧ On Sᶜ Y`, as used in `rk_tens`, `On.indep`. -/
def Indep (X : L.Sub ι) (Y : L.Sub κ) : Prop := ∃ S, On S X ∧ On Sᶜ Y

theorem On.indep_compl (hX : On S X) (hY : On Sᶜ Y) : Indep X Y := ⟨S, hX, hY⟩
theorem On.indep (hX : On S X) (hY : On T Y) (h : Disjoint S T) : Indep X Y := ⟨S, hX, On.compl hY h⟩
@[symm] theorem Indep.symm (h : Indep X Y) : Indep Y X := let ⟨_, hX, hY⟩ := h; On.indep hY hX disjoint_compl_left
theorem indep_comm : Indep X Y ↔ Indep Y X := ⟨.symm, .symm⟩

protected theorem Indep.perm (h : Indep X Y) (g : Perm Site) : Indep (perm g X) (perm g Y) :=
  let ⟨_, hX, hY⟩ := h; On.indep (On.image hX g) (On.image hY g) ((Set.disjoint_image_iff g.injective).2 disjoint_compl_right)

theorem Indep.exists_countable (h : Indep X Y) : ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ Disjoint S T ∧ On S X ∧ On T Y := by
  obtain ⟨A, hX, hY⟩ := h
  obtain ⟨S, lS, cS, hX⟩ := On.exists_countable hX
  obtain ⟨T, lT, cT, hY⟩ := On.exists_countable hY
  exact ⟨S, T, cS, cT, disjoint_compl_right.mono lS lT, hX, hY⟩

/-- Construction for independence used in `Indep.apart`, `Indep.of_apart`. -/
def Apart (Y : L.Sub κ) : Class L where
  Mem X := Indep X Y
  top := ⟨∅, by simp, by simp⟩
  inf := fun ⟨S, h, k⟩ ⟨T, h', k'⟩ => ⟨S ∪ T, (On _).inf (On.inl h) (On.inr h'), Set.compl_union .. ▸ On.inter k k'⟩
  map := fun ⟨S, h, k⟩ => ⟨S, (On _).map h, k⟩
  comap := fun ⟨S, h, k⟩ => ⟨S, (On _).comap h, k⟩

theorem Indep.apart (h : Indep X Y) : Apart Y X := h
theorem Indep.of_apart (h : Apart Y X) : Indep X Y := h

namespace Indep

@[simp] theorem top_left : Indep (⊤ : L.Sub ι) Y := (Apart Y).top
@[simp] theorem bot_left : Indep (⊥ : L.Sub ι) Y := (Apart Y).bot
@[simp] theorem top_right : Indep X (⊤ : L.Sub κ) := top_left.symm
@[simp] theorem bot_right : Indep X (⊥ : L.Sub κ) := bot_left.symm
theorem inf_left (h : Indep X Y) (h' : Indep X' Y) : Indep (X ⊓ X') Y := (Apart Y).inf h h'
theorem sup_left (h : Indep X Y) (h' : Indep X' Y) : Indep (X ⊔ X') Y := (Apart Y).sup h h'
theorem inf_right (h : Indep X Y) (h' : Indep X Y') : Indep X (Y ⊓ Y') := (h.symm.inf_left h'.symm).symm
theorem sup_right (h : Indep X Y) (h' : Indep X Y') : Indep X (Y ⊔ Y') := (h.symm.sup_left h'.symm).symm

theorem _root_.GaussianFoundations.On.iInter [Finite α] {S : α → Set Site} (h : ∀ a, On (S a) X) : On (⋂ a, S a) X := by
  have := Fintype.ofFinite α
  simpa using Finset.inf_induction (s := .univ) (f := S) (p := (On · X)) (on_univ X) (fun _ h _ h' => On.inter h h') fun a _ => h a

theorem exists_common [Finite α] [Finite β] {ι : α → Type} {κ : β → Type} [∀ a, Finite (ι a)] [∀ b, Finite (κ b)]
    {X : ∀ a, L.Sub (ι a)} {Y : ∀ b, L.Sub (κ b)} (h : ∀ a b, Indep (X a) (Y b)) : ∃ S, (∀ a, On S (X a)) ∧ ∀ b, On Sᶜ (Y b) := by
  choose S hX hY using h
  refine ⟨⋃ a, ⋂ b, S a b, fun a => On.mono (On.iInter (hX a)) (Set.subset_iUnion (fun a => ⋂ b, S a b) a), fun b => ?_⟩
  rw [Set.compl_iUnion]; exact On.iInter fun a => On.mono (hY a b) (Set.compl_subset_compl.2 (Set.iInter_subset ..))

end Indep

theorem exists_indep (X : L.Sub ι) (Y : L.Sub κ) : ∃ g : Perm Site, Indep X (perm g Y) :=
  let ⟨S, c, h⟩ := exists_on X; (exists_on_compl c Y).imp fun _ k => ⟨S, h, k⟩

/-- Decompose an independence goal using the available independence rules. -/
macro "indep" : tactic => `(tactic| first
  | with_reducible assumption
  | (apply Indep.of_apart <;> (focus in_class) <;> apply Indep.apart <;> first
    | (with_reducible solve_by_elim (maxDepth := 2))
    | (apply Indep.symm <;> apply Indep.of_apart <;> (focus in_class) <;> apply Indep.apart <;> apply Indep.symm <;> try first
      | (with_reducible solve_by_elim (maxDepth := 2))
      | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))

end

variable [Tensor L]

theorem rk_tens (h : Indep X Y) : rk (X.tens Y) = rk X * rk Y := let ⟨_, hX, hY⟩ := h; Tensor.rk_tens hX hY
theorem rk_inf_pow (h : Indep X Q) : rk (X ⊓ Q.pow ι) = rk X * rk Q := by rw [← tens_unit, rk_reindex, rk_tens h]
theorem Indep.rk_inf (h : Indep R Q) : rk (R ⊓ Q) = rk R * rk Q := by simpa using rk_inf_pow h
theorem Indep.rk_sup (h : Indep R Q) : rk (R ⊔ Q) = 1 - (1 - rk R) * (1 - rk Q) := by linarith [h.rk_inf, rk_sup_add_inf R Q]

theorem isProduct_tens : IsProduct Indep fun (X : L.Sub ι) (Y : L.Sub κ) => X.tens Y :=
  ⟨tens_inf_tens, rk_tens, fun h k => ⟨h.sup_left k, h.inf_left k⟩, fun h k => ⟨h.sup_right k, h.inf_right k⟩, by simp, by simp⟩

theorem isProduct_inf_pow : IsProduct Indep fun (X : L.Sub ι) (Q : L.Sub Unit) => X ⊓ Q.pow ι :=
  { isProduct_tens (L := L) (ι := ι) (κ := Unit) with inf := fun _ _ _ _ => by rw [Lin.Sub.pow_inf, inf_inf_inf_comm], rk_eq := rk_inf_pow }

theorem isProduct_inf : IsProduct Indep fun R Q : L.Sub Unit => R ⊓ Q := by simpa using isProduct_inf_pow (L := L) (ι := Unit)

theorem sup_tens (h : Indep X Y) (h' : Indep X' Y) : (X ⊔ X').tens Y = X.tens Y ⊔ X'.tens Y := isProduct_tens.sup h h'
theorem tens_sup (h : Indep X Y) (h' : Indep X Y') : X.tens (Y ⊔ Y') = X.tens Y ⊔ X.tens Y' := isProduct_tens.flip.sup h h'
theorem finsetSup_tens {s : Finset α} {X : α → L.Sub ι} (h : ∀ a ∈ s, Indep (X a) Y) : (s.sup X).tens Y = s.sup fun a => (X a).tens Y :=
  isProduct_tens.finsetSup h
theorem tens_finsetSup {s : Finset α} {Y : α → L.Sub κ} (h : ∀ a ∈ s, Indep X (Y a)) : X.tens (s.sup Y) = s.sup fun a => X.tens (Y a) :=
  isProduct_tens.flip.finsetSup h

theorem map_tens (h : Indep X Y) (f : Mat ι μ) : (X.map f).tens Y = (X.tens Y).map (f.left κ) := by
  refine (eq_of_le_of_rk_le (map_le_iff.2 ((tens_mono ((gc f).le_u_l X) le_rfl).trans ((comap_tens ..).trans_le inf_le_left))) ?_).symm
  have := rk_exact (f.left κ) (X.tens Y)
  rw [tens_inf_ker_left, rk_tens h, rk_tens (by indep), ← rk_exact f X] at this
  rw [rk_tens (by indep)]; linarith

theorem tens_map (h : Indep X Y) (f : Mat κ μ) : X.tens (Y.map f) = (X.tens Y).map (f.right ι) := by
  rw [← tens_comm, map_tens h.symm, ← tens_comm Y X]; simp only [reindex_eq_map, Lin.Sub.map_map]; ext; simp

theorem exc_tens_left_eq_mul_rk (h : Indep X Y) (h' : Indep X' Y) : exc (X.tens Y) (X'.tens Y) = exc X X' * rk Y := isProduct_tens.excess_tensor_eq h h'
theorem exc_tens_right_eq_rk_mul (h : Indep X Y) (h' : Indep X Y') : exc (X.tens Y) (X.tens Y') = rk X * exc Y Y' :=
  (isProduct_tens.flip.excess_tensor_eq h h').trans (mul_comm ..)
theorem dist_tens_left (h : Indep X Y) (h' : Indep X' Y) : dist (X.tens Y) (X'.tens Y) = dist X X' * rk Y := isProduct_tens.dist_eq h h'
theorem dist_tens_right (h : Indep X Y) (h' : Indep X Y') : dist (X.tens Y) (X.tens Y') = rk X * dist Y Y' :=
  (isProduct_tens.flip.dist_eq h h').trans (mul_comm ..)
theorem tens_le_iff_left (h : Indep X Y) (h' : Indep X' Y) (n : Y ≠ ⊥) : X.tens Y ≤ X'.tens Y ↔ X ≤ X' := isProduct_tens.le_iff h h' n
theorem tens_le_iff_right (h : Indep X Y) (h' : Indep X Y') (n : X ≠ ⊥) : X.tens Y ≤ X.tens Y' ↔ Y ≤ Y' := isProduct_tens.flip.le_iff h h' n

theorem rk_tens_sup_tens (h : Indep X Y') (k : Indep X' Y) (k' : Indep X' Y') (lX : X' ≤ X) (lY : Y' ≤ Y) :
    rk (X'.tens Y ⊔ X.tens Y') = rk X * rk Y - (rk X - rk X') * (rk Y - rk Y') := by
  rw [sup_comm, isProduct_tens.rk_sup k k' h lX lY]; ring

theorem rk_left_sup_right (h : Indep X Y) :
    rk (X.left κ ⊔ Y.right ι) = Nat.card ι * Nat.card κ - (Nat.card ι - rk X) * (Nat.card κ - rk Y) := by
  simpa using rk_tens_sup_tens .top_left .top_right h le_top le_top

theorem sup_inf_pow (h : Indep X Q) (h' : Indep X' Q) : (X ⊔ X') ⊓ Q.pow ι = X ⊓ Q.pow ι ⊔ X' ⊓ Q.pow ι := isProduct_inf_pow.sup h h'
theorem inf_pow_sup (h : Indep X Q) (h' : Indep X Q') : X ⊓ (Q ⊔ Q').pow ι = X ⊓ Q.pow ι ⊔ X ⊓ Q'.pow ι := isProduct_inf_pow.flip.sup h h'
theorem finsetSup_inf_pow {s : Finset α} {X : α → L.Sub ι} (h : ∀ a ∈ s, Indep (X a) Q) : s.sup X ⊓ Q.pow ι = s.sup fun a => X a ⊓ Q.pow ι :=
  isProduct_inf_pow.finsetSup h
theorem inf_pow_finsetSup {s : Finset α} {Q : α → L.Sub Unit} (h : ∀ a ∈ s, Indep X (Q a)) :
    X ⊓ (s.sup Q).pow ι = s.sup fun a => X ⊓ (Q a).pow ι := isProduct_inf_pow.flip.finsetSup h

theorem map_inf_pow (h : Indep X Q) (f : Mat ι κ) : (X ⊓ Q.pow ι).map f = X.map f ⊓ Q.pow κ := by
  refine eq_of_le_of_rk_le (map_le_iff.2 (inf_le_inf ((gc f).le_u_l X) (pow_le_comap Q f))) ?_
  have := rk_exact f (X ⊓ Q.pow ι)
  rw [inf_right_comm, rk_inf_pow h, rk_inf_pow (by indep), ← rk_exact f X] at this
  rw [rk_inf_pow (by indep)]; linarith

theorem excess_inf_pow₃ (h : Indep X Q) (h' : Indep X' Q) : exc (X ⊓ Q.pow ι) (X' ⊓ Q.pow ι) = exc X X' * rk Q := isProduct_inf_pow.excess_tensor_eq h h'
theorem dist_inf_pow (h : Indep X Q) (h' : Indep X' Q) : dist (X ⊓ Q.pow ι) (X' ⊓ Q.pow ι) = dist X X' * rk Q := isProduct_inf_pow.dist_eq h h'
theorem exc_inf_pow_eq_rk_mul (h : Indep X Q) (h' : Indep X Q') : exc (X ⊓ Q.pow ι) (X ⊓ Q'.pow ι) = rk X * exc Q Q' :=
  (isProduct_inf_pow.flip.excess_tensor_eq h h').trans (mul_comm ..)
theorem dist_inf_pow_right (h : Indep X Q) (h' : Indep X Q') : dist (X ⊓ Q.pow ι) (X ⊓ Q'.pow ι) = rk X * dist Q Q' :=
  (isProduct_inf_pow.flip.dist_eq h h').trans (mul_comm ..)
theorem inf_pow_le_iff (h : Indep X Q) (h' : Indep X' Q) (n : Q ≠ ⊥) : X ⊓ Q.pow ι ≤ X' ↔ X ≤ X' := by
  simpa using isProduct_inf_pow.le_iff h h' n
theorem inf_pow_inj (h : Indep X Q) (h' : Indep X' Q) (n : Q ≠ ⊥) : X ⊓ Q.pow ι = X' ⊓ Q.pow ι ↔ X = X' := isProduct_inf_pow.eq_iff h h' n

theorem rk_sup_inf_pow (h : Indep X Q) (h' : Indep X' Q) (l : X' ≤ X) : rk (X' ⊔ X ⊓ Q.pow ι) = rk X' + rk Q * (rk X - rk X') := by
  simpa using isProduct_inf_pow.flip.rk_layer h h' l

theorem Indep.sup_inf (h : Indep R Q) (h' : Indep R' Q) : (R ⊔ R') ⊓ Q = R ⊓ Q ⊔ R' ⊓ Q := isProduct_inf.sup h h'
theorem Indep.inf_sup (h : Indep R Q) (h' : Indep R Q') : R ⊓ (Q ⊔ Q') = R ⊓ Q ⊔ R ⊓ Q' := isProduct_inf.flip.sup h h'

theorem rk_sup_pow (h : Indep X Q) : rk (X ⊔ Q.pow ι) = Nat.card ι * rk Q + rk X * (1 - rk Q) := by
  simpa [sup_comm] using isProduct_inf_pow.rk_layer .top_right h le_top
theorem exc_pow_eq_rk_mul_one_sub (h : Indep X Q) : exc X (Q.pow ι) = rk X * (1 - rk Q) := by simp [exc, rk_sup_pow h]
theorem inf_sup_pow (h : Indep X Q) (h' : Indep X' Q) : X ⊓ X' ⊔ Q.pow ι = (X ⊔ Q.pow ι) ⊓ (X' ⊔ Q.pow ι) := by
  simpa [sup_comm] using isProduct_inf_pow.layer_inf .top_right h .top_right h' le_top
theorem excess_sup_pow₂ (h : Indep X Q) (h' : Indep X' Q) : exc (X ⊔ Q.pow ι) (X' ⊔ Q.pow ι) = exc X X' * (1 - rk Q) := by
  simpa [sup_comm] using isProduct_inf_pow.excess_layer₂ .top_right h .top_right h' le_top
theorem dist_sup_pow (h : Indep X Q) (h' : Indep X' Q) : dist (X ⊔ Q.pow ι) (X' ⊔ Q.pow ι) = dist X X' * (1 - rk Q) := by
  simp only [dist_eq_excess_add_excess, excess_sup_pow₂, h, h', add_mul]

theorem comap_sup_pow (h : Indep X Q) (f : Mat κ ι) : (X ⊔ Q.pow ι).comap f = X.comap f ⊔ Q.pow κ := by
  refine (eq_of_le_of_rk_le (sup_le (comap_mono f le_sup_left) ((pow_le_comap Q f).trans (comap_mono f le_sup_right))) ?_).symm
  have e : exc (map f ⊤) (X ⊔ Q.pow ι) = exc (map f ⊤ ⊔ Q.pow ι) (X ⊔ Q.pow ι) := by unfold exc; congr 2; order
  rw [rk_sup_pow (by indep), rk_comap, rk_comap, e, excess_sup_pow₂ (by indep) h]; linarith

theorem rk_layer_tens (h : Indep X Y) (h' : Indep X Y') (l : Y' ≤ Y) :
    rk (Y'.right ι ⊔ X.tens Y) = Nat.card ι * rk Y' + rk X * (rk Y - rk Y') := by simpa using isProduct_tens.rk_layer h h' l
theorem layer_tens_sup (h : Indep X Y) (k : Indep X' Y) :
    Y'.right ι ⊔ (X ⊔ X').tens Y = (Y'.right ι ⊔ X.tens Y) ⊔ (Y'.right ι ⊔ X'.tens Y) := by rw [sup_tens h k, sup_sup_distrib_left]
theorem layer_tens_inf (h : Indep X Y) (h' : Indep X Y') (k : Indep X' Y) (k' : Indep X' Y') (l : Y' ≤ Y) :
    Y'.right ι ⊔ (X ⊓ X').tens Y = (Y'.right ι ⊔ X.tens Y) ⊓ (Y'.right ι ⊔ X'.tens Y) := by simpa using isProduct_tens.layer_inf h h' k k' l
theorem exc_right_sup_tens (h : Indep X Y) (h' : Indep X Y') (k : Indep X' Y) (k' : Indep X' Y') (l : Y' ≤ Y) :
    exc (Y'.right ι ⊔ X.tens Y) (Y'.right ι ⊔ X'.tens Y) = exc X X' * (rk Y - rk Y') := by simpa using isProduct_tens.excess_layer₂ h h' k k' l
theorem dist_layer_tens (h : Indep X Y) (h' : Indep X Y') (k : Indep X' Y) (k' : Indep X' Y') (l : Y' ≤ Y) :
    dist (Y'.right ι ⊔ X.tens Y) (Y'.right ι ⊔ X'.tens Y) = dist X X' * (rk Y - rk Y') := by simpa using isProduct_tens.dist_layer h h' k k' l

theorem rk_layer_pow (h : Indep X Q) (h' : Indep X Q') (l : Q' ≤ Q) :
    rk (Q'.pow ι ⊔ X ⊓ Q.pow ι) = Nat.card ι * rk Q' + rk X * (rk Q - rk Q') := by simpa using isProduct_inf_pow.rk_layer h h' l
theorem layer_pow_sup (h : Indep X Q) (k : Indep X' Q) :
    Q'.pow ι ⊔ (X ⊔ X') ⊓ Q.pow ι = (Q'.pow ι ⊔ X ⊓ Q.pow ι) ⊔ (Q'.pow ι ⊔ X' ⊓ Q.pow ι) := by rw [sup_inf_pow h k, sup_sup_distrib_left]
theorem layer_pow_inf (h : Indep X Q) (h' : Indep X Q') (k : Indep X' Q) (k' : Indep X' Q') (l : Q' ≤ Q) :
    Q'.pow ι ⊔ X ⊓ X' ⊓ Q.pow ι = (Q'.pow ι ⊔ X ⊓ Q.pow ι) ⊓ (Q'.pow ι ⊔ X' ⊓ Q.pow ι) := by simpa using isProduct_inf_pow.layer_inf h h' k k' l
theorem exc_pow_sup_inf_pow (h : Indep X Q) (h' : Indep X Q') (k : Indep X' Q) (k' : Indep X' Q') (l : Q' ≤ Q) :
    exc (Q'.pow ι ⊔ X ⊓ Q.pow ι) (Q'.pow ι ⊔ X' ⊓ Q.pow ι) = exc X X' * (rk Q - rk Q') := by simpa using isProduct_inf_pow.excess_layer₂ h h' k k' l
theorem dist_layer_pow (h : Indep X Q) (h' : Indep X Q') (k : Indep X' Q) (k' : Indep X' Q') (l : Q' ≤ Q) :
    dist (Q'.pow ι ⊔ X ⊓ Q.pow ι) (Q'.pow ι ⊔ X' ⊓ Q.pow ι) = dist X X' * (rk Q - rk Q') := by simpa using isProduct_inf_pow.dist_layer h h' k k' l

theorem layer_pow_map (h : Indep X Q) (f : Mat ι κ) : Q'.pow κ ⊔ (Q'.pow ι ⊔ X ⊓ Q.pow ι).map f = Q'.pow κ ⊔ X.map f ⊓ Q.pow κ := by
  rw [Lin.Sub.map_sup, map_inf_pow h, ← sup_assoc, sup_eq_left.2 (map_le_iff.2 (pow_le_comap Q' f))]

theorem layer_pow_comap (h : Indep X Q') (l : Q' ≤ Q) (f : Mat κ ι) :
    (Q'.pow ι ⊔ X ⊓ Q.pow ι).comap f ⊓ Q.pow κ = Q'.pow κ ⊔ X.comap f ⊓ Q.pow κ := by
  rw [← sup_inf_assoc_of_le _ (Lin.Sub.pow_mono l), ← sup_inf_assoc_of_le _ (Lin.Sub.pow_mono l), ← comap_inf_pow, sup_comm,
    comap_sup_pow h, sup_comm]

example (f : Mat κ ι) (Z : ℕ → L.Sub ι) (h : On S X) (hZ : ∀ n, On S (Z n)) (k : On T Y) (q : On Sᶜ Q) (d : Disjoint S T) :
    Indep (Y.map f ⊓ Q.pow ι) (X ⊔ Z 3) ∧ Indep (X ⊔ Z 3) (Y.map f ⊓ Q.pow ι) := by constructor <;> indep

end GaussianFoundations
