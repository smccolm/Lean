-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Kakutani.Defs

noncomputable section
namespace GaussianFoundations.Places
open Filter Topology

/-- Structure for ideal with fields including `col`, `protected`, `protected`, `protected`. See `Places.col_comm`. -/
class Lattices (Λ : Type) extends AddCommMonoid Λ, Min Λ, Max Λ, Sub Λ where
  col : Λ → ℝ
  protected inf_comm (x y : Λ) : x ⊓ y = y ⊓ x
  protected inf_assoc (x y z : Λ) : x ⊓ y ⊓ z = x ⊓ (y ⊓ z)
  protected sup_comm (x y : Λ) : x ⊔ y = y ⊔ x
  protected sup_assoc (x y z : Λ) : x ⊔ y ⊔ z = x ⊔ (y ⊔ z)
  col_nonneg (x) : 0 ≤ col x
  col_add (x y) : col (x + y) = col x + col y
  col_sup (x y) : col (x ⊔ y) = col x + col y - col (x ⊓ y)
  col_sub (x y) : col (x - y) = col x - col (x ⊓ y)
  supermodular (q x y) : col (q ⊓ x) + col (q ⊓ y) ≤ col (q ⊓ (x ⊓ y)) + col (q ⊓ (x ⊔ y))
  col_sub_inf (q x y) : col ((q - x) ⊓ y) = col (q ⊓ (x + y)) - col (q ⊓ x)
  col_sub_inf_le (q x y) : col ((q - x) ⊓ y) ≤ col (q ⊓ y)
  col_inf_sup_le (q x y) : col (q ⊓ (x ⊔ y)) ≤ col (q ⊓ (x + y))
  col_add_sub_add (x y x' y') : col (x + y - (x' + y')) ≤ col (x - x') + col (y - y')
  col_sub_sub_sub (x y x' y') : col (x - y - (x' - y')) ≤ col (x + y' - (x' + y))
  col_sup_sub (x y z) : |col ((x - z) ⊔ (y - z)) - col (x ⊔ y - z)| ≤ col (z - z)

export Lattices (col col_nonneg col_add col_sup col_sub supermodular col_sub_inf col_sub_inf_le col_inf_sup_le col_add_sub_add col_sub_sub_sub
  col_sup_sub)
/-- Real colength functional on the lattice, exported from `Lattices.col`. -/
add_decl_doc col

/-- Structure for ideal with fields `exists_limit`. See `Places.layer`. -/
class Limits (Λ : Type) extends Lattices Λ where
  exists_limit {z q : ℕ → Λ} {a : ℝ} {b : ℕ → ℝ} : Tendsto (fun n => col (z n)) atTop (𝓝 a) →
    (∀ i, Tendsto (fun n => col (q i ⊓ z n)) atTop (𝓝 (b i))) → ∃ y, col y = a ∧ ∀ i, col (q i ⊓ y) = b i

variable {Λ : Type}

section
variable [Lattices Λ] {x y z x' y' : Λ}

theorem col_comm (x y : Λ) : col (x ⊓ y) = col (y ⊓ x) := by rw [Lattices.inf_comm]
theorem col_inf_le_left (x y : Λ) : col (x ⊓ y) ≤ col x := sub_nonneg.1 (col_sub x y ▸ col_nonneg _)
theorem col_inf_le_right (x y : Λ) : col (x ⊓ y) ≤ col y := col_comm x y ▸ col_inf_le_left ..
@[simp] theorem col_zero : col (0 : Λ) = 0 := by simpa using col_add (0 : Λ) 0
@[simp] theorem col_inf_zero (x : Λ) : col (x ⊓ 0) = 0 := le_antisymm ((col_inf_le_right ..).trans_eq col_zero) (col_nonneg _)
theorem col_inf_inf_left (q x y : Λ) : col (q ⊓ (x ⊓ y)) ≤ col (q ⊓ x) := Lattices.inf_assoc q x y ▸ col_inf_le_left ..
theorem col_inf_inf_right (q x y : Λ) : col (q ⊓ (x ⊓ y)) ≤ col (q ⊓ y) := Lattices.inf_comm x y ▸ col_inf_inf_left ..
theorem col_sub_sub (q x y : Λ) : col (q - x - y) = col (q - (x + y)) := by simp [col_sub, col_sub_inf]

theorem col_triangle (x y z : Λ) : col (x - z) ≤ col (x - y) + col (y - z) := by
  simp only [col_sub]; linarith [supermodular y x z, col_inf_le_right y (x ⊓ z), col_inf_le_left y (x ⊔ z), col_comm x y]

/-- `col (x - y) ≤ 0`, as used in `Places.Below.add`, `Places.Below.sub`. -/
def Below (x y : Λ) : Prop := col (x - y) ≤ 0

theorem below_iff : Below x y ↔ col x ≤ col (x ⊓ y) := by rw [Below, col_sub, sub_nonpos]

namespace Below

theorem col_inf (h : Below x y) : col (x ⊓ y) = col x := (col_inf_le_left ..).antisymm (below_iff.1 h)
theorem trans (h : Below x y) (k : Below y z) : Below x z := (col_triangle x y z).trans (add_nonpos h k)
theorem col_le (h : Below x y) : col x ≤ col y := h.col_inf ▸ col_inf_le_right ..
theorem symm (h : Below x y) (k : col y ≤ col x) : Below y x := by rwa [below_iff, col_comm, h.col_inf]

theorem col_inf_le (h : Below x y) (q : Λ) : col (q ⊓ x) ≤ col (q ⊓ y) := by
  have : col (x - y) ≤ 0 := h
  linarith [col_triangle q x y, col_sub q x, col_sub q y]

theorem add (h : Below x x') (k : Below y y') : Below (x + y) (x' + y') := (col_add_sub_add ..).trans (add_nonpos h k)
theorem sub (h : Below x x') (k : Below y' y) : Below (x - y) (x' - y') := (col_sub_sub_sub ..).trans (h.add k)

theorem inf (h : Below z x) (k : Below z y) : Below z (x ⊓ y) :=
  below_iff.2 (by linarith [h.col_inf, k.col_inf, supermodular z x y, col_inf_le_left z (x ⊔ y)])

theorem sup (h : Below x z) (k : Below y z) : Below (x ⊔ y) z := by
  have := supermodular z x y
  simp only [col_comm z] at this
  exact below_iff.2 (by linarith [h.col_inf, k.col_inf, col_sup x y, col_inf_le_left (x ⊓ y) z])

theorem sup_left (h : Below z x) (y : Λ) : Below z (x ⊔ y) := below_iff.2 (by linarith [h.col_inf, supermodular z x y, col_inf_inf_right z x y])

theorem inf_left (h : Below x z) (y : Λ) : Below (x ⊓ y) z :=
  below_iff.2 (by rw [Lattices.inf_assoc]; linarith [h.col_inf, supermodular x y z, col_inf_le_left x (y ⊔ z)])

theorem sup_right (h : Below z y) (x : Λ) : Below z (x ⊔ y) := Lattices.sup_comm y x ▸ h.sup_left x
theorem inf_right (h : Below y z) (x : Λ) : Below (x ⊓ y) z := Lattices.inf_comm y x ▸ h.inf_left x
theorem inf_inf (h : Below x x') (k : Below y y') : Below (x ⊓ y) (x' ⊓ y') := (h.inf_left y).inf (k.inf_right x)
theorem sup_sup (h : Below x x') (k : Below y y') : Below (x ⊔ y) (x' ⊔ y') := (h.sup_left y').sup (k.sup_right x')
theorem zero (x : Λ) : Below 0 x := below_iff.2 (by simpa using col_nonneg _)

end Below

theorem below_sub : Below (x - y) z ↔ Below x (y + z) := by rw [Below, col_sub_sub, Below]

variable (Λ) in
/-- `⟨⟨{x | Below x x}, Below.add⟩, Below.zero _⟩`, as used in `Places.idealCon`, `Places.IdealMonoid₂`. -/
def idealMonoid : AddSubmonoid Λ := ⟨⟨{x | Below x x}, Below.add⟩, Below.zero _⟩

variable (Λ) in
/-- Construction for ideal used in `Places.IdealMonoid₂`, `Places.IdealMonoid₂.rep`. -/
def idealCon : AddCon (idealMonoid Λ) where
  r x y := Below x.1 y.1 ∧ Below y.1 x.1
  iseqv := ⟨fun x => ⟨x.2, x.2⟩, And.symm, fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
  add' h k := ⟨h.1.add k.1, h.2.add k.2⟩

variable (Λ) in
/-- `(idealCon Λ).Quotient deriving AddCommMonoid`, as used in `Places.IdealMonoid₂.mk_rep`, `Places.IdealMonoid₂.le_def`. -/
def IdealMonoid₂ : Type := (idealCon Λ).Quotient deriving AddCommMonoid

namespace IdealMonoid₂

/-- `(idealCon Λ).toQuotient ⟨x, h⟩`, as used in `Places.IdealMonoid₂.rep_mk`, `Places.IdealMonoid₂.mk_rep`. -/
def mk (h : Below x x) : IdealMonoid₂ Λ := (idealCon Λ).toQuotient ⟨x, h⟩
/-- `(Quotient.out J).1`, as used in `Places.IdealMonoid₂.rep_mk`, `Places.IdealMonoid₂.mk_rep`. -/
def rep (J : IdealMonoid₂ Λ) : Λ := (Quotient.out J).1

theorem below (J : IdealMonoid₂ Λ) : Below J.rep J.rep := (Quotient.out J).2
theorem rep_mk (h : Below x x) : Below (mk h).rep x ∧ Below x (mk h).rep := Quotient.mk_out (s := (idealCon Λ).toSetoid) ⟨x, h⟩
theorem mk_rep (J : IdealMonoid₂ Λ) : mk J.below = J := Quotient.out_eq J

theorem rep_add (J K : IdealMonoid₂ Λ) : Below (J + K).rep (J.rep + K.rep) ∧ Below (J.rep + K.rep) (J + K).rep := by
  have : J + K = mk (J.below.add K.below) := (congrArg₂ _ J.mk_rep K.mk_rep).symm
  rw [this]; exact rep_mk _

theorem col_congr (h : Below x y ∧ Below y x) : col x = col y := h.1.col_le.antisymm h.2.col_le
theorem col_inf_congr (h : Below x y ∧ Below y x) (q : Λ) : col (q ⊓ x) = col (q ⊓ y) := (h.1.col_inf_le q).antisymm (h.2.col_inf_le q)

instance : Lattice (IdealMonoid₂ Λ) where
  le J K := Below J.rep K.rep
  le_refl := below
  le_trans _ _ _ := Below.trans
  le_antisymm _ _ h k := Quotient.out_equiv_out.1 (And.intro h k)
  inf J K := mk (J.below.inf_inf K.below)
  sup J K := mk (J.below.sup_sup K.below)
  inf_le_left J _ := (rep_mk _).1.trans (J.below.inf_left _)
  inf_le_right _ K := (rep_mk _).1.trans (K.below.inf_right _)
  le_inf _ _ _ h k := (h.inf k).trans (rep_mk _).2
  le_sup_left J _ := (J.below.sup_left _).trans (rep_mk _).2
  le_sup_right _ K := (K.below.sup_right _).trans (rep_mk _).2
  sup_le _ _ _ h k := (rep_mk _).1.trans (h.sup k)

variable {J K E : IdealMonoid₂ Λ}

theorem le_def : J ≤ K ↔ Below J.rep K.rep := .rfl
theorem rep_inf (J K : IdealMonoid₂ Λ) : Below (J ⊓ K).rep (J.rep ⊓ K.rep) ∧ Below (J.rep ⊓ K.rep) (J ⊓ K).rep := rep_mk _
theorem rep_sup (J K : IdealMonoid₂ Λ) : Below (J ⊔ K).rep (J.rep ⊔ K.rep) ∧ Below (J.rep ⊔ K.rep) (J ⊔ K).rep := rep_mk _
theorem col_rep_add (J K : IdealMonoid₂ Λ) : col (J + K).rep = col J.rep + col K.rep := (col_congr (rep_add J K)).trans (col_add ..)

theorem le_iff : J ≤ K ↔ ∃ E, K = J + E := by
  refine ⟨fun h => ⟨mk (K.below.sub J.below), ?_⟩, fun ⟨E, e⟩ => e ▸ Below.trans (by simpa using J.below.add (.zero E.rep)) (rep_add J E).2⟩
  have l : K ≤ J + mk (K.below.sub J.below) := (below_sub.1 (rep_mk _).2).trans (rep_add ..).2
  refine l.antisymm (Below.symm l ?_)
  rw [col_rep_add, col_congr (rep_mk _), col_sub, col_comm, Below.col_inf h]; simp

theorem cancel (h : J + K ≤ J + E) : K ≤ E := by
  have l := J.below.add K.below
  refine ((below_sub.2 l).symm ?_).trans (below_sub.2 (((rep_add J K).2.trans h).trans (rep_add J E).1))
  rw [col_sub, col_add]; linarith [col_inf_le_right (J.rep + K.rep) J.rep]

theorem add_le (J : IdealMonoid₂ Λ) (h : K ≤ E) : J + K ≤ J + E := le_iff.2 ((le_iff.1 h).imp fun _ e => by rw [e, add_assoc])

end IdealMonoid₂
end

instance [Limits Λ] : Cone (IdealMonoid₂ Λ) where
  le_iff_exists_add := IdealMonoid₂.le_iff
  le_of_add_le_add := IdealMonoid₂.cancel
  add_inf J K E := by
    obtain ⟨X, e⟩ := IdealMonoid₂.le_iff.1 (le_inf (IdealMonoid₂.le_iff.2 ⟨K, rfl⟩) (IdealMonoid₂.le_iff.2 ⟨E, rfl⟩) : J ≤ _)
    refine le_antisymm (le_inf (IdealMonoid₂.add_le J inf_le_left) (IdealMonoid₂.add_le J inf_le_right)) (e.trans_le (IdealMonoid₂.add_le J (le_inf ?_ ?_)))
    exacts [IdealMonoid₂.cancel (e.ge.trans inf_le_left), IdealMonoid₂.cancel (e.ge.trans inf_le_right)]
  size J := col J.rep
  size_add := IdealMonoid₂.col_rep_add
  size_strictMono _ _ h := lt_of_not_ge fun l => h.not_ge (Below.symm h.le l)
  complete {J} h := by
    have t := tendsto_atTop_ciInf (f := fun n => col (J n).rep) (fun _ _ l => Below.col_le (h l)) ⟨0, Set.forall_mem_range.2 fun _ => col_nonneg _⟩
    obtain ⟨y, a, b⟩ := Limits.exists_limit (q := fun n => (J n).rep) t fun i =>
      t.congr' ((eventually_ge_atTop i).mono fun n l => ((col_comm ..).trans (Below.col_inf (h l))).symm)
    rw [← a] at b t
    have l n : Below y (J n).rep := below_iff.2 (by rw [col_comm, b])
    have k : Below y y := ge_of_tendsto' (tendsto_sub_nhds_zero_iff.2 t) fun n => by
      simpa [col_sub (J n).rep, b] using (col_triangle y (J n).rep y).trans (add_le_add_left (l n) _)
    exact ⟨.mk k, fun n => (IdealMonoid₂.rep_mk k).1.trans (l n), IdealMonoid₂.col_congr (IdealMonoid₂.rep_mk k) ▸ t⟩

end GaussianFoundations.Places
