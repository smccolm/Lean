-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.Metric
import GaussianModel.Foundations.Ultralimits.SubquotientRank
import GaussianModel.Foundations.Slopes.Degree

noncomputable section
namespace GaussianFoundations.Limit
open Lin.Sub
variable {L L' K : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {B T : L.Sub Unit} {X Y : L.Sub ι}

/-- `B.pow ι ⊔ X ⊓ T.pow ι`, as used in `Limit.le_ind`, `Limit.ind_le`. -/
def ind (B T : L.Sub Unit) (X : L.Sub ι) : L.Sub ι := B.pow ι ⊔ X ⊓ T.pow ι

theorem le_ind : B.pow ι ≤ ind B T X := le_sup_left
theorem ind_le (l : B ≤ T) : ind B T X ≤ T.pow ι := sup_le (pow_mono l) inf_le_right
theorem ind_eq (b : B.pow ι ≤ X) (t : X ≤ T.pow ι) : ind B T X = X := by simp [ind, b, t]
theorem ind_mono (l : X ≤ Y) : ind B T X ≤ ind B T Y := by unfold ind; gcongr
theorem mem_ind {P : Class L} (b : P B) (t : P T) (x : P X) : P (ind B T X) := P.sup (P.pow b) (P.inf x (P.pow t))

variable [Ranked L] [Ranked L'] [Ranked K]

@[fun_prop] theorem continuous_ind : Continuous (ind B T : L.Sub ι → _) := by unfold ind; fun_prop

theorem dist_ind_le (X Y : L.Sub ι) : dist (ind B T X) (ind B T Y) ≤ dist X Y :=
  (dist_sup_sup ..).trans (by simpa using dist_inf_inf X (T.pow ι) Y (T.pow ι))

/-- Conditions for subquotient embeddings with fields including `bot`, `top`, `lt`, `le_comap`. See `Limit.induces_lax`. -/
structure Induces (P : Class L) (B T : L.Sub Unit) (π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι) : Prop where
  bot : P B
  top : P T
  lt : B < T
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X Y} : P X → P Y → X ≤ Y.comap f → π X ≤ (π Y).comap f
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → (rk T - rk B) * rk (π X) = rk (X ⊓ T.pow ι) - rk (X ⊓ B.pow ι)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : P X → X ≤ T.pow ι → π (X.map f) = (π X).map f

theorem induces_lax (Q : Subquot L Unit) {P : Class L} (b : P Q.bot) (t : P Q.top) : Induces P Q.bot Q.top Q.lax.toFun :=
  ⟨b, t, Q.lt, fun _ _ => Q.lax.le_comap, fun _ => Q.rk_lax _, fun f X _ l => by
    rw [← Q.raise_inj, Q.raise_map, Q.raise_lax, Q.raise_lax, inf_eq_left.2 l, inf_eq_left.2 (map_le_iff.2 (l.trans (pow_le_comap _ f))),
      Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_le_iff.2 (pow_le_comap _ f))]⟩

namespace Induces
variable {P : Class L} {π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι} (h : Induces P B T π)
include h

theorem pos : 0 < rk T - rk B := sub_pos.2 (rk_strictMono h.lt)
theorem pow_le : B.pow ι ≤ T.pow ι := pow_mono h.lt.le
theorem mem (x : P X) : P (ind B T X) := mem_ind h.bot h.top x
theorem mono (x : P X) (y : P Y) (l : X ≤ Y) : π X ≤ π Y := by simpa using h.le_comap (f := 1) x y (by simpa)

theorem rk_of_le (x : P X) (b : B.pow ι ≤ X) (t : X ≤ T.pow ι) : (rk T - rk B) * rk (π X) = rk X - rk (B.pow ι) := by
  rw [h.rk_eq x, inf_eq_left.2 t, inf_eq_right.2 b]

theorem inf_top (x : P X) : π (X ⊓ T.pow ι) = π X := by
  have y := P.inf x (P.pow h.top)
  refine eq_of_le_of_rk_le (h.mono y x inf_le_left) (mul_left_cancel₀ h.pos.ne' ?_).le
  rw [h.rk_eq x, h.rk_eq y, inf_right_idem, inf_assoc, inf_eq_right.2 (h.pow_le (ι := ι))]

theorem induced (x : P X) : π (ind B T X) = π X := by
  have y := P.inf x (P.pow h.top)
  rw [← h.inf_top x]
  refine (eq_of_le_of_rk_le (h.mono y (h.mem x) le_sup_right) (mul_left_cancel₀ h.pos.ne' ?_).le).symm
  rw [h.rk_of_le (h.mem x) le_ind (ind_le h.lt.le), h.rk_eq y, inf_right_idem, ← excess_eq_rank_sub_rank_inf₂, exc, ind, sup_comm]

theorem eq_top (x : P X) (l : T.pow ι ≤ X) : π X = ⊤ := eq_of_le_of_rk_le le_top <| le_of_eq <| mul_left_cancel₀ h.pos.ne' <| by
  rw [h.rk_eq x, inf_eq_right.2 l, inf_eq_right.2 (h.pow_le.trans l)]; simp; ring

theorem eq_bot (x : P X) (l : X ≤ B.pow ι) : π X = ⊥ := by simpa [l, l.trans h.pow_le, h.pos.ne'] using h.rk_eq x

theorem sup (x : P X) (y : P Y) (l : X ≤ T.pow ι) : π (X ⊔ Y) = π X ⊔ π Y := by
  have z := P.prod x (P.inf y (P.pow h.top))
  refine le_antisymm ?_ (sup_le (h.mono x (P.sup x y) le_sup_left) (h.mono y (P.sup x y) le_sup_right))
  rw [← h.inf_top (P.sup x y), sup_inf_assoc_of_le _ l, Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, h.map _ z (by simp [Lin.Sub.pow_sum, l])]
  exact map_mono _ (le_inf (h.le_comap z x inf_le_left) (h.le_comap z y fun _ m => m.2.1))

theorem fibre (f : Mat ι κ) {Z : L.Sub κ} (x : P X) (z : P Z) (l : B.pow κ ≤ Z) : π (X ⊓ Z.comap f) = π X ⊓ (π Z).comap f := by
  have key {X Z} (x : P X) (z : P Z) (b : B.pow ι ≤ X) (t : X ≤ T.pow ι) (l : B.pow κ ≤ Z) (u : Z ≤ T.pow κ) :
      π (X ⊓ Z.comap f) = π X ⊓ (π Z).comap f := by
    have y := P.inf x (P.comap (f := f) z)
    have m := map_le_iff.2 (t.trans (pow_le_comap _ f))
    refine eq_of_le_of_rk_le (le_inf (h.mono y x inf_le_left) (h.le_comap y z inf_le_right)) (mul_left_cancel₀ h.pos.ne' ?_).le
    have := h.rk_of_le (P.sup (P.map x) z) (l.trans le_sup_right) (sup_le m u)
    rw [h.sup (P.map x) z m, h.map f x t] at this
    have k := h.rk_of_le y (le_inf b ((pow_le_comap _ f).trans (comap_mono f l))) (inf_le_left.trans t)
    linear_combination (rk T - rk B) * rk_fibre f (π X) (π Z) - rk_fibre f X Z - this - k + h.rk_of_le x b t + h.rk_of_le z l u
  have b := le_inf l h.pow_le
  rw [← h.induced x, ← h.inf_top z, ← key (h.mem x) (P.inf z (P.pow h.top)) le_ind (ind_le h.lt.le) b inf_le_right,
    ← h.induced (P.inf x (P.comap z)), ind, ind, sup_inf_assoc_of_le _ ((pow_le_comap _ f).trans (comap_mono f b)), comap_inf]
  have := pow_le_comap T f
  congr 2; order

theorem inf (x : P X) (y : P Y) (l : B.pow ι ≤ X) : π (X ⊓ Y) = π X ⊓ π Y := by simpa [inf_comm] using h.fibre 1 y x l

theorem comap (f : Mat κ ι) (x : P X) (l : B.pow ι ≤ X) : π (X.comap f) = (π X).comap f := by
  simpa [h.eq_top P.top le_top] using h.fibre f P.top x l

theorem inter {X : α → L.Sub ι} (x : ∀ a, P (X a)) (l : ∀ a, B.pow ι ≤ X a) : π (inter X) = inter fun a => π (X a) := by
  unfold Lin.Sub.inter
  induction @Finset.univ α (.ofFinite α) using Finset.cons_induction with
  | empty => exact h.eq_top P.top le_top
  | cons a s _ ih => rw [Finset.inf_cons, Finset.inf_cons, h.inf (x a) (P.finsetInf fun a _ => x a) (l a), ih]

theorem bot_sup (x : P X) : π (B.pow ι ⊔ X) = π X := by rw [h.sup (P.pow h.bot) x h.pow_le, h.eq_bot (P.pow h.bot) le_rfl, bot_sup_eq]

theorem rk_sub_mul_exc_eq_exc_ind (x : P X) (y : P Y) : (rk T - rk B) * exc (π X) (π Y) = exc (ind B T X) (ind B T Y) := by
  have l {X : L.Sub ι} := ind_le (X := X) h.lt.le
  rw [← h.induced x, ← h.induced y, exc, ← h.sup (h.mem x) (h.mem y) l, mul_sub, h.rk_of_le (h.mem y) le_ind l,
    h.rk_of_le (P.sup (h.mem x) (h.mem y)) (le_ind.trans le_sup_left) (sup_le l l), exc]; ring

theorem dist_le (x : P X) (y : P Y) : dist (π X) (π Y) ≤ dist X Y / (rk T - rk B) := by
  rw [le_div_iff₀' h.pos, dist_eq_excess_add_excess, mul_add, h.rk_sub_mul_exc_eq_exc_ind x y, h.rk_sub_mul_exc_eq_exc_ind y x]; exact dist_ind_le X Y

theorem le_iff (x : P X) (y : P Y) : π X ≤ π Y ↔ ind B T X ≤ ind B T Y := by
  rw [← excess_eq_zero₂ (a := ind ..), ← h.rk_sub_mul_exc_eq_exc_ind x y]; simp [h.pos.ne']

theorem eq_iff (x : P X) (y : P Y) : π X = π Y ↔ ind B T X = ind B T Y := by simp only [le_antisymm_iff, h.le_iff, x, y]

omit h in
theorem comp {P' : Class L'} {B T : L'.Sub Unit} (φ : Emb L' L) (h : Induces P (φ B) (φ T) π) (b : P' B) (t : P' T)
    (m : ∀ {ι : Type} [Finite ι] {X : L'.Sub ι}, P' X → P (φ X)) : Induces P' B T fun X => π (φ X) :=
  ⟨b, t, by simpa [lt_iff_le_not_ge] using h.lt, fun x y l => h.le_comap (m x) (m y) (φ.le_comap l),
    fun x => by simpa only [← φ.map_pow, ← φ.map_inf, φ.rk_eq] using h.rk_eq (m x),
    fun f X x l => by rw [φ.map_map, h.map f (m x) (by simpa using φ.mono l)]⟩

end Induces
end GaussianFoundations.Limit
