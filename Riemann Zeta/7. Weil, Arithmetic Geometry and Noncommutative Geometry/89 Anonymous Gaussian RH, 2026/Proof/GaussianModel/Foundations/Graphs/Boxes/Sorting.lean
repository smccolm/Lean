-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.Nakayama
import GaussianModel.Foundations.Places.Basic
import GaussianModel.Foundations.Places.WordSheaves
import GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {J J' : L.Place → ℝ} {S T : Set Site} {g : ℕ → Equiv.Perm Site}
  {I : L.Sheaf Unit} {V : L.Sub ι} {m k : ℕ}

/-- Construction for sorting used in `Boxes.le_copies`, `Boxes.apart_copies`. -/
abbrev copies (g : ℕ → Equiv.Perm Site) (F : L.Sheaf ι) (m k : ℕ) : L.Sheaf ι := sorted (fun i => move (g i) F) m k

omit [Places L] in
theorem separate_copies (C : Copies S T g) (l : Lies T I) (m) : Separate (fun i => move (g i) I) m :=
  ⟨fun i => g i '' T, fun i _ => Lies.image l (g i), fun _ _ _ h => C.pairwise h.ne⟩

theorem sum_lenMod_copies (hJ : Integrable J) (s : Separate (fun i => move (g i) I) m) : ∑ k ∈ range m, lenMod J (copies g I m (k + 1)) = m * lenMod J I := by
  simp only [lenMod]
  rw [← integral_finsetSum _ fun k _ => integrable_lenTo _ hJ, ← integral_const_mul]
  congr with v
  simp only [lenTo]
  rw [← integral_finsetSum _ fun k _ => integrableOn_sub_tail .., ← integral_const_mul]
  congr with a
  simp only [Places.tail_sorted s (v := v) (a := a) (s := tail I v a) (by simp), Nat.card_unique, Nat.cast_one, sub_sub_cancel, sum_binTail]

theorem lenMod_sup_pow (hJ : Integrable J) (h0 : 0 ≤ᵐ[volume] J) (b : Bdl V) (h : Sheaf.Apart I (sheaf V)) :
    lenMod J (sheaf V ⊔ I.pow ι) = rk V * (∫ v, J v) + exc ⊤ V * lenMod J I := by
  rw [← lenMod_sheaf h0 b, ← sub_eq_iff_eq_add', lenMod_sub hJ, lenMod, ← integral_const_mul]
  congr with v
  simp only [lenTo]
  rw [← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..), ← integral_const_mul]
  congr with a
  rw [tail_sup_pow h, tail_sheaf, sheafCorank_sheaf b, excess_of_ge₂ le_top, rk_top, Nat.card_unique (α := Unit)]; ring

/-- Construction for sorting used in `Boxes.le_slack`, `Boxes.slack_nonneg`. -/
def slack (J : L.Place → ℝ) (g : ℕ → Equiv.Perm Site) (I : L.Sheaf Unit) (V X : L.Sub ι) (m k : ℕ) : ℝ :=
  lenMod J (copies g (sheaf V ⊔ I.pow ι ⊔ sheaf X) m k) - lenMod J (sheaf V ⊔ (copies g I m k).pow ι)

variable (C : Copies S T g) (o : On S V)
include C o

omit [Places L] in
theorem le_copies (l : k ≤ m) (X : L.Sub ι) : sheaf V ⊔ (copies g I m k).pow ι ≤ copies g (sheaf V ⊔ I.pow ι ⊔ sheaf X) m k := by
  simp only [copies, pow_sorted, Hom.map_sup, move_sheaf, On.fixed o (C.fix _), Lax.map_pow]
  exact sup_le (le_sorted (fun _ _ => le_sup_of_le_left le_sup_left) l) (sorted_mono (fun _ _ => le_sup_of_le_left le_sup_right) k)

theorem slack_nonneg (hJ : Integrable J) (l : k ≤ m) (X) : 0 ≤ slack J g I V X m k := sub_nonneg.2 (lenMod_mono hJ (le_copies C o l X))

variable (lies : Lies T I)
include lies

omit [Places L] in
theorem apart_copies (m k) : Sheaf.Apart (copies g I m k) (sheaf V) :=
  apart_sorted (fun i _ => Lies.apart (Lies.image lies (g i)) (lies_sheaf o) (C.shared i).symm) k

variable (b : Bdl V) (hJ : Integrable J)
include b hJ

theorem sum_slack_le (h0 : 0 ≤ᵐ[volume] J) {X N : L.Sub ι} (bX : Bdl X) (bN : Bdl N) (l : sheaf N ≤ sheaf V ⊔ I.pow ι) (m) :
    ∑ k ∈ range m, slack J g I V X m (k + 1) ≤ m * (exc X N * ∫ v, J v) := by
  have one := lenMod_sup_sub_le hJ l (sheaf X)
  have e := lenMod_sup_pow hJ h0 b (apart_copies C o lies 1 1)
  rw [show copies g I 1 1 = move (g 0) I by simp [sorted_succ], ← On.fixed o (C.fix 0), ← move_sheaf, ← Lax.map_pow, ← Hom.map_sup,
    lenMod_move, lenMod_move, On.fixed o (C.fix 0)] at e
  simp only [slack, sum_sub_distrib, lenMod_sup_pow hJ h0 b (apart_copies C o lies ..), sum_add_distrib, ← mul_sum _ _ (exc ⊤ V),
    sum_lenMod_copies hJ (separate_copies C lies m), copies]
  grw [sum_sorted_le (fun _ => True) (lenMod J) (by simp) (by simp) (fun _ _ => lenMod_sup_add_inf hJ ..) (by simp), ← excMod_le_exc_mul_integral hJ h0, excMod_eq hJ h0 bX bN]
  simp only [lenMod_move, sum_const, card_range, nsmul_eq_mul, ← mul_assoc (exc ⊤ V)]
  rw [lenMod_sheaf h0 bN, e, sup_comm (sheaf N)] at one
  linarith [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg m)]

theorem le_slack (hJ' : Integrable J') (h0 : 0 ≤ᵐ[volume] J') (l : J' ≤ J) (hk : k ≤ m) (X : L.Sub ι) :
    lenMod J' (copies g (sheaf X ⊔ I.pow ι) m k ⊔ sheaf V) - rk V * ∫ v, J' v ≤ slack J g I V X m k + exc ⊤ V * lenMod J' (copies g I m k) := by
  have le := le_copies (I := I) C o hk X
  have : slack J' g I V X m k ≤ slack J g I V X m k := by
    rw [slack, slack, lenMod_sub hJ, lenMod_sub hJ']
    refine integral_mono_ae ((integrable_lenTo _ hJ').sub (integrable_lenTo _ hJ')) ((integrable_lenTo _ hJ).sub (integrable_lenTo _ hJ)) (h0.mono fun v p => ?_)
    dsimp only
    rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff, lenTo_sub _ v p (l v), lenTo_sub _ v p (l v)]
    exact integral_mono (integrableOn_sub_tail ..) (integrableOn_sub_tail ..) fun a => sub_le_sub_left (tail_anti le v a) _
  rw [slack, lenMod_sup_pow hJ' h0 b (apart_copies C o lies ..)] at this
  have mono : copies g (sheaf X ⊔ I.pow ι) m k ≤ copies g (sheaf V ⊔ I.pow ι ⊔ sheaf X) m k := sorted_mono (fun _ _ => Lax.mono _ (by order)) k
  linarith [lenMod_mono hJ' (sup_le mono (le_sup_left.trans le))]

end GaussianFoundations.Boxes
