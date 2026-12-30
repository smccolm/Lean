-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Orders.Norm

noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf Filter Topology Finset
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {P P' U U' : ℕ → L.Sheaf Unit} {I : L.Sheaf Unit} {S : Set Site} {v : Spot (Lim (Lat L))} {τ : ℝ}

/-- Conditions for grid rule with fields `le`, `lies`, `null`. See `Places.Proof.Fills.bot`. -/
structure Fills (S : Set Site) (P U : ℕ → L.Sheaf Unit) (τ : ℝ) : Prop where
  le (n) : P n ≤ U n
  lies (n) : Lies S (P n)
  null (w : Lim (Lat L)) : Null fun n => τ * (w.seq n).col - fill (P n) (U n) (w.seq n)

/-- `∀ n, Lies S (U n) ∧ 0 < rk (sat (U n))`, as used in `Places.Proof.Fills.bot`, `Places.Proof.Fills.mul`. -/
def Ambient (S : Set Site) (U : ℕ → L.Sheaf Unit) : Prop := ∀ n, Lies S (U n) ∧ 0 < rk (sat (U n))

theorem Fills.bot (u : Ambient S U) : Fills S (fun _ => ⊥) U 0 := ⟨by simp, by simp, fun _ => Null.zero.mono fun n => by simp [fill_bot _ (u n).2]⟩

theorem Fills.mono (h : Fills S P U τ) {T τ'} (s : S ⊆ T) (l : τ' ≤ τ) : Fills T P U τ' :=
  ⟨h.le, fun n => Lies.mono (h.lies n) s, fun w => (h.null w).mono fun n => sub_le_sub_right (mul_le_mul_of_nonneg_right l (col_nonneg (w.seq n))) _⟩

theorem Ambient.prod {α : Type*} {S : α → Set Site} {U : α → ℕ → L.Sheaf Unit} (h : ∀ a, Ambient (S a) (U a)) (d : Pairwise fun a b => Disjoint (S a) (S b))
    (s : Finset α) : Ambient (⋃ a ∈ s, S a) fun n => ∏ a ∈ s, U a n := fun n =>
  ⟨Lies.prod fun a k => Lies.mono (h a n).1 (Set.subset_iUnion₂ (s := fun a _ => S a) a k),
    rk_finsetProd (I := (U · n)) (s := s) (fun a _ b _ k => Lies.apart (h a n).1 (h b n).1 (d k)) ▸ prod_pos fun a _ => (h a n).2⟩

theorem Fills.mul (h : Fills S P U τ) {T} (u : Ambient S U) (u' : Ambient T U') (d : Disjoint T S) :
    Fills (S ∪ T) (fun n => P n * U' n) (fun n => U n * U' n) τ := by
  have a n := Lies.apart (u' n).1 (u n).1 d
  refine ⟨fun n => (a n).symm.mul_le_mul_left (h.le n), fun n => Lies.mul (Lies.inl (h.lies n)) (Lies.inr (u' n).1), fun w => (h.null w).mono fun n => ?_⟩
  rw [mul_comm (P n), mul_comm (U n), fill, rk_mul (a n), Sheaf.mul_def, Sheaf.mul_def, cut_smul _ (Lies.apart (u' n).1 (h.lies n) d) (a n),
    mul_div_mul_left _ _ (u' n).2.ne', fill]

theorem Fills.sum {α : Type*} [LinearOrder α] [Fintype α] {P Q : α → ℕ → L.Sheaf Unit} {p τ : α → ℝ} {T} (u : Ambient S U) (u' : Ambient T U')
    (d : Disjoint S T) (h : ∀ i, ∀ s : Finset α, (∀ j ∈ s, j ≤ i) → Fills S (P i) U (∑ j ∈ s, p j)) (k : ∀ i, Fills T (Q i) U' (τ i))
    (m : Antitone τ) (z : ∀ i, 0 ≤ τ i) : Fills (S ∪ T) (fun n => univ.sup fun i => P i n * Q i n) (fun n => U n * U' n) (∑ i, τ i * p i) := by
  have h' i := h i ∅ (by simp)
  have l (s : Finset α) n : Lies S (s.sup (P · n)) := (Lies S).finsetSup fun i _ => (h' i).lies n
  have e (s : Finset α) n : (s.sup fun i => P i n * Q i n) ≤ s.sup (P · n) * U' n := Finset.sup_le fun i m =>
    ((Lies.apart (l s n) ((k i).lies n) d).mul_le_mul_left (le_sup (f := (P · n)) m)).trans ((Lies.apart (l s n) (u' n).1 d).mul_le_mul_right ((k i).le n))
  have b (s : Finset α) n : s.sup (P · n) ≤ U n := Finset.sup_le fun i _ => (h' i).le n
  refine ⟨fun n => (e _ n).trans ((Lies.apart (u n).1 (u' n).1 d).mul_le_mul_left (b _ n)),
    fun n => (Lies _).finsetSup fun i _ => Lies.mul (Lies.inl ((h' i).lies n)) (Lies.inr ((k i).lies n)), fun w => ?_⟩
  suffices ∀ (s : Finset α) θ, (∀ i ∈ s, θ ≤ τ i) → Null fun n => (∑ i ∈ s, τ i * p i - θ * ∑ i ∈ s, p i) * (w.seq n).col +
    θ * fill (s.sup (P · n)) (U n) (w.seq n) - fill (s.sup fun i => P i n * Q i n) (U n * U' n) (w.seq n) by simpa using this univ 0 fun i _ => z i
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact fun _ _ => Null.zero.mono fun n => by simp [fill_bot _ (u n).2, fill_bot _ (rk_mul (Lies.apart (u n).1 (u' n).1 d) ▸ mul_pos (u n).2 (u' n).2)]
  | insert i s o ih =>
    intro θ t
    choose y x r using fun n => exists_piece (w.seq n) (u n).2 (u' n).2 (b s n) ((h' i).le n) ((k i).le n) (e s n)
      (Lies.apart ((Lies S).prod (u n).1 ((Lies S).prod (l s n) ((h' i).lies n))) ((Lies T).prod (u' n).1 ((k i).lies n)) d)
    have c : Null fun n => τ i * (y n).col - fill (Q i n) (U' n) (y n) := (k i).null (w.ofLe y fun n =>
      (x n).trans_le ((sub_le_self _ ((fill_bot _ (u n).2).ge.trans (fill_mono _ bot_le _))).trans (fill_le ..)))
    refine (((ih (τ i) fun j h => m (o j h).le).add c).add (((h i (insert i s) (by simpa using fun j h => (o j h).le)).null w).mul
      (sub_nonneg.2 (t i (by simp))))).mono fun n => ?_
    simp only [sum_insert fun h => (o i h).false, sup_insert, sup_comm _ (s.sup _), x]
    linarith [r n, mul_le_mul_of_nonneg_left (fill_mono (w.seq n) (le_sup_right : P i n ≤ s.sup (P · n) ⊔ _) (U n)) (sub_nonneg.2 (t i (by simp)))]

open Classical in
theorem exists_grid {α : Type*} [LinearOrder α] [Fintype α] {m} {S : Fin m → Set Site} {U : Fin m → ℕ → L.Sheaf Unit} {P : Fin m → α → ℕ → L.Sheaf Unit}
    {p : Fin m → α → ℝ} (u : ∀ k, Ambient (S k) (U k)) (d : Pairwise fun a b => Disjoint (S a) (S b)) (z : ∀ k i, 0 ≤ p k i)
    (h : ∀ k i, ∀ s : Finset α, (∀ j ∈ s, j ≤ i) → Fills (S k) (P k i) (U k) (∑ j ∈ s, p k j)) {T : Set (Fin m → α)} (t : IsLowerSet T) :
    ∃ Y, Fills (⋃ k, S k) Y (fun n => ∏ k, U k n) (∑ b with b ∈ T, ∏ k, p k (b k)) ∧ ∀ n, Y n ≤ Finset.sup {b | b ∈ T} fun b => ∏ k, P k (b k) n := by
  induction m with
  | zero =>
    obtain rfl | n := T.eq_empty_or_nonempty
    · exact ⟨fun _ => ⊥, by simpa using Fills.bot (Ambient.prod u d univ), by simp⟩
    obtain rfl := n.eq_univ
    exact ⟨fun _ => ⊤, ⟨by simp [one_def], by simp, fun _ => by simpa [fill, one_def] using Null.zero⟩, by simp [one_def]⟩
  | succ m ih =>
    have d' := d.comp_of_injective (Fin.succ_injective m)
    have e : Disjoint (S 0) (⋃ k : Fin m, S k.succ) := Set.disjoint_iUnion_right.2 fun k => d (Fin.succ_ne_zero k).symm
    choose Y k l using fun i => ih (fun k => u k.succ) d' (fun k => z k.succ) (fun k => h k.succ) (T := {b | Fin.cons i b ∈ T})
      fun _ _ l => t (Fin.cons_le_cons.2 ⟨le_rfl, l⟩)
    have f := Fills.sum (u 0) (by simpa using Ambient.prod (fun k : Fin m => u k.succ) d' univ) e (h 0) k
      (fun i j l => sum_le_sum_of_subset_of_nonneg (fun b => by simpa using t (Fin.cons_le_cons.2 ⟨l, le_refl b⟩)) fun _ _ _ => prod_nonneg fun _ _ => z ..)
      fun _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => z ..
    refine ⟨fun n => univ.sup fun i => P 0 i n * Y i n, ?_, fun n => Finset.sup_le fun i _ => ?_⟩
    · simp only [Fin.prod_univ_succ]
      refine f.mono (Set.union_subset (Set.subset_iUnion S 0) (Set.iUnion_subset fun _ => Set.subset_iUnion S _)) (le_of_eq ?_)
      simp only [sum_filter, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type, sum_mul]
      simp [Fin.consEquiv, mul_comm]
    have a (b : Fin m → α) : Sheaf.Apart (P 0 i n) (∏ k, P k.succ (b k) n) :=
      .prod_right fun k _ => Lies.apart ((h _ _ ∅ (by simp)).lies n) ((h _ _ ∅ (by simp)).lies n) (d (Fin.succ_ne_zero k).symm)
    refine (Sheaf.smul_le_smul_right (.symm ((ApartFrom _).finsetSup fun b _ => (a b).symm)) (l i n)).trans ?_
    rw [smul_finsetSup fun b _ => a b]
    exact Finset.sup_le fun b m => le_sup_of_le (b := Fin.cons i b) (by simpa using m) (by simp [Fin.prod_univ_succ])

theorem tail_le_of_fills {a} (u : Ambient S U) (h : Fills S P U τ) (o : ∀ n, Sheaf.Apart (U n) I)
    (k : KillsAt v (.ofReal a) P (fun n => U n * I) U) : tail I v a ≤ 1 - τ := by
  obtain ⟨K, l, k⟩ := k (by simp)
  have e n (z w : Lat L) : cut I ⊤ (z + w) - cut I ⊤ z ≤ rest (U n * I) (P n) z / rk (sat (U n)) + cut (P n) (U n) w / rk (sat (U n)) := by
    fresh z Y X h (I.prod ((P n).prod (U n)))
    have s := rest_eq h (k.sat_le n)
    have t := cut_triangle w (X • (U n * I)) (Y • P n) (Y • U n)
    have r := rest_nonneg w s.1
    have c z : cut (U n * I) (U n) z = rk (sat (U n)) * cut I ⊤ z := by simpa using cut_smul z (o n) (G := ⊤) (by simp)
    have e := h.cut_add (F := U n * I) (G := U n) (by off_sites) ‹_› (by off_sites) ‹_› w
    rw [c, c, eq_div_iff h.pos.ne'] at e
    rw [cut_smul (U := Y) w ‹_› ‹_›, h.sat_eq] at t
    rw [rest] at r; rw [s.2]; have := h.pos; have := (u n).2; field_simp; linarith
  let x := Lim.of (own I)
  have b (w : Lim (Lat L)) := Null.le ((w.tendsto.const_mul (sheafCorank I - 1 + τ)).add (((x - K.rep) ⊓ w).tendsto.const_mul (rk (sat I)))) <|
    (k.null.add (h.null w)).mono fun n => by
      have := e n (K.rep.seq n) (w.seq n)
      rw [show col (((x - K.rep) ⊓ w).seq n) = _ from col_sub_inf (own I) _ _]
      have r := col_add (K.rep.seq n) (w.seq n)
      simp only [cut_top_eq_cork_mul_add, fill, col_eq] at this r ⊢; rw [r] at this; linarith
  rw [tail_eq_cork_add_rk_mul_tails]
  obtain z | p := (rk_nonneg (sat I)).eq_or_lt
  · obtain ⟨N, p, -⟩ := exists_thin v (α := Empty) nofun (s := nofun) nofun nofun (ε := nofun) nofun ∅
    have := b N.rep
    rw [← z] at this ⊢; nlinarith
  by_contra! c
  obtain ⟨t, q, c⟩ := exists_between ((div_lt_iff₀' p).2 (sub_lt_iff_lt_add'.2 c))
  rw [div_lt_iff₀' p] at q
  have z w (h : t * col w ≤ col ((x - K.rep) ⊓ w)) : col w ≤ 0 := by nlinarith [b w]
  have p : 0 < t := not_le.1 fun l => by
    obtain ⟨N, p, -⟩ := exists_thin v (α := Empty) nofun (s := nofun) nofun nofun (ε := nofun) nofun ∅
    exact p.not_ge (z _ ((mul_nonpos_of_nonpos_of_nonneg l p.le).trans (col_nonneg _)))
  refine c.not_ge (tails_le_of_ord x v p ((ord_mono (below_iff.2 ?_) v).trans l))
  obtain ⟨D, e⟩ := IdealMonoid₂.le_iff.1 (le_sup_right : K ≤ level x t ⊔ K)
  have d := IdealMonoid₂.col_rep_add K D
  rw [← e, IdealMonoid₂.col_congr (IdealMonoid₂.rep_sup ..), col_sup] at d
  refine sub_nonpos.1 (le_trans (by linarith) (z D.rep ?_))
  rw [col_sub_inf, ← IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_add K D), ← e, IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_sup ..), eq_sub_of_add_eq' d.symm]
  linarith [supermodular x (level x t).rep K.rep, level_max x p ((level x t).rep ⊓ K.rep)]

theorem exists_part (I : L.Sheaf Unit) (v) (b : ℝ≥0∞) {c : ℝ} (l : c ∈ Set.Ioo 0 1) : ∃ z : Lim (Lat L), ∀ S (Y X : ℕ → L.Sheaf Unit), Lies S I →
    (∀ n, lat (Y n) (X n) = z.seq n ∧ IsLat (Y n) (X n) ∧ Lies S (Y n) ∧ Lies S (X n) ∧ Sheaf.Apart (Y n) I ∧ Sheaf.Apart (X n) I) →
      ∃ P, Fills S P Y (c * (law I v).real (Set.Iic b)) ∧ KillsAt v b P (fun n => Y n * I) Y := by
  let x := Lim.of (own I)
  let t := 1 - c * (1 - tails (rand x) v b.toReal)
  refine ⟨(level x t).rep, fun S Y X i h => ?_⟩
  choose e h y y' a a' using h
  obtain rfl | f := eq_or_ne b ∞
  · exact ⟨Y, .mono (τ := 1) ⟨by simp, y, fun _ => by simpa [fill] using Null.zero⟩ le_rfl (by simp [l.2.le]), nofun⟩
  rw [← Set.compl_Ioi, MeasureTheory.probReal_compl_eq_one_sub measurableSet_Ioi, ← ENNReal.ofReal_toReal f, ← tail, tail_eq_cork_add_rk_mul_tails,
    show c * (1 - (sheafCorank I + _)) = rk (sat I) * (1 - t) by simp only [t, x, sheafCorank_unit]; ring]
  obtain z | z := (MeasureTheory.measureReal_le_one : tails (rand x) v b.toReal ≤ 1).eq_or_lt
  · exact ⟨_, (Fills.bot fun n => ⟨y n, (h n).lo.pos⟩).mono le_rfl (by simp [t, tails, z]),
      fun _ => ⟨0, by simp [ord_zero], by simp, by simp, Null.zero.mono fun n => div_nonpos_of_nonpos_of_nonneg (by simp [rest, cut_nonneg]) (by simp)⟩⟩
  change tails (rand x) v b.toReal < 1 at z
  have q : tails (rand x) v b.toReal < t := by simp only [t]; nlinarith [l.2]
  have s n : sat (X n * I) = sat (Y n * I) := ((h n).sat_smul (a n) (a' n)).symm
  refine ⟨fun n => X n * I ⊓ Y n, ⟨by simp, fun n => (Lies S).inf (Lies.mul (y' n) i) (y n), fun w => ?_⟩, fun _ =>
    ⟨_, ord_level_le x v (by simp only [t]; nlinarith [l.1]) q, by simp, fun n => (sat.mono inf_le_left).trans (s n).le, ?_⟩⟩
  · refine ((Null.of_tendsto (((x - (level x t).rep) ⊓ w).tendsto.sub (w.tendsto.const_mul t))
      (sub_nonpos.2 (norm_sub_level x (MeasureTheory.measureReal_nonneg.trans_lt q) w))).mul (rk_nonneg (sat I))).mono fun n => ?_
    have := (h n).cut_add (G := ⊤) (a n) (by simp) (a' n) (by simp) (w.seq n)
    simp only [← Sheaf.mul_def, Sheaf.mul_top, e, cut_top_eq_cork_mul_add] at this
    rw [fill, cut_inf, (h n).sat_eq, ← this, show col (((x - (level x t).rep) ⊓ w).seq n) = _ from col_sub_inf (own I) _ _,
      show ∀ y z : Lat L, (y + z).col = y.col + z.col from col_add]
    simp only [col_eq, sheafCorank_unit]; linarith
  refine ((Null.of_tendsto (Lim.tendsto _) (level x t).below).mul (rk_nonneg (sat I))).mono fun n => ?_
  refine (div_le_div_of_nonneg_right (rest_mono _ (s n).le le_rfl inf_le_left) (rk_nonneg (sat (Y n)))).trans (le_of_eq ?_)
  suffices ∀ z, rest (Y n * I) (X n * I) z / rk (sat (Y n)) = rk (sat I) * (lat (Y n) (X n) - z).col by rw [this, e]; rfl
  intro z
  rw [rest, len_mul_left (a' n) (a n) (h n).sat_eq.ge, mul_comm (Y n), mul_comm (X n), Sheaf.mul_def, Sheaf.mul_def, cut_smul z (a n).symm (a' n).symm,
    Lat.col_sub, (h n).col_inf, (h n).col, len_of_ge (h n).le, (h n).sat_eq]; ring

end GaussianFoundations.Places.Proof
