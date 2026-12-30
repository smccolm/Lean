-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Orders.GridRule
import GaussianModel.Foundations.Places.Orders.WordsAndQuantiles

noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {m : ℕ}

/-- Formula in the construction of formula. See `Places.Proof.Formula.mono`. -/
inductive Formula (I : Fin m → L.Sheaf Unit) : Finset (Fin m) → L.Sheaf Unit → ((Fin m → ℝ≥0∞) → ℝ≥0∞) → Prop
  | term {s k} : k ∈ s → Formula I s (I k) (· k)
  | top {s} : Formula I s ⊤ fun _ => 0
  | bot {s} : Formula I s ⊥ fun _ => ∞
  | sup {s F G φ ψ} : Formula I s F φ → Formula I s G ψ → Formula I s (F ⊔ G) fun e => min (φ e) (ψ e)
  | inf {s F G φ ψ} : Formula I s F φ → Formula I s G ψ → Formula I s (F ⊓ G) fun e => max (φ e) (ψ e)
  | mul {s t F G φ ψ} : Disjoint s t → Formula I s F φ → Formula I t G ψ → Formula I (s ∪ t) (F * G) fun e => φ e + ψ e

variable {I : Fin m → L.Sheaf Unit} {S : Fin m → Set Site} {s : Finset (Fin m)} {F : L.Sheaf Unit} {φ : (Fin m → ℝ≥0∞) → ℝ≥0∞} {v : Spot (Lim (Lat L))}

theorem exists_chain {α : Type*} [Fintype α] {S : Set Site} {R : α → Set Site} {Y : α → ℕ → L.Sheaf Unit} (l : Lies S F) (u : ∀ i, Ambient (R i) (Y i))
    (d : Pairwise fun i j => Disjoint (R i) (R j)) (e : ∀ i, Disjoint S (R i)) {i τ b}
    (h : ∃ P, Fills (S ∪ R i) P (Y i) τ ∧ KillsAt v b P (fun n => Y i n * F) (Y i)) :
    ∃ P, Fills (S ∪ ⋃ i, R i) P (fun n => ∏ i, Y i n) τ ∧ KillsAt v b P (fun n => (∏ i, Y i n) * F) fun n => ∏ i, Y i n := by
  classical
  obtain ⟨P, f, k⟩ := h
  have w := Ambient.prod u d (.erase .univ i)
  have o : Disjoint (⋃ j ∈ Finset.univ.erase i, R j) (S ∪ R i) := disjoint_iUnion₂_left.2 fun j h => (e j).symm.union_right (d (Finset.ne_of_mem_erase h))
  have y : Ambient (S ∪ R i) (Y i) := fun n => (u i n).imp_left Lies.inr
  have k := k.mul (.self (U := fun n => ∏ j ∈ .erase .univ i, Y j n) fun _ => le_rfl) fun n => Lies.apart
    ((Lies _).prod ((Lies _).prod (Lies.mul (y n).1 (Lies.inl l)) (f.lies n)) (y n).1) ((Lies _).prod ((Lies _).prod (w n).1 (w n).1) (w n).1) o.symm
  have f := f.mul y w o
  have c n := Finset.mul_prod_erase _ (Y · n) (Finset.mem_univ i)
  simp only [mul_right_comm _ F, c, add_zero] at k f
  exact ⟨_, f.mono (fun _ => by simp only [mem_union, mem_iUnion]; grind) le_rfl, k⟩

theorem exists_chains (l : ∀ k, Lies (S k) (I k)) (d : Pairwise fun a b => Disjoint (S a) (S b)) (B : Finset ℝ≥0∞) {c : ℝ} (q : c ∈ Ioo 0 1) (v) :
    ∃ (S : Fin m → Set Site) (U : Fin m → ℕ → L.Sheaf Unit), (Pairwise fun a b => Disjoint (S a) (S b)) ∧ ∀ k, Lies (S k) (I k) ∧ Ambient (S k) (U k) ∧
      (∀ n j, Sheaf.Apart (U k n) (I j)) ∧ ∀ i : B, ∃ P, Fills (S k) P (U k) (c * (law (I k) v).real (Iic i.1)) ∧ KillsAt v i.1 P (fun n => U k n * I k) (U k) := by
  choose z h using fun a : Fin m × B => exists_part (I a.1) v a.2.1 q
  choose Y X e t _ using fun a : (Fin m × B) × ℕ => ((z a.1).seq a.2).exists_rep (⊤ : L.Sheaf Unit)
  obtain ⟨A, a, i⟩ := exists_lies_family I
  obtain ⟨T, b, j⟩ := exists_lies_family (Sum.elim Y X)
  obtain ⟨g, p, o⟩ := exists_copies (Fin m × B) countable_empty b a (by simp)
  have y a n : Lies (g a '' T) (move (g a) (Y (a, n))) := Lies.image (j (.inl _)) _
  have x a n : Lies (g a '' T) (move (g a) (X (a, n))) := Lies.image (j (.inr _)) _
  have u k (i : B) : Ambient (g (k, i) '' T) fun n => move (g (k, i)) (Y ((k, i), n)) := fun n => ⟨y _ n, ((t _).move _).lo.pos⟩
  have w k := p.pairwise.comp_of_injective (Prod.mk_right_injective k)
  refine ⟨fun k => S k ∩ A ∪ ⋃ i, g (k, i) '' T, fun k n => ∏ i, move (g (k, i)) (Y ((k, i), n)), fun k k' n => ?_, fun k =>
    ⟨Lies.inl (Lies.inter (l k) (i k)), fun n => (Ambient.prod (u k) (w k) .univ n).imp_left fun h => Lies.inr (by simpa using h),
      fun n j => .prod_left fun _ _ => Lies.apart (y ..) (i j) (o _).symm, fun b =>
      exists_chain (Lies.inter (l k) (i k)) (u k) (w k) (fun _ => (o _).mono_left inter_subset_right) (i := b) <|
        h (k, b) _ _ (fun n => move (g (k, b)) (X ((k, b), n))) (Lies.inl (Lies.inter (l k) (i k))) fun n => ⟨(lat_move ..).trans (e _), (t _).move _,
          Lies.inr (y ..), Lies.inr (x ..), Lies.apart (y ..) (i k) (o _).symm, Lies.apart (x ..) (i k) (o _).symm⟩⟩⟩
  simp only [disjoint_union_left, disjoint_union_right, disjoint_iUnion_left, disjoint_iUnion_right]
  exact ⟨⟨(d n).mono inter_subset_left inter_subset_left, fun _ => (o _).symm.mono_right inter_subset_right⟩,
    fun _ => ⟨(o _).mono_left inter_subset_right, fun _ => p.pairwise (by simp [n])⟩⟩

theorem eq_of_tail_le {G : L.Sheaf Unit} {v : L.Place} {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ a, tail (F ⊔ G) v a ≤ μ.real (Ioi (.ofReal a))) (k : ∀ a, tail (F ⊓ G) v a ≤ ν.real (Ioi (.ofReal a)))
    (e : ∀ a, μ.real (Ioi (.ofReal a)) + ν.real (Ioi (.ofReal a)) = tail F v a + tail G v a) : law (F ⊔ G) v = μ ∧ law (F ⊓ G) v = ν := by
  have t := (tail_add_eq_iff v).2 fun a => (lenTo_sup_add_inf F G v a).antisymm <| by
    simp only [lenTo, ← integral_add (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
    exact integral_mono ((integrableOn_sub_tail ..).add (integrableOn_sub_tail ..)) ((integrableOn_sub_tail ..).add (integrableOn_sub_tail ..))
      fun a => by dsimp only; linarith [h a, k a, e a]
  constructor <;> exact ext_of_real_Ioi (by simp) fun a _ => show tail _ v a = _ by linarith [h a, k a, e a, t a]

namespace Formula
variable (h : Formula I s F φ)
include h

theorem continuous : Continuous φ := by induction h <;> fun_prop

theorem mono {e e'} (l : ∀ k ∈ s, e k ≤ e' k) : φ e ≤ φ e' := by
  induction h with
  | term h => exact l _ h
  | top | bot => rfl
  | sup _ _ a b => exact min_le_min (a l) (b l)
  | inf _ _ a b => exact max_le_max (a l) (b l)
  | mul _ _ _ a b => rw [Finset.forall_mem_union] at l; exact add_le_add (a l.1) (b l.2)

theorem factors : ∃ g : (s → ℝ≥0∞) → ℝ≥0∞, Measurable g ∧ φ = g ∘ fun e k => e k :=
  ⟨φ ∘ Function.updateFinset (0 : Fin m → ℝ≥0∞) s, h.continuous.measurable.comp measurable_updateFinset,
    funext fun _ => by apply le_antisymm <;> exact h.mono fun k m => by simp [Function.updateFinset, m]⟩

variable (l : ∀ k, Lies (S k) (I k))
include l

theorem lies : Lies (⋃ k ∈ s, S k) F := by
  induction h with
  | term h => exact Lies.mono (l _) (subset_iUnion₂ (s := fun k _ => S k) _ h)
  | top | bot => simp
  | sup | inf => in_class
  | mul _ _ _ a b => rw [Finset.set_biUnion_union]; exact Lies.mul (Lies.inl a) (Lies.inr b)

variable (d : Pairwise fun a b => Disjoint (S a) (S b))
include d

omit h l in
theorem disjoint {t} (k : Disjoint s t) : Disjoint (⋃ k ∈ s, S k) (⋃ k ∈ t, S k) :=
  disjoint_iUnion₂_left.2 fun _ a => disjoint_iUnion₂_right.2 fun _ b => d (k.forall_ne_finset a b)

theorem kills {P U : Fin m → ℕ → L.Sheaf Unit} {b} (u : ∀ k, Ambient (S k) (U k)) (p : ∀ k n, P k n ≤ U k n) (q : ∀ k n, Lies (S k) (P k n))
    (o : ∀ k n j, Sheaf.Apart (U k n) (I j)) (r : ∀ k, KillsAt v (b k) (P k) (fun n => U k n * I k) (U k)) :
    KillsAt v (φ b) (fun n => ∏ k ∈ s, P k n) (fun n => (∏ k ∈ s, U k n) * F) fun n => ∏ k ∈ s, U k n := by
  have w s n := (Ambient.prod u d s n).1
  have x (s : Finset _) n : Lies (⋃ k ∈ s, S k) (∏ k ∈ s, P k n) := Lies.prod fun k m => Lies.mono (q k n) (subset_iUnion₂ (s := fun k _ => S k) _ m)
  have y {s F φ} (h : Formula I s F φ) n := (Lies _).prod ((Lies _).prod (Lies.mul (w s n) (h.lies l)) (x s n)) (w s n)
  have z {s F φ} (h : Formula I s F φ) n : Sheaf.Apart (∏ k ∈ s, U k n) F :=
    .prod_left fun k _ => h.rec (fun _ => o ..) .top_right .bot_right (fun _ _ => .sup_right) (fun _ _ => .inf_right) fun _ _ _ => .mul_right
  have t (s : Finset _) : KillsAt v 0 (fun n => ∏ k ∈ s, P k n) (fun n => (∏ k ∈ s, U k n) * ⊤) fun n => ∏ k ∈ s, U k n := by
    simp only [Sheaf.mul_top]
    refine .self fun n => ?_
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons k s m ih =>
      have e : Disjoint (S k) (⋃ k ∈ s, S k) := by simpa only [Finset.set_biUnion_singleton] using disjoint d (Finset.disjoint_singleton_left.2 m)
      simp only [Finset.prod_cons]
      exact ((Lies.apart (u k n).1 (x s n) e).mul_le_mul_left (p k n)).trans ((Lies.apart (u k n).1 (w s n) e).mul_le_mul_right ih)
  induction h with
  | @term s k j =>
    have c (P : Fin m → ℕ → L.Sheaf Unit) n := Finset.mul_prod_erase s (P · n) j
    have a n := Lies.apart (y (.term (Finset.mem_singleton_self k)) n) (y (s := s.erase k) .top n) (disjoint d (by simp))
    simp only [Finset.prod_singleton] at a
    simpa only [mul_mul_mul_comm _ (I k), c, add_zero, Sheaf.mul_top (I k)] using (r k).mul (t (s.erase k)) a
  | top => exact t _
  | bot => exact fun h => (h rfl).elim
  | sup h k a b =>
    exact min_rec' (KillsAt v · _ _ _) (a.mono le_rfl (fun _ => le_rfl) fun n => (z (h.sup k) n).mul_le_mul_right le_sup_left)
      (b.mono le_rfl (fun _ => le_rfl) fun n => (z (h.sup k) n).mul_le_mul_right le_sup_right)
  | inf h k a b => exact (a.sup_inf b).2.mono le_rfl (by simp) fun n => ((z h n).mul_inf (z k n)).ge
  | @mul _ _ F _ _ _ e h k a b =>
    simpa only [Finset.prod_union e, mul_mul_mul_comm _ F] using a.mul b fun n => Lies.apart (y h n) (y k n) (disjoint d e)

theorem grid_le (B : Finset ℝ≥0∞) (v : L.Place) (a) :
    (Measure.pi fun k => law (I k) v).real {e | ∃ b, (∀ k, b k ∈ B) ∧ e ≤ b ∧ φ b ≤ .ofReal a} ≤ 1 - tail F v a := by
  classical
  replace h : Formula I .univ F φ := by simpa using h.mul disjoint_compl_right .top
  let C (i : B) : Set ℝ≥0∞ := Iic i.1 ∩ ⋂ j < i, Ioi j.1
  let T : Set (Fin m → B) := {b | φ (fun k => (b k).1) ≤ .ofReal a}
  refine le_trans (b := ∑ b with b ∈ T, ∏ k, (law (I k) v).real (C (b k))) ?_ ?_
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le {b | b ∈ T} fun b => univ.pi fun k => C (b k)).trans (by simp [Measure.real]))
    rintro e ⟨b, m, l, p⟩
    choose i x using fun k => exists_minimal_le_of_wellFoundedLT (fun i : B => e k ≤ i.1) ⟨b k, m k⟩ (l k)
    exact mem_biUnion (x := i) (Finset.mem_filter.2 ⟨by simp, (h.mono fun k _ => (x k).1).trans p⟩)
      fun k _ => ⟨(x k).2.1, mem_iInter₂.2 fun j l => not_le.1 ((x k).2.not_prop_of_lt l)⟩
  refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (f := fun c => ∑ b with b ∈ T, ∏ k, c * (law (I k) v).real (C (b k)))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with c q
  obtain ⟨S, U, d, r⟩ := exists_chains l d B q v
  choose l u o P f r using r
  obtain ⟨Y, y, e⟩ := exists_grid (P := P) (p := fun k i => c * (law (I k) v).real (C i)) (T := T) u d (fun _ _ => mul_nonneg q.1.le (by simp))
    (fun k i s l => (f k i).mono le_rfl <| by
      rw [← Finset.mul_sum, ← measureReal_biUnion_finset (((pairwise_disjoint_on C).2 fun i j l => disjoint_left.2 fun _ a b =>
        (mem_Iic.1 a.1).not_gt (mem_Ioi.1 (mem_iInter₂.1 b.2 i l))).set_pairwise _) fun _ _ => measurableSet_Iic.inter (.iInter fun _ => .iInter fun _ => measurableSet_Ioi)]
      exact mul_le_mul_of_nonneg_left (measureReal_mono (iUnion₂_subset fun j m _ a => mem_Iic.2 ((mem_Iic.1 a.1).trans (Subtype.coe_le_coe.2 (l j m))))) q.1.le)
    fun _ _ l => (h.mono fun k _ => l k).trans
  refine le_sub_comm.1 (tail_le_of_fills (Ambient.prod u d .univ) (y.mono (by simp) (le_of_eq (by congr))) (fun n => .prod_left fun k _ =>
    h.rec (fun _ => o ..) .top_right .bot_right (fun _ _ => .sup_right) (fun _ _ => .inf_right) fun _ _ _ => .mul_right) (.mono ?_ le_rfl e fun _ => le_rfl))
  suffices ∀ t : Finset _, (∀ b ∈ t, b ∈ T) → KillsAt v (.ofReal a) (fun n => t.sup fun b => ∏ k, P k (b k) n) (fun n => (∏ k, U k n) * F)
    fun n => ∏ k, U k n from this _ (by simp)
  intro t m
  induction t using Finset.cons_induction with
  | empty => exact fun _ => ⟨0, (ord_zero v).le.trans (by simp), by simp, by simp, Null.zero.mono fun n =>
      div_nonpos_of_nonpos_of_nonneg (by simp [rest, cut_nonneg]) (by simp)⟩
  | cons b t _ ih =>
    rw [Finset.forall_mem_cons] at m
    exact ((h.kills l d u (fun k => (f k (b k)).le) (fun k => (f k _).lies) o fun k => r k _).sup_inf (ih m.2)).1.mono (max_le m.1 le_rfl)
      (fun _ => (Finset.sup_cons _).le) (by simp)

theorem tail_le (v : L.Place) (a) : tail F v a ≤ ((Measure.pi fun k => law (I k) v).map φ).real (Ioi (.ofReal a)) := by
  refine le_of_forall_lt fun t k => ?_
  obtain ⟨b, q, k⟩ := exists_lt_tail ((tail_max F v a).symm ▸ k)
  rw [map_measureReal_apply h.continuous.measurable measurableSet_Ioi, ← compl_compl (φ ⁻¹' _),
    probReal_compl_eq_one_sub (h.continuous.measurable measurableSet_Ioi).compl]
  refine k.trans_le (le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (by simp) ?_))
  obtain ⟨D, c, x, -, y⟩ := exists_countable_dense_bot_top ℝ≥0∞
  have := c.to_subtype
  let E (B : Finset D) := {e | ∃ r, (∀ k, r k ∈ B.image (·.1)) ∧ e ≤ r ∧ φ r ≤ .ofReal b}
  have w : Monotone E := fun _ _ l _ => Exists.imp fun _ => And.imp_left fun m k => Finset.image_subset_image l (m k)
  refine (measure_mono fun e (p : ¬ENNReal.ofReal a < φ e) => ?_).trans (w.measure_iUnion.trans_le (iSup_le fun B =>
    (ENNReal.le_ofReal_iff_toReal_le (by simp) (by simp)).2 (h.grid_le l d _ v b)))
  have z : e ∈ closure (univ.pi fun k => Ici (e k) ∩ D) := mem_closure_pi.2 fun k _ => (eq_top_or_lt_top (e k)).elim
    (fun h => subset_closure ⟨self_mem_Ici, y _ (h ▸ isTop_top)⟩) fun h => closure_mono (inter_subset_inter_left _ Ioi_subset_Ici_self)
      (closure_minimal (x.open_subset_closure_inter isOpen_Ioi) isClosed_closure ((closure_Ioi' ⟨_, h⟩).ge self_mem_Ici))
  obtain ⟨r, o, z⟩ := mem_closure_iff.1 z _ (isOpen_lt h.continuous (continuous_const (y := .ofReal b)))
    ((not_lt.1 p).trans_lt (ENNReal.ofReal_lt_ofReal_iff'.2 (max_lt_iff.1 q)))
  exact mem_iUnion_of_mem (Finset.univ.image fun k => ⟨r k, (z k trivial).2⟩) ⟨r, fun k => Finset.mem_image_of_mem Subtype.val
    (Finset.mem_image_of_mem (fun k => (⟨r k, _⟩ : D)) (Finset.mem_univ k)), fun k => (z k trivial).1, le_of_lt o⟩

theorem law_eq (v : L.Place) : law F v = (Measure.pi fun k => law (I k) v).map φ := by
  let μ := Measure.pi fun k => law (I k) v
  have two {s F G φ ψ} (h : Formula I s F φ) (k : Formula I s G ψ) (a : law F v = μ.map φ) (b : law G v = μ.map ψ) :=
    have i {F φ} (h : Formula I s F φ) : IsProbabilityMeasure (μ.map φ) := ⟨by simp [Measure.map_apply h.continuous.measurable]⟩
    have := i (h.sup k)
    have := i (h.inf k)
    eq_of_tail_le (fun x => (h.sup k).tail_le l d v x) (fun x => (h.inf k).tail_le l d v x) fun x => by
      simp only [tail, a, b, map_measureReal_apply, h.continuous.measurable, k.continuous.measurable, (h.sup k).continuous.measurable,
        (h.inf k).continuous.measurable, measurableSet_Ioi]
      rw [← measureReal_union_add_inter (μ := μ) (s := φ ⁻¹' _) (k.continuous.measurable measurableSet_Ioi), add_comm]
      congr 2 <;> ext <;> simp
  induction h with
  | term => exact (measurePreserving_eval (fun k => law (I k) v) _).map_eq.symm
  | top => simpa using law_sheaf (X := (⊤ : L.Sub Unit)) (by simp) v
  | bot => simpa using law_sheaf (X := (⊥ : L.Sub Unit)) (by simp) v
  | sup h k a b => exact (two h k a b).1
  | inf h k a b => exact (two h k a b).2
  | mul e h k a b =>
    rw [law_mul (Lies.apart (h.lies l) (k.lies l) (disjoint d e)), a, b]
    refine (IndepFun.map_add_eq_map_conv_map h.continuous.measurable k.continuous.measurable ?_).symm
    obtain ⟨⟨f, x, rfl⟩, g, y, rfl⟩ := h.factors, k.factors
    exact ((iIndepFun_pi (μ := fun k => law (I k) v) fun _ => aemeasurable_id).indepFun_finset _ _ e measurable_pi_apply).comp x y

end Formula

theorem atLeast_eq_sorted {I : ℕ → L.Sheaf Unit} (h : Separate I m) (k) : atLeast (.range m) I k = sorted I m k := by
  let X i : ((Fin m → ℝ≥0∞) → ℝ≥0∞)ᵒᵈ := OrderDual.toDual fun e => if l : i < m then e ⟨i, l⟩ else 0
  let R F (φ : ((Fin m → ℝ≥0∞) → ℝ≥0∞)ᵒᵈ) := Formula (fun i : Fin m => I i) .univ F (OrderDual.ofDual φ)
  have x i (l : i < m) : R (I i) (X i) := by simpa [R, X, l] using Formula.term (I := fun i : Fin m => I i) (Finset.mem_univ ⟨i, l⟩)
  have a := sorted_rel R .top .bot .sup .inf x k
  have b : R (atLeast (.range m) I k) (atLeast (.range m) X k) := by
    simp only [atLeast]
    have y (t : Finset ℕ) (l : t ⊆ .range m) : R (t.inf I) (t.inf X) := by
      induction t using Finset.cons_induction with
      | empty => exact .top
      | cons i t _ ih => rw [Finset.cons_subset] at l; simp only [Finset.inf_cons]; exact (x i (Finset.mem_range.1 l.1)).inf (ih l.2)
    refine Finset.induction_on' ((Finset.range m).powersetCard k) .bot fun t _ l _ _ ih => ?_
    simp only [Finset.sup_insert]; exact (y t (Finset.mem_powersetCard.1 l).1).sup ih
  have e n k : atLeast (.range n) X k = sorted X n k := by
    induction n generalizing k with
    | zero => cases k <;> simp
    | succ n ih => cases k; simp; rw [Finset.range_add_one, atLeast_insert (by simp), ← Finset.sup_inf_distrib_right, ← atLeast, ih, ih, sorted_succ]
  have w : words I m k ≤ atLeast (.range m) I k := (words_eq_sup h k).trans_le (Finset.sup_mono_fun fun _ _ => prod_le_inf ..)
  have u := atLeast_le_sorted I m k
  have s := (sat.mono u).antisymm ((sat_words h k).ge.trans (sat.mono w))
  have t := (hiddenLength_anti w (s.trans (sat_words h k).symm).le).trans_eq (hiddenLength_words h k)
  obtain ⟨S, l, d⟩ := h
  have d : Pairwise fun i j : Fin m => Disjoint (S i) (S j) := (pairwise_disjoint_on _).2 fun i j => d j j.2 i
  have y v := (Formula.law_eq (e m k ▸ b) (fun i => l i i.2) d v).trans (Formula.law_eq a (fun i => l i i.2) d v).symm
  exact eq_of_le u s.ge (by simpa only [hid, locLen, tail, sheafCorank, s, y, sub_le_sub_iff_right] using t)

end GaussianFoundations.Places.Proof
