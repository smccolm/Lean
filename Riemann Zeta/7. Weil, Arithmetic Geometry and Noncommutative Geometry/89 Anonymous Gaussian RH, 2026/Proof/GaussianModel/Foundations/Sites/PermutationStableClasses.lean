-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sites.Packing
import GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology Set

section lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem exists_chain_of_dense [CompleteSpace α] {p : Set α} (hp : IsClosed p) (bot : ⊥ ∈ p) (top : ⊤ ∈ p)
    (h : ∀ a ∈ p, ∀ b ∈ p, a < b → ∃ c ∈ p, a < c ∧ c < b) : ∃ C ⊆ p, IsChain (· ≤ ·) C ∧ Icc 0 (rk (⊤ : α)) ⊆ rk '' C := by
  obtain ⟨C, ⟨sub, ch⟩, max⟩ := zorn_subset {C : Set α | C ⊆ p ∧ IsChain (· ≤ ·) C} fun F hF c =>
    ⟨⋃₀ F, ⟨sUnion_subset fun _ m => (hF m).1, (pairwise_sUnion c.directedOn).2 fun _ m => (hF m).2⟩, fun _ => subset_sUnion_of_mem⟩
  have mem {a} (m : a ∈ p) (k : ∀ b ∈ C, a ≤ b ∨ b ≤ a) : a ∈ C :=
    max (y := insert a C) ⟨insert_subset m sub, ch.insert fun b m _ => k b m⟩ (subset_insert ..) (mem_insert ..)
  have cl : IsClosed C := isClosed_of_closure_subset fun a m => mem (closure_minimal sub hp m) fun b k =>
    closure_minimal (t := Iic b ∪ Ici b) (fun _ m => ch.total m k) (isClosed_Iic.union isClosed_Ici) m
  have iso : Isometry fun a : C => rk a.1 := .of_dist_eq fun a b => by
    obtain l | l := ch.total a.2 b.2
    · rw [Subtype.dist_eq, dist_of_le l, dist_comm]; exact abs_of_nonneg (sub_nonneg.2 (rk_mono l))
    · rw [dist_comm a, Subtype.dist_eq, dist_of_le l]; exact abs_of_nonneg (sub_nonneg.2 (rk_mono l))
  have := cl.completeSpace_coe
  have closed : IsClosed (rk '' C) := image_eq_range rk C ▸ iso.isClosedEmbedding.isClosed_range
  refine ⟨C, sub, ch, fun t m => ?_⟩
  obtain ⟨_, ⟨⟨a, ma, rfl⟩, la⟩, ha⟩ := ((isCompact_Icc (a := 0) (b := t)).inter_left closed).exists_isGreatest
    ⟨0, ⟨⊥, mem bot (by simp), rk_bot⟩, le_rfl, m.1⟩
  obtain ⟨_, ⟨⟨b, mb, rfl⟩, lb⟩, hb⟩ := ((isCompact_Icc (a := t) (b := rk (⊤ : α))).inter_left closed).exists_isLeast
    ⟨_, ⟨⊤, mem top (by simp), rfl⟩, m.2, le_rfl⟩
  have le {a b} (ma : a ∈ C) (mb : b ∈ C) (l : rk a ≤ rk b) : a ≤ b := (ch.total ma mb).elim id fun k => (eq_of_le_of_rk_le k l).ge
  have side c (mc : c ∈ C) : c ≤ a ∨ b ≤ c := (le_total (rk c) t).imp (fun l => le mc ma (ha ⟨⟨c, mc, rfl⟩, rk_nonneg c, l⟩))
    fun l => le mb mc (hb ⟨⟨c, mc, rfl⟩, l, rk_mono le_top⟩)
  obtain rfl | l := (le ma mb (la.2.trans lb.1)).eq_or_lt
  · exact ⟨a, ma, la.2.antisymm lb.1⟩
  obtain ⟨c, pc, l, l'⟩ := h a (sub ma) b (sub mb) l
  exact ((side c (mem pc fun d md => (side d md).symm.imp l'.le.trans l.le.trans')).elim l.not_ge l'.not_ge).elim

end lattice

variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y : L.Sub κ} {Q Q' : L.Sub Unit} {A : Set Site} {t : ℝ}

/-- Conditions for permutation stable classes with fields `mono`, `rk_eq`. See `IsScale.rk_eq_max`. -/
structure IsScale [Ranked L] (F : ℝ → L.Sub Unit) : Prop where
  mono : Monotone F
  rk_eq {t : ℝ} : 0 ≤ t → t ≤ 1 → rk (F t) = t

namespace IsScale
variable [Ranked L] {F : ℝ → L.Sub Unit} (h : IsScale F)
include h

theorem eq_bot (l : t ≤ 0) : F t = ⊥ := le_bot_iff.1 ((h.mono l).trans (rk_eq_zero.1 (h.rk_eq le_rfl zero_le_one)).le)
theorem eq_top (l : 1 ≤ t) : F t = ⊤ := eq_of_le_of_rk_le le_top (by simpa [h.rk_eq zero_le_one le_rfl] using rk_mono (h.mono l))

theorem rk_eq_max (t) : rk (F t) = max 0 (min 1 t) := by
  obtain l | l := le_total t 0
  · simp [h.eq_bot l, l]
  obtain k | k := le_total t 1
  · simp [h.rk_eq l k, l, k]
  · simp [h.eq_top k, k]

theorem lipschitz : LipschitzWith 1 F := .mk_one fun s t => by
  wlog l : s ≤ t generalizing s t
  · simpa only [dist_comm] using this t s (le_of_not_ge l)
  rw [dist_of_le (h.mono l), h.rk_eq_max, h.rk_eq_max, Real.dist_eq]; grind

protected theorem continuous : Continuous F := h.lipschitz.continuous

end IsScale

variable [Tensor L]

/-- Conditions for permutation stable classes with fields `closed`, `perm`. See `Class.Ample.toIsCopyClosedClass`. -/
structure Class.IsCopyClosedClass (P : Class L) : Prop where
  closed : P.Closed
  perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → P (perm g X)

/-- Structure for permutation stable classes with fields `packing`. See `Class.Ample.exists_rk`. -/
structure Class.Ample (P : Class L) : Prop extends P.IsCopyClosedClass where
  packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ P Φ

namespace Class.IsCopyClosedClass
variable {P : Class L} (h : P.IsCopyClosedClass)
include h

theorem of_layer (i : Indep X Q) (i' : Indep X Q') (l : Q' < Q) (m : P (Q'.pow ι ⊔ X ⊓ Q.pow ι)) : P X := by
  obtain ⟨S, T, cS, cT, d, oX, o⟩ := (show Indep X (Q.prod Q') by indep).exists_countable
  have oQ : On T Q := by simpa using (On T).map (f := .fst) o
  have oQ' : On T Q' := by simpa using (On T).map (f := .snd) o
  obtain ⟨g, c, -⟩ := exists_copies ℕ cS cT cS d
  obtain ⟨t, l', l⟩ := exists_between (rk_strictMono l)
  have t0 := (rk_nonneg _).trans_lt l'
  have lim := (tendsto_binTail_one (rk_nonneg Q) (rk_le_one Q) l (k := fun j => ⌈t * j⌉₊)
    (.of_forall fun j => (Nat.ceil_lt_add_one (by positivity)).le)).const_sub 1
  have lim' := tendsto_binTail_zero (rk_nonneg Q') (rk_le_one Q') l' (.of_forall fun j => Nat.le_ceil (t * j))
  refine (h.closed ι).mem_of_tendsto (b := atTop) (f := fun j : ℕ => sorted (fun a => Sited.perm (g a) (Q'.pow ι ⊔ X ⊓ Q.pow ι)) j ⌈t * j⌉₊)
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (by simpa only [sub_self, mul_zero, add_zero] using (lim'.const_mul (Nat.card ι : ℝ)).add (lim.const_mul (rk X)))))
    (.of_forall fun j => P.sorted fun a _ => h.perm _ m)
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp only [Hom.map_sup, Hom.map_inf, Lax.map_pow, On.fixed oX (c.fix _), dist_eq_excess_add_excess]
  rw [← c.rk_sorted oQ, ← c.rk_sorted oQ', ← rk_pow]
  gcongr
  · grw [sorted_mono (Y := fun a => X ⊔ (Sited.perm (g a) Q').pow ι) fun _ _ => by order,
      sorted_sup_pow (fun a _ => c.indep_shared oX oQ' a) (Nat.ceil_le.2 (mul_le_of_le_one_left j.cast_nonneg (l.le.trans (rk_le_one Q)))),
      excess_sup_le₂, excess_self₃, zero_add, excess_le_rk₂]
  · rw [← exc_pow_eq_rk_mul_one_sub (.symm (.sorted fun a _ => (c.indep_shared oX oQ a).symm))]
    refine (excess_mono₃ le_rfl (sorted_mono (fun _ _ => le_sup_right) _)).trans ?_
    grw [sorted_inf_pow (fun a _ => c.indep_shared oX oQ a) (by positivity), excess_inf_le₂, excess_self₃, zero_add]

theorem of_inf_pow (i : Indep X Q) (n : Q ≠ ⊥) (m : P (X ⊓ Q.pow ι)) : P X := h.of_layer i .bot_right n.bot_lt (by simpa)

theorem of_sup_pow (i : Indep X Q) (n : Q ≠ ⊤) (m : P (X ⊔ Q.pow ι)) : P X := h.of_layer .top_right i n.lt_top (by simpa [sup_comm] using m)

theorem of_tens (i : Indep X Y) (n : Y ≠ ⊥) (m : P (X.tens Y)) : P X := by
  obtain ⟨k, n⟩ : ∃ k, Y.map (.pull fun _ : Unit => k) ≠ ⊥ := by
    contrapose! n
    exact le_bot_iff.1 fun y m => mem_bot.2 (funext fun k => by simpa using congrFun (mem_bot.1 ((n k).le ⟨y, m, rfl⟩)) ())
  refine h.of_inf_pow (by indep) n ?_
  rw [← tens_unit, tens_map i]; in_class

theorem of_tens_right (i : Indep X Y) (n : X ≠ ⊥) (m : P (X.tens Y)) : P Y := h.of_tens i.symm n (tens_comm X Y ▸ P.reindex m)

end Class.IsCopyClosedClass

namespace Class.Ample
variable {P : Class L} (h : P.Ample)
include h

theorem exists_packing (ι : Type) [Finite ι] [Nonempty ι] (hA : A.Countable) : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ P Φ ∧ On Aᶜ Φ :=
  let ⟨Φ, p, m⟩ := h.packing ι; let ⟨g, o⟩ := exists_on_compl hA Φ; ⟨_, p.perm g, h.perm g m, o⟩

variable [Complete L]

theorem exists_scale (hA : A.Countable) : ∃ F : ℝ → L.Sub Unit, IsScale F ∧ (∀ t, P (F t)) ∧
    ∃ T : Set Site, T.Countable ∧ Disjoint A T ∧ ∀ t, On T (F t) := by
  obtain ⟨C, sub, ch, all⟩ := exists_chain_of_dense (h.closed Unit) P.bot P.top fun X mX Y mY l => by
    obtain ⟨S, c, oX, oY⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
    obtain ⟨Φ, p, m, o⟩ := h.exists_packing Bool c
    have e := rk_sup_inf_pow (On.indep_compl oY o).base (On.indep_compl oX o).base l.le
    have := rk_strictMono l
    simp [p.rk_base] at e
    exact ⟨_, P.sup mX (P.inf mY (P.packBase m)), le_sup_left.lt_of_ne (ne_of_apply_ne rk (by linarith)),
      (_root_.sup_le l.le inf_le_left).lt_of_ne (ne_of_apply_ne rk (by linarith))⟩
  choose F m e using fun t : ℝ => all (a := max 0 (min 1 t)) (by simp)
  have s : IsScale F := ⟨fun s t l => (ch.total (m s) (m t)).elim id fun k => (eq_of_le_of_rk_le k (by rw [e, e]; gcongr)).ge,
    fun l k => by simp [e, l, k]⟩
  obtain ⟨T, c, o⟩ := exists_on_of_continuous s.continuous
  obtain ⟨g, d⟩ := Site.exists_disjoint c hA
  exact ⟨fun t => Sited.perm g (F t), ⟨fun _ _ l => Lax.mono _ (s.mono l), fun l k => by simp [s.rk_eq l k]⟩, fun t => h.perm g (sub (m t)),
    _, c.image g, d, fun t => On.image (o t) g⟩

theorem exists_rk (hA : A.Countable) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ Q : L.Sub Unit, P Q ∧ On Aᶜ Q ∧ rk Q = t :=
  let ⟨F, s, m, _, _, d, o⟩ := h.exists_scale hA; ⟨F t, m t, On.compl (o t) d, s.rk_eq h0 h1⟩

end Class.Ample
end GaussianFoundations
