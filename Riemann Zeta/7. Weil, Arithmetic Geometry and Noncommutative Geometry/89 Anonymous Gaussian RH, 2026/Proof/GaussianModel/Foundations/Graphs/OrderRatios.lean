-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Tail

noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι]

private theorem tail_mem (I : L.Sheaf Unit) (v a) : tail I v a ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Conditions for order ratios with fields `sorted`, `mul`. See `Graphs.Gap.add`. -/
structure Amplifies (R : L.Sheaf Unit → L.Sheaf Unit → Prop) : Prop where
  sorted {I I'} : R I I' → ∀ m k, ∃ K K', R K K' ∧ ∀ v a,
    tail K v a = 1 - binTail (1 - tail I v a) m k ∧ tail K' v a = 1 - binTail (1 - tail I' v a) m k
  mul {I I' J J'} : R I I' → R J J' → ∃ K K', R K K' ∧ ∀ v : L.Place, law K v = law I v ∗ law J v ∧ law K' v = law I' v ∗ law J' v

variable {R : L.Sheaf Unit → L.Sheaf Unit → Prop} {v v' : L.Place} {a b a' b' : ℝ} {I I' J J' K : L.Sheaf Unit}

theorem Amplifies.flip (h : Amplifies R) : Amplifies (flip R) where
  sorted r m k := let ⟨K, K', r, e⟩ := h.sorted r m k; ⟨K', K, r, fun v a => (e v a).symm⟩
  mul r s := let ⟨K, K', r, e⟩ := h.mul r s; ⟨K', K, r, fun v => (e v).symm⟩

/-- Predicate for order ratios used in `Graphs.Gap.add`, `Graphs.Gap.nat_mul`. -/
def Gap (R : L.Sheaf Unit → L.Sheaf Unit → Prop) (v v' : L.Place) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ I I', R I I' ∧ tail I v a < ε ∧ 1 - ε < tail I' v' b

theorem Amplifies.gap (h : Amplifies R) (r : R I I') (l : tail I v a < tail I' v' b) : Gap R v v' a b := by
  intro ε hε
  obtain ⟨t, h1, h2⟩ := exists_between (sub_lt_sub_left l 1)
  have m1 := tail_mem I v a
  have m2 := tail_mem I' v' b
  have t0 : 0 ≤ t := by linarith [m2.2]
  have l1 := tendsto_binTail_zero (p := 1 - tail I' v' b) (k := fun m => ⌈t * m⌉₊) (by linarith [m2.2]) (by linarith [m2.1]) h1
    (.of_forall fun m => Nat.le_ceil _)
  have l2 := tendsto_binTail_one (p := 1 - tail I v a) (k := fun m => ⌈t * m⌉₊) (by linarith [m1.2]) (by linarith [m1.1]) h2
    (.of_forall fun m => (Nat.ceil_lt_add_one (by positivity)).le)
  obtain ⟨m, e1, e2⟩ := ((l1.eventually_lt_const hε).and (l2.eventually_const_lt (sub_lt_self 1 hε))).exists
  obtain ⟨K, K', r, e⟩ := h.sorted r m ⌈t * m⌉₊
  exact ⟨K, K', r, by rw [(e v a).1]; linarith, by rw [(e v' b).2]; linarith⟩

theorem tail_add_bounds (e : law K v = law I v ∗ law J v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tail K v (a + b) ≤ tail I v a + tail J v b ∧ tail I v a * tail J v b ≤ tail K v (a + b) := by
  unfold tail
  rw [e, Measure.conv, map_measureReal_apply (by fun_prop) measurableSet_Ioi, ENNReal.ofReal_add ha hb]
  constructor
  · refine (measureReal_mono (s₂ := Ioi (ENNReal.ofReal a) ×ˢ univ ∪ univ ×ˢ Ioi (ENNReal.ofReal b)) fun x hx => ?_).trans
      ((measureReal_union_le _ _).trans (by simp))
    by_contra n
    simp only [mem_union, Set.mem_prod, mem_Ioi, mem_univ, and_true, true_and, not_or, not_lt] at n
    exact (add_le_add n.1 n.2).not_gt hx
  · rw [← measureReal_prod_prod]; exact measureReal_mono fun x hx => ENNReal.add_lt_add hx.1 hx.2

theorem Gap.add (h : Amplifies R) (g : Gap R v v' a b) (g' : Gap R v v' a' b') (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    Gap R v v' (a + a') (b + b') := by
  intro ε hε
  obtain ⟨I, I', r, h1, h2⟩ := g _ (half_pos hε)
  obtain ⟨J, J', s, h3, h4⟩ := g' _ (half_pos hε)
  obtain ⟨K, K', r, e⟩ := h.mul r s
  refine ⟨K, K', r, by linarith [(tail_add_bounds (e v).1 ha ha').1], ?_⟩
  nlinarith [(tail_add_bounds (e v').2 hb hb').2, mul_nonneg (sub_nonneg.2 (tail_mem I' v' b).2) (sub_nonneg.2 (tail_mem J' v' b').2)]

theorem Gap.nat_mul (h : Amplifies R) (g : Gap R v v' a b) (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) : Gap R v v' (n * a) (n * b) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using g
  | succ n _ ih => simpa [add_mul] using ih.add h g (by positivity) (by positivity) ha hb

/-- Predicate for order ratios used in `Graphs.Concordant.cross`, `Graphs.Concordant.exists_ratio`. -/
def Concordant (R : L.Sheaf Unit → L.Sheaf Unit → Prop) (v v' : L.Place) : Prop :=
  ∀ ⦃I I' J J'⦄, R I I' → R J J' → ∀ ⦃a a' b b' : ℝ⦄, 0 ≤ a → a < a' → 0 ≤ b' → b' < b →
    (tail J v a' - tail I v a) + (tail I' v' b - tail J' v' b') ≤ 1

theorem Concordant.cross (c : Concordant R v v') (h : Amplifies R) (r : R I I') (s : R J J') (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (l : tail I v a < tail I' v' b) (l' : tail J' v' b' < tail J v a') : a' * b ≤ a * b' := by
  by_contra! n
  have pa : 0 < a' := ha'.lt_of_ne (by rintro rfl; nlinarith)
  obtain ⟨j, j', hj, hj', h1, h2⟩ : ∃ j j' : ℕ, 1 ≤ j ∧ 1 ≤ j' ∧ j * a < j' * a' ∧ j' * b' < j * b := by
    obtain ⟨j, hj⟩ := exists_nat_gt (a' * b' / (a' * b - a * b'))
    have j0 : (0 : ℝ) < j := lt_of_le_of_lt (div_nonneg (by positivity) (by linarith)) hj
    rw [div_lt_iff₀ (by linarith)] at hj
    refine ⟨j, ⌊j * a / a'⌋₊ + 1, by exact_mod_cast j0, by simp, ?_, ?_⟩ <;> push_cast
    · rw [← div_lt_iff₀ pa]; exact Nat.lt_floor_add_one _
    · have := (le_div_iff₀ pa).1 (Nat.floor_le (a := j * a / a') (by positivity))
      refine lt_of_mul_lt_mul_right ?_ ha'
      nlinarith [mul_le_mul_of_nonneg_right this hb']
  obtain ⟨I, I', r, e1, e2⟩ := (h.gap r l).nat_mul h ha hb hj (1 / 4) (by norm_num)
  obtain ⟨J', J, s, e3, e4⟩ := (h.flip.gap s l').nat_mul h.flip hb' ha' hj' (1 / 4) (by norm_num)
  linarith [c r s (by positivity) h1 (by positivity) h2]

/-- `t < tail I v 0 ∧ ∃ n : ℕ, tail I v n < t`, as used in `Graphs.Concordant.exists_ratio`, `Graphs.Isolated.crosses`. -/
def Crosses (I : L.Sheaf Unit) (t : ℝ) (v : L.Place) : Prop := t < tail I v 0 ∧ ∃ n : ℕ, tail I v n < t

theorem Concordant.exists_ratio (c : Concordant R v v') (h : Amplifies R) (s : R J J') {t : ℝ} (x : Crosses J t v) (x' : Crosses J' t v') :
    ∃ c > 0, ∀ I I', R I I' → ∀ b, tail I v (c * b) = tail I' v' b := by
  let S := {c : ℝ | 0 ≤ c ∧ ∃ b > 0, ∃ I I', R I I' ∧ tail I v (c * b) < tail I' v' b}
  have mem {I I' a b} (r : R I I') (ha : 0 ≤ a) (hb : 0 < b) (l : tail I v a < tail I' v' b) : a / b ∈ S :=
    ⟨by positivity, b, hb, I, I', r, by rwa [div_mul_cancel₀ _ hb.ne']⟩
  have ne : S.Nonempty := by
    obtain ⟨b, hb, l⟩ := exists_lt_tail x'.1
    obtain ⟨n, hn⟩ := x.2
    exact ⟨_, mem s n.cast_nonneg hb (hn.trans l)⟩
  have low {J J' a b} (s : R J J') (ha : 0 ≤ a) (hb : 0 ≤ b) (l : tail J' v' b < tail J v a) : a ≤ sInf S * b := by
    have : S ⊆ {c | a ≤ c * b} := fun d ⟨d0, e, e0, I, I', r, k⟩ =>
      le_of_mul_le_mul_right (by linarith [c.cross h r s (by positivity) e0.le ha hb k l]) e0
    exact closure_minimal this (isClosed_le (by fun_prop) (by fun_prop)) (csInf_mem_closure ne ⟨0, fun _ h => h.1⟩)
  have pos : 0 < sInf S := by
    obtain ⟨a, ha, l⟩ := exists_lt_tail x.1
    obtain ⟨n, hn⟩ := x'.2
    exact pos_of_mul_pos_left (ha.trans_le (low s ha.le n.cast_nonneg (hn.trans l))) n.cast_nonneg
  have key I I' (r : R I I') b (hb : 0 ≤ b) : tail I v (sInf S * b) = tail I' v' b := by
    refine le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
    · obtain ⟨a, ha, l⟩ := exists_lt_tail l
      exact (low r (le_trans (by positivity) ha.le) hb l).not_gt ha
    · obtain ⟨e, he, l⟩ := exists_lt_tail l
      have := (le_div_iff₀ (hb.trans_lt he)).1 (csInf_le ⟨0, fun _ h => h.1⟩ (mem r (by positivity) (hb.trans_lt he) l))
      nlinarith
  refine ⟨_, pos, fun I I' r b => (le_total 0 b).elim (key I I' r b) fun hb => ?_⟩
  simpa [tail, ENNReal.ofReal_of_nonpos hb, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos pos.le hb)] using key I I' r 0 le_rfl

end GaussianFoundations.Graphs
