-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable {Y Z : ℝ → α}

/-- `rk (Y t) + (rk (⊤ : α) - rk (Y (-t)))`, as used in `Flag.tails_eq`, `Flag.tails_nonneg`. -/
def tails (Y : ℝ → α) (t : ℝ) : ℝ := rk (Y t) + (rk (⊤ : α) - rk (Y (-t)))

theorem tails_nonneg (Y : ℝ → α) (t : ℝ) : 0 ≤ tails Y t := add_nonneg (by simp) (sub_nonneg.2 (rk_le_top _))

theorem tails_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (u : μ.real univ = rk (⊤ : α)) (h : ∀ t, μ.real (Ici t) = rk (Y t)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Ici t ∪ (Ici (-t))ᶜ) = tails Y t := by
  rw [measureReal_union (disjoint_compl_right_iff_subset.2 (by simpa)) (by measurability), measureReal_compl measurableSet_Ici, u, h, h, tails]

/-- Conditions for steps with fields `anti`, `summable`. See `Flag.le_reg`. -/
structure Tame (Y : ℝ → α) : Prop where
  anti : Antitone Y
  summable : Summable fun k : ℕ => k * tails Y k

theorem sum_tails_le (y : Flag α) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), k * tails y k ≤ ‖y‖ ^ 2 := by
  let g (k : ℕ) := (Ici (k : ℝ) ∪ (Ici (-k : ℝ))ᶜ).indicator fun _ => (k : ℝ)
  have i k : Integrable (g k) y.law := (integrable_const _).indicator (by measurability)
  have l x : ∑ k ∈ Finset.range (n + 1), g k x ≤ n ^ 2 ∧ ∑ k ∈ Finset.range (n + 1), g k x ≤ x ^ 2 := by
    induction n with
    | zero => simp [g, sq_nonneg]
    | succ n ih =>
      have := n.cast_nonneg (α := ℝ)
      rw [Finset.sum_range_succ, show g (n + 1) x = _ from indicator_apply ..]; push_cast; split_ifs with h
      · obtain h | h := h <;> simp only [mem_compl_iff, mem_Ici, not_le] at h <;> constructor <;> nlinarith
      · constructor <;> nlinarith
  refine le_trans (le_of_eq ?_) ((integral_mono (integrable_finsetSum _ fun k _ => i k) y.integrable_sq fun x => (l x).2).trans y.norm_sq.ge)
  rw [integral_finsetSum _ fun k _ => i k]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_indicator_const _ (by measurability), tails_eq y.law_univ y.law_Ici (by simp), mul_comm]; rfl

namespace Tame

theorem of_le (anti : Antitone Y) {g : ℕ → ℝ} (s : Summable fun k : ℕ => k * g k) (h : ∀ᶠ k : ℕ in atTop, tails Y k ≤ g k) : Tame Y :=
  ⟨anti, s.of_norm_bounded_eventually_nat (h.mono fun k h => by rw [Real.norm_of_nonneg (mul_nonneg (by simp) (tails_nonneg ..))]; gcongr)⟩

theorem of_bounded (anti : Antitone Y) {a b : ℝ} (ha : Y a = ⊤) (hb : Y b = ⊥) : Tame Y := by
  refine of_le (g := 0) anti (by simp) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (-a) b)).mono fun k h => ?_)
  rw [max_le_iff, neg_le] at h
  simp [tails, top_unique (ha ▸ anti h.1), bot_unique (hb ▸ anti h.2)]

theorem of_exp (anti : Antitone Y) {C c : ℝ} (hc : 0 < c) (h : ∀ᶠ t in atTop, tails Y t ≤ C * Real.exp (-c * t)) : Tame Y :=
  of_le anti (((Real.summable_pow_mul_exp_neg_nat_mul 1 hc).mul_left C).congr fun _ => by ring) (tendsto_natCast_atTop_atTop.eventually h)

theorem of_sub (anti : Antitone Y) {φ : ℕ → ℝ} (pos : ∀ k, 0 ≤ φ k) (s : Summable φ) (h : ∀ k : ℕ, tails Y (k + 1) ≤ φ k - φ (k + 1)) : Tame Y := by
  refine ⟨anti, (summable_nat_add_iff 1).1 (summable_of_sum_range_le (fun _ => mul_nonneg (by positivity) (tails_nonneg ..)) fun n =>
    le_trans ?_ (s.sum_le_tsum (.range n) fun k _ => pos k))⟩
  refine le_trans ?_ (sub_le_self _ (mul_nonneg n.cast_nonneg (pos n)))
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ]; push_cast at *; nlinarith [h n, n.cast_nonneg (α := ℝ)]

theorem exists_law (h : Tame Y) (left : ∀ t, Tendsto (fun s => rk (Y s)) (𝓝[<] t) (𝓝 (rk (Y t)))) : ∃ μ, IsLaw Y μ := by
  have s : Summable fun k : ℕ => tails Y k := h.summable.of_norm_bounded_eventually_nat <| (eventually_ge_atTop 1).mono fun k l => by
    rw [Real.norm_of_nonneg (tails_nonneg ..)]; exact le_mul_of_one_le_left (tails_nonneg ..) (by simpa)
  have z : Tendsto (tails Y) atTop (𝓝 0) := (tendsto_iff_tendsto_subseq_of_antitone (fun a b l =>
    add_le_add (rk_mono (h.anti l)) (sub_le_sub_left (rk_mono (h.anti (neg_le_neg l))) _)) tendsto_natCast_atTop_atTop).2 s.tendsto_atTop_zero
  have bot : Tendsto (fun t => rk (Y t)) atBot (𝓝 (rk (⊤ : α))) := by
    simpa using (squeeze_zero (fun t => sub_nonneg.2 (rk_le_top (Y t))) (by simp [tails]) (z.comp tendsto_neg_atBot_atTop)).const_sub (rk (⊤ : α))
  obtain ⟨μ, _, e⟩ := exists_tail (F := fun t => rk (Y t)) (fun a b l => rk_mono (h.anti l)) (fun t => continuousWithinAt_Iio_iff_Iic.1 (left t))
    (squeeze_zero (by simp) (by simp [tails, rk_le_top]) z) bot
  have u := tendsto_nhds_unique (tail_atBot μ) (by simpa only [e] using bot)
  refine ⟨μ, ‹_›, u, e, (memLp_two_iff_integrable_sq (by fun_prop)).2 ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall sq_nonneg)).2 ?_⟩⟩
  let g (k : ℕ) := (Ici (k : ℝ) ∪ (Ici (-k : ℝ))ᶜ).indicator fun _ => ENNReal.ofReal (2 * k + 1)
  have l (x : ℝ) (n : ℕ) (h : n ≤ ⌈|x|⌉₊) : ENNReal.ofReal (n ^ 2) = ∑ k ∈ .range n, g k x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := Nat.lt_ceil.1 h
      rw [Finset.sum_range_succ, ← ih (by omega), show g n x = _ from indicator_of_mem (by simp; grind) _, ← ENNReal.ofReal_add (by simp) (by positivity)]
      push_cast; ring_nf
  refine (lintegral_mono (g := fun x => ∑' k, g k x) fun x => le_trans ?_ ((l x _ le_rfl).trans_le (ENNReal.sum_le_tsum _))).trans_lt ?_
  · rw [← sq_abs]; gcongr; exact Nat.le_ceil _
  rw [lintegral_tsum fun k => (measurable_const.indicator (by measurability)).aemeasurable]
  refine lt_of_eq_of_lt (tsum_congr fun k => ?_) ((h.summable.mul_left 2).add s).tsum_ofReal_lt_top
  rw [lintegral_indicator_const (by measurability), ← ofReal_measureReal, tails_eq u e (by simp), ← ENNReal.ofReal_mul (by positivity)]; ring_nf

end Tame

/-- `⟨Y, h.anti, h.exists_law left⟩`, as used in `Flag.coe_ofSteps`, `Flag.reg`. -/
def ofSteps (Y : ℝ → α) (h : Tame Y) (left : ∀ t, Tendsto (fun s => rk (Y s)) (𝓝[<] t) (𝓝 (rk (Y t)))) : Flag α := ⟨Y, h.anti, h.exists_law left⟩

@[simp] theorem coe_ofSteps (h left) : ⇑(ofSteps Y h left) = Y := rfl

/-- `∀ ⦃s t⦄, s < t → Y t ≤ Z s ∧ Z t ≤ Y s`, as used in `Flag.Near.ae`, `Flag.Near.le`. -/
def Near (Y Z : ℝ → α) : Prop := ∀ ⦃s t⦄, s < t → Y t ≤ Z s ∧ Z t ≤ Y s

theorem Near.ae (h : Near Y Z) (anti : Antitone Y) : ∀ᵐ t, Y t = Z t := by
  filter_upwards [(rk_strictMono.monotone.comp_antitone anti).countable_not_continuousAt.ae_notMem volume] with t c
  have c : ContinuousAt (rk ∘ Y) t := not_not.1 c
  have := (c.tendsto.comp ((continuous_sub_left t).tendsto' 0 t (by simp))).sub (c.tendsto.comp ((continuous_const_add t).tendsto' 0 t (by simp)))
  rw [sub_self] at this
  refine dist_le_zero.1 (ge_of_tendsto (this.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun d (p : 0 < d) => ?_))
  have a := sub_lt_self t p; have b := lt_add_of_pos_right t p
  exact (dist_eq_rk ..).trans_le (sub_le_sub (rk_mono (sup_le (anti a.le) (h a).2)) (rk_mono (le_inf (anti b.le) (h b).1)))

theorem Near.le {y : Flag α} (h : Near y Z) (t : ℝ) : Z t ≤ y t := ge_of_tendsto (y.tendsto_lt t) (eventually_nhdsWithin_of_forall fun _ l => (h l).2)
theorem Near.eq {y z : Flag α} (h : Near y Z) (h' : Near z Z) : y = z := ext_ae (EventuallyEq.trans (h.ae y.antitone) (.symm (h'.ae z.antitone)))
theorem Near.isIn {y : Flag α} (h : Near y Z) {P : α → Prop} (c : IsClosed {a | P a}) (H : ∀ t, P (Z t)) : y.In P :=
  y.in_of_ae c ((h.ae y.antitone).mono fun t e => e ▸ H t)

variable [CompleteSpace α]

theorem exists_leftLim (h : Monotone Y ∨ Antitone Y) (t : ℝ) : ∃ a, Tendsto Y (𝓝[<] t) (𝓝 a) :=
  (exists_tendsto (Y := fun s : Iio t => Y s) (h.imp (fun h _ _ l => h l) fun h _ _ l => h l)).imp fun _ => (tendsto_comp_coe_Iio_atTop).1

theorem tendsto_leftLim (h : Antitone Y) (t : ℝ) : Tendsto Y (𝓝[<] t) (𝓝 (Y.leftLim t)) := tendsto_leftLim_of_tendsto (exists_leftLim (.inr h) t)

theorem tendsto_rightLim (h : Antitone Y) (t : ℝ) : Tendsto Y (𝓝[>] t) (𝓝 (Y.rightLim t)) := tendsto_rightLim_of_tendsto <|
  (exists_leftLim (Y := fun s => Y (-s)) (.inl fun _ _ l => h (neg_le_neg l)) (-t)).imp fun _ l => (l.comp tendsto_neg_nhdsGT).congr (by simp)

theorem near_leftLim (h : Antitone Y) : Near Y.leftLim Y := fun s t l =>
  ⟨le_of_tendsto (tendsto_leftLim h t) (mem_of_superset (Ioo_mem_nhdsLT l) fun _ m => h m.1.le),
    ge_of_tendsto (tendsto_leftLim h s) (eventually_nhdsWithin_of_forall fun _ m => h (lt_trans m l).le)⟩

theorem near_rightLim (h : Antitone Y) : Near Y Y.rightLim := fun s t l =>
  ⟨ge_of_tendsto (tendsto_rightLim h s) (mem_of_superset (Ioo_mem_nhdsGT l) fun _ m => h m.2.le),
    le_of_tendsto (tendsto_rightLim h t) (eventually_nhdsWithin_of_forall fun _ m => h (l.trans m).le)⟩

theorem antitone_leftLim (h : Antitone Y) : Antitone Y.leftLim := antitone_iff_forall_lt.2 fun _ _ l =>
  let ⟨_, a, b⟩ := exists_between l
  (near_leftLim h b).1.trans (near_leftLim h a).2

/-- Construction for steps used in `Flag.le_reg`, `Flag.reg_le`. -/
def reg (Y : ℝ → α) (h : Tame Y) : Flag α := by
  refine ofSteps Y.leftLim ⟨antitone_leftLim h.anti, ?_⟩ fun t =>
    tendsto_rk ((continuousWithinAt_leftLim_Iic (tendsto_leftLim h.anti t)).mono Iio_subset_Iic_self)
  refine (summable_nat_add_iff 1).1 ((h.summable.mul_left 2).of_norm_bounded_eventually_nat ((eventually_ge_atTop 1).mono fun k l => ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (tails_nonneg ..)), ← mul_assoc]
  refine mul_le_mul (by norm_cast; omega) ?_ (tails_nonneg ..) (by positivity)
  exact add_le_add (rk_mono (near_leftLim h.anti (by simp)).1) (sub_le_sub_left (rk_mono (near_leftLim h.anti (by simp)).2) _)

theorem near_reg (h : Tame Y) : Near (reg Y h) Y := near_leftLim h.anti
theorem le_reg (h : Tame Y) (t : ℝ) : Y t ≤ reg Y h t := (near_reg h).le t
theorem reg_le (h : Tame Y) {s t : ℝ} (l : s < t) : reg Y h t ≤ Y s := (near_reg h l).1
theorem reg_ae (h : Tame Y) : ∀ᵐ t, reg Y h t = Y t := (near_reg h).ae (antitone _)
theorem tendsto_reg (h : Tame Y) (t : ℝ) : Tendsto Y (𝓝[<] t) (𝓝 (reg Y h t)) := tendsto_leftLim h.anti t

end GaussianFoundations.Flag
