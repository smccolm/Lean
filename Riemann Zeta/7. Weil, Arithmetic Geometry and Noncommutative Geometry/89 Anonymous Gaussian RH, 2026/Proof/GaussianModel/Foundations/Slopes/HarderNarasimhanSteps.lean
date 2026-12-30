-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.RankDegreeLattice
import GaussianModel.Foundations.LinearAlgebra.Lattice

noncomputable section
namespace GaussianFoundations.HarderNarasimhanLattice
open Filter Topology MeasureTheory Set
variable {α β : Type*} [Lattice α] [Lattice β] {P : α → Prop} {r d : α → ℝ} {a b c x : α} {s t w : ℝ}

/-- Conditions for harder narasimhan steps with fields `out`. See `HarderNarasimhanLattice.law_eq`. -/
class IsComplete (S : HarderNarasimhanLattice P r d) : Prop where
  out {a b : α} {x : ℕ → α} {c : ℕ → ℝ} {ρ δ : ℝ} : Pair P a b → (∀ n, P (x n) ∧ a ≤ x n ∧ x n ≤ b) →
    Tendsto (fun p : ℕ × ℕ => r (x p.1 ⊔ x p.2)) atTop (𝓝 ρ) → Tendsto c atTop (𝓝 δ) → (∀ n, c n ≤ d (x n)) →
      ∃ y, P y ∧ a ≤ y ∧ y ≤ b ∧ r y = ρ ∧ δ ≤ d y

/-- Construction for harder narasimhan steps used in `hn`. -/
theorem ofRank [OrderBot α] [RankLattice α] (h : ∀ {x y}, P x → P y → P (x ⊔ y) ∧ P (x ⊓ y) ∧ d x + d y ≤ d (x ⊔ y) + d (x ⊓ y))
    (bdd : ∃ C, ∀ x, P x → d x ≤ C) : HarderNarasimhanLattice P rk d :=
  ⟨fun a b => (h a b).1, fun a b => (h a b).2.1, fun _ _ => rk_mono, fun _ _ => rk_sup_add_inf .., fun a b => (h a b).2.2,
    fun _ _ l e => ((rk_strictMono l).ne e).elim, fun _ => bdd.imp fun _ h x p _ => h x p⟩

private theorem tfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst
private theorem tsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd

theorem isComplete_of_closed [OrderBot α] [RankLattice α] [CompleteSpace α] (S : HarderNarasimhanLattice P rk d) (cl : ∀ c, IsClosed {x | P x ∧ c ≤ d x}) :
    S.IsComplete := by
  refine ⟨fun {a b x c ρ δ} _ hx hρ hc hd => ?_⟩
  have t : Tendsto (fun n => rk (x n)) atTop (𝓝 ρ) := by simpa [Function.comp_def] using hρ.comp tendsto_atTop_diagonal
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (u := x) <| cauchySeq_iff_tendsto_dist_atTop_0.2 <| by
    simpa [dist_eq_excess_add_excess, exc, sup_comm] using (hρ.sub (t.comp tsnd)).add (hρ.sub (t.comp tfst))
  have H e (l : e < δ) : P y ∧ e ≤ d y := (cl e).mem_of_tendsto hy ((hc.eventually_const_le l).mono fun n h => ⟨(hx n).1, h.trans (hd n)⟩)
  exact ⟨y, (H _ (sub_one_lt δ)).1, ge_of_tendsto' hy fun n => (hx n).2.1, le_of_tendsto' hy fun n => (hx n).2.2,
    tendsto_nhds_unique ((continuous_rk.tendsto y).comp hy) t, le_of_forall_lt_imp_le_of_dense fun e l => (H e l).2⟩

variable (S : HarderNarasimhanLattice P r d)

/-- `∀ x, P x → a ≤ x → x ≤ b → r x = r a → x = a`, as used in `HarderNarasimhanLattice.law_eq`, `HarderNarasimhanLattice.saturated`. -/
def Saturated (_ : HarderNarasimhanLattice P r d) (a b : α) : Prop := ∀ x, P x → a ≤ x → x ≤ b → r x = r a → x = a

theorem saturated [OrderBot α] [RankLattice α] (S : HarderNarasimhanLattice P rk d) (a b : α) : S.Saturated a b := fun _ _ l _ e => (eq_of_le_of_rk_le l e.le).symm

/-- Construction for harder narasimhan steps used in `HarderNarasimhanLattice.step`. -/
def Best (a b : α) (t : ℝ) : Set α := {x | P x ∧ a ≤ x ∧ x ≤ b ∧ S.h0 a b (-t) ≤ d x - d a - t * (r x - r a)}

open Classical in
/-- `if h : ∃ x, IsGreatest (S.Best a b t) x then h.choose else a`, as used in `HarderNarasimhanLattice.le_step`, `HarderNarasimhanLattice.step_le`. -/
def step (a b : α) (t : ℝ) : α := if h : ∃ x, IsGreatest (S.Best a b t) x then h.choose else a

open Classical in
/-- Construction for harder narasimhan steps used in `HarderNarasimhanLattice.law_eq`, `HarderNarasimhanLattice.law_Ici`. -/
def law (a b : α) : Measure ℝ :=
  if h : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, μ.real (Ici t) = r (S.step a b t) - r a then h.choose else 0

instance : IsFiniteMeasure (S.law a b) := by unfold law; split_ifs with h; exacts [h.choose_spec.1, inferInstance]

variable [S.IsComplete] (h : Pair P a b)
include h

private theorem step_spec (t : ℝ) : IsGreatest (S.Best a b t) (S.step a b t) ∧
    ∀ ρ > r (S.step a b t), ∃ ε > 0, ∀ x, P x → a ≤ x → x ≤ b → S.h0 a b (-t) - ε ≤ d x - d a - t * (r x - r a) → r x < ρ := by
  let A := {ρ | ∃ ε > 0, ∀ x, P x → a ≤ x → x ≤ b → S.h0 a b (-t) - ε ≤ d x - d a - t * (r x - r a) → r x < ρ}
  have bdd : BddBelow A := ⟨r a, fun ρ ⟨ε, hε, H⟩ => le_of_not_gt fun l => (sub_lt_self (S.h0 a b (-t)) hε).not_ge <|
    S.h0_le h fun x hx k k' => le_of_not_gt fun _ => by linarith [H x hx k k' (by linarith), S.mono h.1 hx k]⟩
  have up ρ (l : sInf A < ρ) : ρ ∈ A := by
    obtain ⟨σ, ⟨ε, hε, H⟩, l⟩ := exists_lt_of_csInf_lt (s := A) ⟨r b + 1, 1, one_pos, fun x hx _ k _ => by linarith [S.mono hx h.2 k]⟩ l
    exact ⟨ε, hε, fun x a b c d => (H x a b c d).trans l⟩
  obtain ⟨e, -, pos, te⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ex n : ∃ x, (P x ∧ a ≤ x ∧ x ≤ b) ∧ S.h0 a b (-t) - e n ≤ d x - d a - t * (r x - r a) ∧ sInf A - e n ≤ r x := by
    by_contra! H
    exact notMem_of_lt_csInf (sub_lt_self _ (pos n)) bdd ⟨_, pos n, fun x a b c => H x ⟨a, b, c⟩⟩
  choose x hx hd hr using ex
  have T : Tendsto (fun p : ℕ × ℕ => r (x p.1 ⊔ x p.2)) atTop (𝓝 (sInf A)) := by
    refine tendsto_order.2 ⟨fun ρ l => ?_, fun ρ l => ?_⟩
    · filter_upwards [(te.comp tfst).eventually_lt_const (sub_pos.2 l)] with p (_ : e p.1 < _)
      linarith [hr p.1, S.mono (hx p.1).1 (S.sup (hx p.1).1 (hx p.2).1) le_sup_left]
    obtain ⟨ε, hε, H⟩ := up ρ l
    filter_upwards [((te.comp tfst).add (te.comp tsnd)).eventually_lt_const (u := ε) (by simpa)] with ⟨m, n⟩ (l : e m + e n < _)
    refine H _ (S.sup (hx m).1 (hx n).1) (le_sup_of_le_left (hx m).2.1) (sup_le (hx m).2.2 (hx n).2.2) ?_
    linear_combination l.le + hd m + hd n + S.supermodular (hx m).1 (hx n).1 + t * S.modular (hx m).1 (hx n).1 +
      S.le_h0 h (S.inf (hx m).1 (hx n).1) (le_inf (hx m).2.1 (hx n).2.1) (inf_le_of_left_le (hx m).2.2) (-t)
  have T' : Tendsto (fun n => r (x n)) atTop (𝓝 (sInf A)) := by simpa [Function.comp_def] using T.comp tendsto_atTop_diagonal
  obtain ⟨y, hy, k, k', ry, dy⟩ := IsComplete.out (S := S) h hx T
    (((te.const_sub (S.h0 a b (-t))).add_const (d a)).add ((T'.sub_const (r a)).const_mul t)) fun n => by linarith [hd n]
  rw [← ry] at dy up
  have G : IsGreatest (S.Best a b t) y := by
    refine ⟨⟨hy, k, k', by linarith⟩, fun z ⟨hz, l, l', dz⟩ => ?_⟩
    have p := S.sup hz hy
    have : r (z ⊔ y) = r y := (S.mono hy p le_sup_right).antisymm' <| le_of_forall_gt fun ρ hρ => by
      obtain ⟨ε, hε, H⟩ := up ρ hρ
      refine H _ p (le_sup_of_le_left l) (sup_le l' k') ?_
      linear_combination hε.le + dy + dz + S.supermodular hz hy + t * S.modular hz hy +
        S.le_h0 h (S.inf hz hy) (le_inf l k) (inf_le_of_left_le l') (-t)
    refine sup_eq_right.1 (S.eq_of_le ⟨hy, p, le_sup_right⟩ this.le ?_).symm
    linear_combination S.le_h0 h p (le_sup_of_le_left l) (sup_le l' k') (-t) + dy + t * this
  have E : ∃ x, IsGreatest (S.Best a b t) x := ⟨y, G⟩
  rw [step, dite_eq_left E, E.choose_spec.unique G]; exact ⟨G, up⟩

theorem step_mem (t : ℝ) : P (S.step a b t) := (S.step_spec h t).1.1.1
theorem le_step (t : ℝ) : a ≤ S.step a b t := (S.step_spec h t).1.1.2.1
theorem step_le (t : ℝ) : S.step a b t ≤ b := (S.step_spec h t).1.1.2.2.1
theorem pair_step (t : ℝ) : Pair P a (S.step a b t) := ⟨h.1, S.step_mem h t, S.le_step h t⟩
theorem step_pair (t : ℝ) : Pair P (S.step a b t) b := ⟨S.step_mem h t, h.2, S.step_le h t⟩

theorem h0_step (t : ℝ) : S.h0 a b (-t) = d (S.step a b t) - d a - t * (r (S.step a b t) - r a) :=
  (S.step_spec h t).1.1.2.2.2.antisymm (by linarith [S.le_h0 h (S.step_mem h t) (S.le_step h t) (S.step_le h t) (-t)])

theorem h1_step (t : ℝ) : S.h1 a b (-t) = d (S.step a b t) - d b + t * (r b - r (S.step a b t)) := by rw [h1, S.h0_step h]; ring

theorem le_step_of_max (hx : P x) (l : a ≤ x) (l' : x ≤ b) (H : S.h0 a b (-t) ≤ d x - d a - t * (r x - r a)) : x ≤ S.step a b t :=
  (S.step_spec h t).1.2 ⟨hx, l, l', H⟩

theorem ge_step (t : ℝ) : S.QuotientSlopesGe a (S.step a b t) t := fun x hx l l' => by
  linarith [S.h0_step h t, S.le_h0 h hx l (l'.trans (S.step_le h t)) (-t)]

theorem le_quot_step (t : ℝ) : S.Le (S.step a b t) b t := fun x hx l l' => by
  linarith [S.h0_step h t, S.le_h0 h hx ((S.le_step h t).trans l) l' (-t)]

variable {S} in
theorem QuotientSlopesGe.le_step (H : S.QuotientSlopesGe c x t) (hx : Pair P c x) (l : c ≤ S.step a b t) (l' : x ≤ b) : x ≤ S.step a b t := by
  have p := S.step_mem h t
  refine le_sup_left.trans (S.le_step_of_max h (S.sup hx.2 p) (le_sup_of_le_right (S.le_step h t)) (sup_le l' (S.step_le h t)) ?_)
  linear_combination S.h0_step h t + H _ (S.inf hx.2 p) (le_inf hx.3 l) inf_le_left + S.supermodular hx.2 p + t * S.modular hx.2 p

theorem step_anti : Antitone (S.step a b) := fun s t l =>
  ((S.ge_step h t).mono (S.step_mem h t) l).le_step h (S.pair_step h t) (S.le_step h s) (S.step_le h t)

theorem pair_steps (l : t ≤ s) : Pair P (S.step a b s) (S.step a b t) := ⟨S.step_mem h s, S.step_mem h t, S.step_anti h l⟩

theorem step_eq_right : S.step a b t = b ↔ S.QuotientSlopesGe a b t :=
  ⟨fun e => e ▸ S.ge_step h t, fun H => (S.step_le h t).antisymm (H.le_step h h (S.le_step h t) le_rfl)⟩

theorem step_eq_left (H : S.Le a b s) (l : s < t) : S.step a b t = a := by
  have p := S.pair_step h t
  have h1 := H _ p.2 p.3 (S.step_le h t)
  have e : r (S.step a b t) = r a := by nlinarith [S.ge_step h t a h.1 le_rfl p.3, S.rank_nonneg p]
  exact (S.eq_of_le p e.le (by simpa [e] using h1)).symm

theorem Mor.step {S : HarderNarasimhanLattice P r d} [S.IsComplete] {P' : β → Prop} {r' d' : β → ℝ} {T : HarderNarasimhanLattice P' r' d'} [T.IsComplete] {f g} {a' b' : β}
    (m : Mor S T f g) (h' : Pair P' a' b') (ha : f a ≤ a') (hb : f b ≤ b') (t : ℝ) : f (S.step a b t) ≤ T.step a' b' t := by
  have p := S.pair_step h t
  have q : Pair P' (f a) (f (S.step a b t)) := ⟨m.image p.1, m.image p.2, m.gc.monotone_l p.3⟩
  exact (m.ge p q le_rfl (sup_eq_left.2 q.3) (S.ge_step h t)).le_step h' q (ha.trans (T.le_step h' t)) ((m.gc.monotone_l (S.step_le h t)).trans hb)

theorem step_of_between {a' b'} (h' : Pair P a' b') (ha : a ≤ a') (hb : b' ≤ b) (l : a' ≤ S.step a b t) (l' : S.step a b t ≤ b') :
    S.step a' b' t = S.step a b t :=
  ((S.ge_step h' t).le_step h (S.pair_step h' t) l ((S.step_le h' t).trans hb)).antisymm
    (((S.ge_step h t).quot ha).le_step h' ⟨h'.1, S.step_mem h t, l⟩ (S.le_step h' t) l')

theorem step_sub_step (s t : ℝ) : S.step a (S.step a b s) t = S.step a b (max s t) := by
  obtain l | l := le_total s t
  · rw [max_eq_right l]; exact S.step_of_between h (S.pair_step h s) le_rfl (S.step_le h s) (S.le_step h t) (S.step_anti h l)
  · rw [max_eq_left l, S.step_eq_right (S.pair_step h s)]; exact (S.ge_step h s).mono (S.step_mem h s) l

theorem step_quot_step (s t : ℝ) : S.step (S.step a b s) b t = S.step a b (min s t) := by
  obtain l | l := le_or_gt t s
  · rw [min_eq_right l]; exact S.step_of_between h (S.step_pair h s) (S.le_step h s) le_rfl (S.step_anti h l) (S.step_le h t)
  · rw [min_eq_left l.le]; exact S.step_eq_left (S.step_pair h s) (S.le_quot_step h s) l

theorem exists_subgradient : HasSubgradient (S.h0 a b) fun w => r (S.step a b (-w)) - r a := fun w v => by
  have := S.h0_step h (-w)
  rw [neg_neg] at this; linarith [S.le_h0 h (S.step_mem h (-w)) (S.le_step h _) (S.step_le h _) v]

theorem h0_sub_h0 (v w : ℝ) : S.h0 a b w - S.h0 a b v = ∫ u in v..w, r (S.step a b (-u)) - r a := ((S.exists_subgradient h).integral v w).symm

theorem mul_step_le (t w : ℝ) : (t + w) * (r (S.step a b t) - r a) ≤ S.h0 a b w := by
  have := S.exists_subgradient h (-t) w
  simp only [neg_neg] at this; linarith [S.h0_nonneg h (-t)]

theorem mul_quot_step_le (t w : ℝ) : (-t - w) * (r b - r (S.step a b t)) ≤ S.h1 a b w := by
  linarith [S.le_h1 h (S.step_mem h t) (S.le_step h t) (S.step_le h t) w, S.le_quot_step h t b h.2 (S.step_le h t) le_rfl]

theorem tendsto_step_atTop : Tendsto (fun t => r (S.step a b t)) atTop (𝓝 (r a)) :=
  tendsto_sub_nhds_zero_iff.1 <| squeeze_zero' (.of_forall fun t => S.rank_nonneg (S.pair_step h t))
    ((eventually_gt_atTop 0).mono fun t l => (le_div_iff₀' l).2 (by simpa using S.mul_step_le h t 0)) (tendsto_id.const_div_atTop (S.h0 a b 0))

theorem tendsto_step_atBot : Tendsto (fun t => r (S.step a b t)) atBot (𝓝 (r b)) := by
  simpa using (squeeze_zero' (.of_forall fun t => S.rank_nonneg (S.step_pair h t))
    ((eventually_lt_atBot 0).mono fun t l => (le_div_iff₀' (neg_pos.2 l)).2 (by simpa using S.mul_quot_step_le h t 0))
    (tendsto_neg_atBot_atTop.const_div_atTop (S.h1 a b 0))).const_sub (r b)

theorem tendsto_step (t : ℝ) : Tendsto (fun s => r (S.step a b s)) (𝓝[≤] t) (𝓝 (r (S.step a b t))) := by
  refine tendsto_order.2 ⟨fun ρ l => eventually_nhdsWithin_of_forall fun s hs => ?_, fun ρ l => ?_⟩
  · linarith [S.rank_nonneg (S.pair_steps h hs)]
  obtain ⟨ε, hε, H⟩ := (S.step_spec h t).2 ρ l
  have : Tendsto (fun s => (t - s) * (r b - r a)) (𝓝[≤] t) (𝓝 0) := (Continuous.tendsto' (by fun_prop) t _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [this.eventually_lt_const hε, self_mem_nhdsWithin] with s h1 (h2 : s ≤ t)
  refine H _ (S.step_mem h s) (S.le_step h s) (S.step_le h s) ?_
  nlinarith [S.h0_step h s, S.h0_mono h (neg_le_neg h2), S.rank_nonneg (S.step_pair h s)]

private theorem exists_end {u : ℕ → ℝ} {l : Filter ℝ} {ρ δ : ℝ} (hu : Tendsto u atTop l) (hρ : Tendsto (fun t => r (S.step a b t)) l (𝓝 ρ))
    (hd : ∀ n, δ ≤ d (S.step a b (u n))) : ∃ y, P y ∧ a ≤ y ∧ y ≤ b ∧ r y = ρ ∧ δ ≤ d y := by
  refine IsComplete.out (S := S) h (fun n => ⟨S.step_mem h (u n), S.le_step h _, S.step_le h _⟩) ?_ tendsto_const_nhds hd
  simp only [← (S.step_anti h).map_inf]
  exact hρ.comp (by simpa only [min_def, Function.comp_def] using (hu.comp tfst).if' (hu.comp tsnd))

theorem tendsto_h1 : Tendsto (S.h1 a b) atTop (𝓝 0) := by
  refine tendsto_atTop_isGLB (S.h1_anti h) ⟨forall_mem_range.2 (S.h1_nonneg h), fun e he => ?_⟩
  obtain ⟨y, hy, -, l, ry, dy⟩ := S.exists_end h (u := fun n => -n) (δ := d b + e) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (S.tendsto_step_atBot h) fun n => by
      nlinarith [he ⟨- -n, rfl⟩, S.h1_step h (-n), S.rank_nonneg (S.step_pair h (-n)), n.cast_nonneg (α := ℝ)]
  linarith [S.length_nonneg ⟨hy, h.2, l⟩ ry.ge]

theorem tendsto_h0 (sat : S.Saturated a b) : Tendsto (S.h0 a b) atBot (𝓝 0) := by
  refine tendsto_atBot_isGLB (S.h0_mono h) ⟨forall_mem_range.2 (S.h0_nonneg h), fun e he => ?_⟩
  obtain ⟨y, hy, l, l', ry, dy⟩ := S.exists_end h (δ := d a + e) tendsto_natCast_atTop_atTop (S.tendsto_step_atTop h) fun n => by
    nlinarith [he ⟨-n, rfl⟩, S.h0_step h n, S.rank_nonneg (S.pair_step h n), n.cast_nonneg (α := ℝ)]
  rw [sat y hy l l' ry] at dy; linarith

theorem law_Ici (t : ℝ) : (S.law a b).real (Ici t) = r (S.step a b t) - r a := by
  suffices E : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, μ.real (Ici t) = r (S.step a b t) - r a by
    rw [law, dite_eq_left E]; exact E.choose_spec.2 t
  let F : StieltjesFunction ℝ := ⟨fun w => r (S.step a b (-w)), fun _ _ l => sub_nonneg.1 (S.rank_nonneg (S.pair_steps h (neg_le_neg l))),
    fun w => (S.tendsto_step h (-w)).comp tendsto_neg_nhdsGE⟩
  have t : Tendsto F atBot _ := (S.tendsto_step_atTop h).comp tendsto_neg_atBot_atTop
  have := F.isFiniteMeasure t ((S.tendsto_step_atBot h).comp tendsto_neg_atTop_atBot)
  refine ⟨F.measure.map (-·), inferInstance, fun s => ?_⟩
  rw [map_measureReal_apply measurable_neg measurableSet_Ici, show Neg.neg ⁻¹' Ici s = Iic (-s) by simp, measureReal_def, F.measure_Iic t]
  simpa [F] using S.rank_nonneg (S.pair_step h s)

theorem law_univ : (S.law a b).real univ = r b - r a := by
  refine tendsto_nhds_unique ?_ ((S.tendsto_step_atBot h).sub_const _)
  simp only [← S.law_Ici h]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Ici_atBot _)

theorem law_Iio (t : ℝ) : (S.law a b).real (Iio t) = r b - r (S.step a b t) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, S.law_univ h, S.law_Ici h]; ring

theorem law_Ico (l : t ≤ s) : (S.law a b).real (Ico t s) = r (S.step a b t) - r (S.step a b s) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 l) measurableSet_Ici, S.law_Ici h, S.law_Ici h]; ring

theorem law_step (s : ℝ) : S.law a (S.step a b s) = (S.law a b).restrict (Ici s) :=
  Measure.ext_of_Ici _ _ fun t => (measureReal_eq_measureReal_iff).1 <| by
    rw [S.law_Ici (S.pair_step h s), S.step_sub_step h, measureReal_restrict_apply measurableSet_Ici, Ici_inter_Ici, S.law_Ici h, max_comm]

theorem law_quot_step (s : ℝ) : S.law (S.step a b s) b = (S.law a b).restrict (Iio s) :=
  Measure.ext_of_Ici _ _ fun t => (measureReal_eq_measureReal_iff).1 <| by
    rw [S.law_Ici (S.step_pair h s), S.step_quot_step h, measureReal_restrict_apply measurableSet_Ici, ← S.law_Ico h (min_le_left ..)]
    congr 1; grind

variable (sat : S.Saturated a b)
include sat

private theorem law_spec : Integrable (fun x => x) (S.law a b) ∧ ∀ w, S.h0 a b w = ∫ x, max (x + w) 0 ∂S.law a b :=
  HasSubgradient.integrable_and_eq_integral_posPart_add (c := d b - d a) (by simpa only [S.law_Ici h] using S.exists_subgradient h) (S.tendsto_h0 h sat) (S.h0_nonneg h)
    (S.law_univ h ▸ S.le_h0 h h.2 h.3 le_rfl)

theorem integrable_law : Integrable (fun x => x) (S.law a b) := (S.law_spec h sat).1

theorem h0_eq_integral (w : ℝ) : S.h0 a b w = ∫ x, max (x + w) 0 ∂S.law a b := (S.law_spec h sat).2 w

private theorem h1_aux (w : ℝ) : ∫ x, max (-x - w) 0 ∂S.law a b = S.h1 a b w + (d b - d a - ∫ x, x ∂S.law a b) := by
  have i := S.integrable_law h sat
  simp only [show ∀ x, max (-x - w) 0 = max (x + w) 0 - (x + w) by grind]
  rw [integral_sub (integrable_posPart_add i w) (by exact i.add (integrable_const w)), integral_add i (integrable_const w), integral_const,
    S.law_univ h, ← S.h0_eq_integral h sat, h1, smul_eq_mul]; ring

theorem integral_law : ∫ x, x ∂S.law a b = d b - d a := by
  have e := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have := (tendsto_integral_posPart_add (e.integrable_map_iff.2 (S.integrable_law h sat).neg)).comp tendsto_neg_atTop_atBot
  simp only [Function.comp_def, e.integral_map] at this
  simp only [MeasurableEquiv.neg_apply, ← sub_eq_add_neg, S.h1_aux h sat] at this
  linarith [tendsto_nhds_unique this ((S.tendsto_h1 h).add_const _)]

theorem h1_eq_integral (w : ℝ) : S.h1 a b w = ∫ x, max (-x - w) 0 ∂S.law a b := by simp [S.h1_aux h sat, S.integral_law h sat]

theorem law_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (i : Integrable (fun x => x) μ) (H : ∀ w, S.h0 a b w = ∫ x, max (x + w) 0 ∂μ) :
    S.law a b = μ := measure_ext_of_integral_posPart_add (S.integrable_law h sat) i fun w => by rw [← H, S.h0_eq_integral h sat]

theorem le_iff_ae : S.Le a b t ↔ ∀ᵐ x ∂S.law a b, x ≤ t := by
  rw [S.le_iff h, (S.h0_nonneg h _).ge_iff_eq', S.h0_eq_integral h sat,
    integral_eq_zero_iff_of_nonneg (fun _ => by simp) (integrable_posPart_add (S.integrable_law h sat) _)]
  simp [EventuallyEq]

omit sat in
theorem ge_iff_ae (sat : S.Saturated a b) : S.QuotientSlopesGe a b t ↔ ∀ᵐ x ∂S.law a b, t ≤ x := by
  rw [S.ge_iff h, (S.h1_nonneg h _).ge_iff_eq', S.h1_eq_integral h sat,
    integral_eq_zero_iff_of_nonneg (fun _ => by simp) (by exact ((S.integrable_law h sat).neg.sub (integrable_const _)).pos_part)]
  simp [EventuallyEq]

end GaussianFoundations.HarderNarasimhanLattice
