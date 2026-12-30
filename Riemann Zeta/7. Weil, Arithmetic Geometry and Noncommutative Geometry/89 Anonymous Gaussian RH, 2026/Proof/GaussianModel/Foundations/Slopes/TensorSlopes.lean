-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.StepsUnderIsomorphisms

noncomputable section
namespace GaussianFoundations.HarderNarasimhanLattice
open Filter Topology MeasureTheory Set
variable {α β γ : Type*} [Lattice α] [OrderBot α] [RankLattice α] [Lattice β] [OrderBot β] [RankLattice β] [Lattice γ] [OrderBot γ] [RankLattice γ]
  {P A : α → Prop} {P' B : β → Prop} {P'' : γ → Prop} {d : α → ℝ} {d' : β → ℝ} {d'' : γ → ℝ}
  {S : HarderNarasimhanLattice P rk d} {T : HarderNarasimhanLattice P' rk d'} {U : HarderNarasimhanLattice P'' rk d''} {m : α → β → γ} {a b c : α} {a' b' : β} {a'' b'' : γ} {s t : ℝ}

/-- Conditions for tensor slopes with fields including `left`, `right`, `pair`, `rk_eq`. See `HarderNarasimhanLattice.Adds.ae`. -/
structure Adds (S : HarderNarasimhanLattice P rk d) (T : HarderNarasimhanLattice P' rk d') (U : HarderNarasimhanLattice P'' rk d'') (a b : α) (a' b' : β) (a'' b'' : γ) : Prop where
  left : Pair P a b
  right : Pair P' a' b'
  pair : Pair P'' a'' b''
  rk_eq : rk b'' - rk a'' = (rk b - rk a) * (rk b' - rk a')
  degree_eq : d'' b'' - d'' a'' = (rk b' - rk a') * (d b - d a) + (rk b - rk a) * (d' b' - d' a')
  law_eq : U.law a'' b'' = S.law a b ∗ T.law a' b'

/-- Conditions for tensor slopes with fields including `left`, `right`, `inf`, `apply`. See `HarderNarasimhanLattice.Product.flip`. -/
structure Product (S : HarderNarasimhanLattice P rk d) (T : HarderNarasimhanLattice P' rk d') (U : HarderNarasimhanLattice P'' rk d'') (A : α → Prop) (B : β → Prop) (m : α → β → γ) : Prop where
  left {a b : α} : Pair A a b → Pair P a b ∧ ∀ t, A (S.step a b t)
  right {a b : β} : Pair B a b → Pair P' a b ∧ ∀ t, B (T.step a b t)
  inf (a b : α) (a' b' : β) : m a a' ⊓ m b b' = m (a ⊓ b) (a' ⊓ b')
  apply {a : α} {b : β} : A a → B b → P'' (m a b) ∧ rk (m a b) = rk a * rk b ∧ d'' (m a b) = rk b * d a + rk a * d' b
  degree {a b : α} {a' b' : β} : Pair A a b → Pair B a' b' → d'' (m a b' ⊔ m b a') = d'' (m a b') + d'' (m b a') - d'' (m a a')
  le {a b : α} {a' b' : β} (s t : ℝ) : Pair A a b → Pair B a' b' → S.Le a b s → T.Le a' b' t → U.Le (m a b' ⊔ m b a') (m b b') (s + t)

theorem integrable_conv {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Integrable (fun x => x) μ) (h' : Integrable (fun x => x) ν) :
    Integrable (fun x => x) (μ ∗ ν) := (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((h.comp_fst ν).add (h'.comp_snd μ))

variable [S.IsComplete] [T.IsComplete] [U.IsComplete]

omit [T.IsComplete] in
theorem integrable_h0 (h : Pair P a b) (h' : Pair P' a' b') (w : ℝ) : Integrable (fun x => T.h0 a' b' (x + w)) (S.law a b) := by
  refine ((integrable_const (T.h0 a' b' w)).add ((S.integrable_law h (S.saturated a b)).abs.const_mul (rk b' - rk a'))).mono'
    ((T.continuous_h0 h').comp (continuous_add_const w)).aestronglyMeasurable (.of_forall fun x => ?_)
  simpa [abs_of_nonneg (T.h0_nonneg h' _), add_comm] using le_of_abs_le (T.abs_h0_sub_le h' (x + w) w)

theorem integral_h0 (h : Pair P a b) (h' : Pair P' a' b') (w : ℝ) :
    ∫ x, T.h0 a' b' (x + w) ∂S.law a b = ∫ x, max (x + w) 0 ∂(S.law a b ∗ T.law a' b') := by
  rw [integral_conv (integrable_posPart_add (integrable_conv (S.integrable_law h (S.saturated _ _)) (T.integrable_law h' (T.saturated _ _))) w)]
  simp only [T.h0_eq_integral h' (T.saturated _ _)]; congr! 5; ring

namespace Product
variable (p : Product S T U A B m)
include p

omit [S.IsComplete] [T.IsComplete] [U.IsComplete] in
theorem flip : Product T S U B A fun b a => m a b :=
  ⟨p.right, p.left, fun _ _ _ _ => p.inf .., fun h h' => by simp [p.apply h' h, mul_comm, add_comm],
    fun h h' => by rw [sup_comm, p.degree h' h, add_comm], fun s t h h' k k' => by rw [sup_comm, add_comm]; exact p.le t s h' h k' k⟩

omit [S.IsComplete] [T.IsComplete] [U.IsComplete] in
theorem mono (l : a ≤ b) (l' : a' ≤ b') : m a a' ≤ m b b' := inf_eq_left.1 (by simp [p.inf, l, l'])

omit [S.IsComplete] [T.IsComplete] [U.IsComplete] in
theorem pair (h : Pair A a b) (h' : Pair B a' b') : Pair P'' (m a b' ⊔ m b a') (m b b') :=
  ⟨U.sup (p.apply h.1 h'.2).1 (p.apply h.2 h'.1).1, (p.apply h.2 h'.2).1, sup_le (p.mono h.3 le_rfl) (p.mono le_rfl h'.3)⟩

omit [S.IsComplete] [T.IsComplete] [U.IsComplete] in
theorem numbers (h : Pair A a b) (h' : Pair B a' b') : rk (m b b') - rk (m a b' ⊔ m b a') = (rk b - rk a) * (rk b' - rk a') ∧
    d'' (m b b') - d'' (m a b' ⊔ m b a') = (rk b' - rk a') * (d b - d a) + (rk b - rk a) * (d' b' - d' a') := by
  rw [eq_sub_of_add_eq (rk_sup_add_inf ..), p.degree h h', p.inf, inf_eq_left.2 h.3, inf_eq_right.2 h'.3]
  simp only [p.apply h.1 h'.1, p.apply h.1 h'.2, p.apply h.2 h'.1, p.apply h.2 h'.2]; constructor <;> ring

omit [S.IsComplete] [T.IsComplete] [U.IsComplete] in
theorem alike (h : Pair A a b) (k : Pair A b c) (h' : Pair B a' b') :
    Alike U U (m a b' ⊔ m b a') (m b b') (m a b' ⊔ m c a') (m b b' ⊔ m c a') 1 := by
  have l := p.mono h.3 (le_refl b')
  have e : m b b' ⊔ (m a b' ⊔ m c a') = m b b' ⊔ m c a' := by order
  obtain ⟨r1, d1⟩ := p.numbers h h'
  obtain ⟨r2, d2⟩ := p.numbers k h'
  obtain ⟨r3, d3⟩ := p.numbers (h.trans k) h'
  refine U.mor_id.alike (p.pair h h') ⟨(p.pair (h.trans k) h').1, (p.pair k h').1, sup_le_sup_right l _⟩ e ?_ (by linarith)
  refine (eq_of_le_of_rk_le (le_inf (p.pair h h').3 (sup_le_sup_left (p.mono k.3 le_rfl) _)) ?_).symm
  have := rk_sup_add_inf (m b b') (m a b' ⊔ m c a')
  rw [e] at this; linarith

omit [S.IsComplete] [T.IsComplete] [U.IsComplete] in
theorem bounds (h : Pair A a b) (k : Pair A b c) (h' : Pair B a' b') (w : ℝ) :
    U.h0 (m a b' ⊔ m b a') (m b b') w ≤ U.h0 (m a b' ⊔ m c a') (m c b') w ∧
    U.h0 (m a b' ⊔ m c a') (m c b') w ≤ U.h0 (m a b' ⊔ m b a') (m b b') w + U.h0 (m b b' ⊔ m c a') (m c b') w ∧
    (rk b' - rk a') * (d b - d a) + (rk b - rk a) * (d' b' - d' a' + w * (rk b' - rk a')) + U.h0 (m b b' ⊔ m c a') (m c b') w ≤
      U.h0 (m a b' ⊔ m c a') (m c b') w := by
  have e := p.alike h k h'
  rw [← one_mul (U.h0 _ (m b b') w), ← e.h0_eq]
  refine ⟨U.h0_sub_le e.target (p.pair k h') w, U.h0_subadd e.target (p.pair k h') w, ?_⟩
  have := U.h1_quot_le e.target (p.pair k h') w
  simp only [h1, p.numbers k h', p.numbers (h.trans k) h'] at this; linarith

omit [T.IsComplete] in
theorem le_integral (h : Pair A a b) (h' : Pair B a' b') {g : ℝ → ℝ} {w K : ℝ} (i : Integrable g (S.law a b)) (hK : 0 ≤ K)
    (lip : ∀ s t, |g s - g t| ≤ K * |s - t|) (H : ∀ x y s, Pair A x y → S.Le x y s → U.h0 (m x b' ⊔ m y a') (m y b') w ≤ g s * (rk y - rk x)) :
    U.h0 (m a b' ⊔ m b a') (m b b') w ≤ ∫ x, g x ∂S.law a b := by
  obtain ⟨q, hA⟩ := p.left h
  have lo t : Pair A a (S.step a b t) := ⟨h.1, hA t, S.le_step q t⟩
  have hi t : Pair A (S.step a b t) b := ⟨hA t, h.2, S.step_le q t⟩
  have e t := p.alike (lo t) (hi t) h'
  have t1 := U.tendsto_h0_sub (p.pair h h') (U.saturated _ _) (l := atTop) (fun t => (e t).target) (fun t => (p.pair (hi t) h').3)
    (by simpa [(e _).rank_eq, p.numbers (lo _) h'] using ((S.tendsto_step_atTop q).sub_const (rk a)).mul_const (rk b' - rk a')) w
  have t2 := (((S.tendsto_step_atBot q).comp tendsto_neg_atTop_atBot).const_sub (rk b)).const_mul (g 0)
  have t3 := (t1.add t2).add (tendsto_integral_Ico i)
  simp only [(e _).h0_eq, sub_self, mul_zero, zero_add, Function.comp_def] at t3
  refine ge_of_tendsto t3 ((eventually_ge_atTop 0).mono fun n hn => ?_)
  have := sub_le_setIntegral (φ := fun t => U.h0 (m (S.step a b t) b' ⊔ m b a') (m b b') w) i hK lip (fun t s l => ⟨s, ⟨l, le_rfl⟩, by
    have k : Pair A (S.step a b s) (S.step a b t) := ⟨hA s, hA t, S.step_anti q l⟩
    rw [S.law_Ico q l]; linarith [(p.bounds k (hi t) h' w).2.1, H _ _ s k ((S.le_quot_step q s).sub (hi t).3)]⟩) (neg_le_self hn)
  linarith [(p.bounds (lo n) (hi n) h' w).2.1, H _ _ 0 (hi (-n)) ((S.le_quot_step q _).mono (S.step_mem q _) (by linarith))]

omit [T.IsComplete] in
theorem h0_le (h : Pair A a b) (h' : Pair B a' b') (H : T.Le a' b' t) (w : ℝ) :
    U.h0 (m a b' ⊔ m b a') (m b b') w ≤ S.h0 a b (t + w) * (rk b' - rk a') := by
  have q := (p.left h).1
  have n := sub_nonneg.2 (rk_mono h'.3)
  rw [S.h0_eq_integral q (S.saturated _ _), ← integral_mul_const]
  refine p.le_integral h h' ((integrable_posPart_add (S.integrable_law q (S.saturated _ _)) _).mul_const _) n (fun u v => ?_) fun x y s k l => ?_
  · rw [← sub_mul, abs_mul, abs_of_nonneg n, mul_comm]; exact mul_le_mul_of_nonneg_left (by grind) n
  · refine ((p.le s t k h' l H).h0_le (p.pair k h') w).trans_eq ?_
    rw [(p.numbers k h').1, add_assoc]; ring

theorem h0_eq (h : Pair A a b) (h' : Pair B a' b') (w : ℝ) : U.h0 (m a b' ⊔ m b a') (m b b') w = ∫ x, T.h0 a' b' (x + w) ∂S.law a b := by
  obtain ⟨q, hA⟩ := p.left h
  obtain ⟨q', hB⟩ := p.right h'
  have i := integrable_h0 (S := S) (T := T) q q' w
  have lip s t : |T.h0 a' b' (s + w) - T.h0 a' b' (t + w)| ≤ (rk b' - rk a') * |s - t| := by simpa using T.abs_h0_sub_le q' (s + w) (t + w)
  refine (p.le_integral h h' i (T.rank_nonneg q') lip fun x y s k l => sup_comm (m x b') _ ▸ p.flip.h0_le h' k l w).antisymm ?_
  have lo t : Pair A a (S.step a b t) := ⟨h.1, hA t, S.le_step q t⟩
  let X := S.step a b
  let Y t := T.step a' b' (-(t + w))
  have hi t : Pair B (Y t) b' := ⟨hB _, h'.2, T.step_le q' _⟩
  let V t := U.h0 (m a b' ⊔ m (X t) (Y t)) (m (X t) b') w + (rk (Y t) - rk a') * S.h0 a b (-t) + (rk (X t) - rk a) * T.h0 a' b' (t + w)
  have eX t : S.h0 a b (-t) = d (X t) - d a - t * (rk (X t) - rk a) := S.h0_step q t
  have eY t : T.h0 a' b' (t + w) = d' (Y t) - d' a' - -(t + w) * (rk (Y t) - rk a') := by rw [← T.h0_step q', neg_neg]
  have sup {x y} (k : Pair A a x) {t} (l : Pair B y (Y t)) := (p.flip.bounds l (hi t) k w).2.2
  simp only [sup_comm _ (m a b')] at sup
  refine le_of_tendsto (tendsto_integral_Ico i) ((eventually_ge_atTop 0).mono fun n hn => ?_)
  have h1 := sub_le_setIntegral (φ := V) (g := fun x => -T.h0 a' b' (x + w)) i.neg (T.rank_nonneg q')
    (fun s t => by rw [neg_sub_neg, abs_sub_comm]; exact lip s t) (fun t s l => ⟨t, ⟨le_rfl, l⟩, by
      have h1 := (p.bounds (b := X s) (c := X t) (lo s) ⟨hA s, hA t, S.step_anti q l⟩ (hi t) w).1
      have h2 := sup (x := X s) (lo s) (y := Y t) (t := s) ⟨hB _, hB _, T.step_anti q' (by linarith)⟩
      have h3 : t * (rk (X t) - rk (X s)) ≤ d (X t) - d (X s) := S.ge_step q t _ (S.step_mem q s) (lo s).3 (S.step_anti q l)
      have h4 : 0 ≤ rk (Y t) - rk a' := T.rank_nonneg (T.pair_step q' _)
      rw [show _ = rk (X t) - rk (X s) from S.law_Ico q l]; simp only [V, eX, eY]
      linarith [mul_le_mul_of_nonneg_left h3 h4]⟩) (neg_le_self hn)
  have h2 : 0 ≤ V n := add_nonneg (add_nonneg (U.h0_nonneg (p.pair (lo n) (hi n)) w) (mul_nonneg (T.rank_nonneg (T.pair_step q' _)) (S.h0_nonneg q _)))
    (mul_nonneg (S.rank_nonneg (S.pair_step q n)) (T.h0_nonneg q' _))
  have h3 : V (-n) ≤ U.h0 (m a b' ⊔ m b a') (m b b') w := by
    simp only [V, eX, eY]
    linarith [sup (x := X (-n)) (lo _) (t := -n) ⟨h'.1, hB _, T.le_step q' _⟩, (p.bounds (b := X (-n)) (lo _) ⟨hA _, h.2, S.step_le q _⟩ h' w).1]
  rw [integral_neg] at h1; linarith

theorem adds (h : Pair A a b) (h' : Pair B a' b') : Adds S T U a b a' b' (m a b' ⊔ m b a') (m b b') :=
  have q := (p.left h).1
  have q' := (p.right h').1
  ⟨q, q', p.pair h h', (p.numbers h h').1, (p.numbers h h').2, U.law_eq (p.pair h h') (U.saturated _ _)
    (integrable_conv (S.integrable_law q (S.saturated _ _)) (T.integrable_law q' (T.saturated _ _))) fun w => by rw [p.h0_eq h h', integral_h0 q q']⟩

end Product

namespace Adds
variable (p : Adds S T U a b a' b' a'' b'')
include p

omit [S.IsComplete] [T.IsComplete] [U.IsComplete] in
theorem symm : Adds T S U a' b' a b a'' b'' :=
  ⟨p.right, p.left, p.pair, p.rk_eq.trans (mul_comm ..), p.degree_eq.trans (add_comm ..), p.law_eq.trans (Measure.conv_comm ..)⟩

omit [S.IsComplete] [T.IsComplete] in
theorem alike {δ : Type*} [Lattice δ] [OrderBot δ] [RankLattice δ] {Q : δ → Prop} {e : δ → ℝ} {V : HarderNarasimhanLattice Q rk e} [V.IsComplete] {x y}
    (k : Alike U V a'' b'' x y 1) : Adds S T V a b a' b' x y :=
  ⟨p.left, p.right, k.target, by simp [k.rank_eq, p.rk_eq], by simp [k.degree_eq, p.degree_eq], by simp [k.law_eq, p.law_eq]⟩

theorem h0_eq (w : ℝ) : U.h0 a'' b'' w = ∫ x, T.h0 a' b' (x + w) ∂S.law a b := by
  rw [U.h0_eq_integral p.pair (U.saturated _ _), p.law_eq, integral_h0 p.left p.right]

omit [S.IsComplete] [T.IsComplete] [U.IsComplete] in
theorem ae {F G H : ℝ → Prop} (c : IsClosed {x | H x}) (hF : ∀ᵐ x ∂S.law a b, F x) (hG : ∀ᵐ x ∂T.law a' b', G x)
    (e : ∀ x y, F x → G y → H (x + y)) : ∀ᵐ x ∂U.law a'' b'', H x := by
  rw [p.law_eq, Measure.conv, ae_map_iff (by fun_prop) c.measurableSet]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hF, Measure.quasiMeasurePreserving_snd.ae hG] with x using e _ _

theorem le (H : S.Le a b s) (H' : T.Le a' b' t) : U.Le a'' b'' (s + t) :=
  (U.le_iff_ae p.pair (U.saturated _ _)).2 <| p.ae isClosed_Iic ((S.le_iff_ae p.left (S.saturated _ _)).1 H)
    ((T.le_iff_ae p.right (T.saturated _ _)).1 H') fun _ _ => add_le_add

theorem ge (H : S.QuotientSlopesGe a b s) (H' : T.QuotientSlopesGe a' b' t) : U.QuotientSlopesGe a'' b'' (s + t) :=
  (U.ge_iff_ae p.pair (U.saturated _ _)).2 <| p.ae isClosed_Ici ((S.ge_iff_ae p.left (S.saturated _ _)).1 H)
    ((T.ge_iff_ae p.right (T.saturated _ _)).1 H') fun _ _ => add_le_add

theorem h0_le_split (H : S.Le a b t) (s w : ℝ) :
    U.h0 a'' b'' w ≤ (rk b - rk a) * T.h0 a' b' (s + w) + (S.law a b).real (Ioi s) * T.h0 a' b' (t + w) := by
  have i := (integrable_const (μ := S.law a b) (T.h0 a' b' (t + w))).indicator (measurableSet_Ioi (a := s))
  rw [p.h0_eq, ← S.law_univ p.left, ← smul_eq_mul, ← smul_eq_mul, ← integral_const, ← integral_indicator_const _ measurableSet_Ioi,
    ← integral_add (integrable_const _) i]
  refine integral_mono_ae (integrable_h0 p.left p.right w) ((integrable_const _).add i) ?_
  filter_upwards [(S.le_iff_ae p.left (S.saturated _ _)).1 H] with x l
  simp only [indicator_apply, mem_Ioi]; split
  · exact le_add_of_nonneg_of_le (T.h0_nonneg p.right _) (T.h0_mono p.right (by linarith))
  · rw [add_zero]; exact T.h0_mono p.right (by linarith)

theorem h0_le_add (s w : ℝ) : U.h0 a'' b'' w ≤ (rk b - rk a) * T.h0 a' b' (s + w) + S.h0 a b (-s) * (rk b' - rk a') := by
  have i := (integrable_posPart_add (S.integrable_law p.left (S.saturated _ _)) (-s)).mul_const (rk b' - rk a')
  rw [p.h0_eq, ← S.law_univ p.left, ← smul_eq_mul, ← integral_const, S.h0_eq_integral p.left (S.saturated _ _), ← integral_mul_const,
    ← integral_add (integrable_const _) i]
  refine integral_mono (integrable_h0 p.left p.right w) ((integrable_const _).add i) fun x => ?_
  linarith [T.h0_mono p.right (show x + w ≤ s + w + max (x + -s) 0 by grind), T.h0_le_add p.right (show s + w ≤ s + w + max (x + -s) 0 by simp)]

theorem h0_le (H : S.Le a b s) (w : ℝ) : U.h0 a'' b'' w ≤ (rk b - rk a) * T.h0 a' b' (s + w) := by
  simpa [H.h0_eq p.left (add_neg_cancel s).le] using p.h0_le_add s w

theorem alike_of_constant (H : S.Le a b 0) (H' : S.QuotientSlopesGe a b 0) : Alike T U a' b' a'' b'' (rk b - rk a) := by
  refine ⟨p.right, p.pair, S.rank_nonneg p.left, p.rk_eq, ?_, fun w => ?_⟩
  · rw [p.degree_eq, show d b - d a = 0 by linarith [H b p.left.2 p.left.3 le_rfl, H' a p.left.1 le_rfl p.left.3]]; ring
  rw [p.h0_eq, ← S.law_univ p.left, ← smul_eq_mul, ← integral_const]; apply integral_congr_ae
  filter_upwards [(S.le_iff_ae p.left (S.saturated _ _)).1 H, (S.ge_iff_ae p.left (S.saturated _ _)).1 H'] with x l l'
  simp [l.antisymm l']

end Adds
end GaussianFoundations.HarderNarasimhanLattice
