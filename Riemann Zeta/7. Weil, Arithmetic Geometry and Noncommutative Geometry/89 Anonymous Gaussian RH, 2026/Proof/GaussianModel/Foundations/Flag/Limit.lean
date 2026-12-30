-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.Steps
import GaussianModel.Foundations.Flag.Subquotient

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable {ι : Type*} {l : Filter ι}

/-- `(Ici s ×ˢ Ici t).indicator 1`, as used in `Flag.exists_steps`. -/
def quadrant (s t : ℝ) : ℝ × ℝ → ℝ := (Ici s ×ˢ Ici t).indicator 1

theorem exists_steps {D : Set ℝ} (d : Dense D) {f : ℝ × ℝ → ℝ} (c : Continuous f) {K} (k : IsCompact K) {ε : ℝ} (pos : 0 < ε) :
    ∃ g ∈ Submodule.span ℝ (image2 quadrant D D), ∀ p, |f p - g p| ≤ ε + Kᶜ.indicator (|f ·|) p := by
  set V := Submodule.span ℝ (image2 quadrant D D)
  have q {s t} (a : s ∈ D) (b : t ∈ D) : quadrant s t ∈ V := Submodule.subset_span ⟨s, a, t, b, rfl⟩
  have mul {f g} (a : f ∈ V) (b : g ∈ V) : f * g ∈ V := by
    refine (show V * V ≤ V from ?_) (Submodule.mul_mem_mul a b)
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨s, a, t, b, rfl⟩, _, ⟨s', a', t', b', rfl⟩, rfl⟩
    simpa only [quadrant, ← inter_indicator_one, prod_inter_prod, Ici_inter_Ici, SetLike.mem_coe] using q (max_rec' (· ∈ D) a a') (max_rec' (· ∈ D) b b')
  suffices ∃ e ∈ V, ∃ g ∈ V, ∀ p, e p = 1 ∧ |f p - g p| ≤ ε ∨ e p = 0 ∧ g p = 0 ∧ p ∉ K by
    obtain ⟨e, -, g, m, h⟩ := this
    exact ⟨g, m, fun p => (h p).elim (fun h => le_add_of_le_of_nonneg h.2 (indicator_nonneg (by simp) _)) fun h => by simp [h, pos.le]⟩
  refine k.induction_on (p := fun K => ∃ e ∈ V, ∃ g ∈ V, ∀ p, e p = 1 ∧ |f p - g p| ≤ ε ∨ e p = 0 ∧ g p = 0 ∧ p ∉ K)
    ⟨0, V.zero_mem, 0, V.zero_mem, by simp⟩ (fun A B l ⟨e, a, g, b, h⟩ => ⟨e, a, g, b, fun p => (h p).imp_right fun h => ⟨h.1, h.2.1, mt (l ·) h.2.2⟩⟩)
    (fun A B ⟨e, a, g, b, h⟩ ⟨e', a', g', b', h'⟩ => ?_) fun x _ => ?_
  · refine ⟨e + e' - e * e', sub_mem (add_mem a a') (mul a a'), g + g' - e * g', sub_mem (add_mem b b') (mul a b'), fun p => ?_⟩
    obtain h | h := h p <;> obtain h' | h' := h' p <;> simp [h, h']
  obtain ⟨δ, p, h⟩ := Metric.continuous_iff.1 c x ε pos
  obtain ⟨s, hs, s1, s2⟩ := d.exists_between (sub_lt_self x.1 p); obtain ⟨s', hs', s3, s4⟩ := d.exists_between (lt_add_of_pos_right x.1 p)
  obtain ⟨t, ht, t1, t2⟩ := d.exists_between (sub_lt_self x.2 p); obtain ⟨t', ht', t3, t4⟩ := d.exists_between (lt_add_of_pos_right x.2 p)
  have m : (Ico s s' ×ˢ Ico t t').indicator 1 ∈ V := by
    convert sub_mem (add_mem (q hs ht) (q hs' ht')) (add_mem (q hs' ht) (q hs ht')) using 1
    have := s2.trans s3; have := t2.trans t3
    ext p; simp only [quadrant, Pi.add_apply, Pi.sub_apply, indicator_apply, mem_prod, mem_Ico, mem_Ici, Pi.one_apply]; clear q mul h; grind (splits := 20)
  refine ⟨Ico s s' ×ˢ Ico t t', nhdsWithin_le_nhds (prod_mem_nhds (Ico_mem_nhds s2 s3) (Ico_mem_nhds t2 t3)), _, m, _, V.smul_mem (f x) m, fun p => ?_⟩
  by_cases i : p ∈ Ico s s' ×ˢ Ico t t'
  · refine .inl ⟨indicator_of_mem i _, ?_⟩
    have := h p (by obtain ⟨⟨_, _⟩, _, _⟩ := i; simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]; and_intros <;> linarith)
    simpa [indicator_of_mem i, Real.dist_eq] using this.le
  · exact .inr ⟨indicator_of_notMem i _, by simp [indicator_of_notMem i], i⟩

theorem tendsto_integral_plane {μ : ι → Measure (ℝ × ℝ)} {ν : Measure (ℝ × ℝ)} [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν] {D : Set ℝ}
    (d : Dense D) (u : Tendsto (fun i => (μ i).real univ) l (𝓝 (ν.real univ)))
    (h : ∀ s ∈ D, ∀ t ∈ D, Tendsto (fun i => (μ i).real (Ici s ×ˢ Ici t)) l (𝓝 (ν.real (Ici s ×ˢ Ici t))))
    {f : ℝ × ℝ → ℝ} (c : Continuous f) (iμ : ∀ i, Integrable f (μ i)) (iν : Integrable f ν)
    (tight : ∀ ε > 0, ∃ K, IsCompact K ∧ ∫ p in Kᶜ, |f p| ∂ν ≤ ε ∧ ∀ᶠ i in l, ∫ p in Kᶜ, |f p| ∂μ i ≤ ε) :
    Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂ν)) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (2 * ν.real univ + 4)
  obtain ⟨K, k, tν, tμ⟩ := tight δ p
  obtain ⟨g, m, e⟩ := exists_steps d c k p
  have G : (∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ], Integrable g μ) ∧ Tendsto (fun i => ∫ p, g p ∂μ i) l (𝓝 (∫ p, g p ∂ν)) := by
    clear e; induction m using Submodule.span_induction with
    | mem g m =>
      obtain ⟨s, a, t, b, rfl⟩ := m
      have m : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
      exact ⟨fun _ _ => (integrable_const 1).indicator m, by simpa only [quadrant, integral_indicator_one m] using h s a t b⟩
    | zero => simp [tendsto_const_nhds]
    | add f g _ _ a b => exact ⟨fun μ _ => (a.1 μ).add (b.1 μ), by simpa only [integral_add' (a.1 (μ _)) (b.1 _), integral_add' (a.1 ν) (b.1 ν)] using a.2.add b.2⟩
    | smul c f _ a => exact ⟨fun μ _ => (a.1 μ).smul c, by simpa [integral_const_mul] using a.2.const_mul c⟩
  have near (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (i : Integrable f μ) : |∫ p, f p ∂μ - ∫ p, g p ∂μ| ≤ μ.real univ * δ + ∫ p in Kᶜ, |f p| ∂μ := by
    have j := i.abs.indicator k.measurableSet.compl
    rw [← integral_sub i (G.1 μ), ← integral_indicator k.measurableSet.compl, ← smul_eq_mul, ← integral_const, ← integral_add (integrable_const _) j]
    exact norm_integral_le_of_norm_le (f := fun p => f p - g p) ((integrable_const _).add j) (.of_forall e)
  filter_upwards [tμ, Metric.tendsto_nhds.1 G.2 δ p, u.eventually_le_const (lt_add_one _)] with i a b c
  have n := near ν iν; have n' := near _ (iμ i)
  rw [abs_le] at n n'; rw [Real.dist_eq, abs_lt] at b ⊢; constructor <;> nlinarith

/-- `∫ x, max (x ^ 2 - R) 0 ∂y.law`, as used in `Flag.tendsto_sqTail`, `Flag.antitone_sqTail`. -/
def sqTail (y : Flag α) (R : ℝ) : ℝ := ∫ x, max (x ^ 2 - R) 0 ∂y.law

section
variable (y z : Flag α) (R : ℝ) {f : ℝ × ℝ → ℝ} {C : ℝ}

theorem integrable_sqTail : Integrable (fun x => max (x ^ 2 - R) 0) y.law := (y.integrable_sq.sub (integrable_const R)).pos_part
theorem antitone_sqTail : Antitone y.sqTail := fun _ _ l => integral_mono (y.integrable_sqTail _) (y.integrable_sqTail _) fun _ => by dsimp only; gcongr

theorem tendsto_sqTail : Tendsto y.sqTail atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := y.law)]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ => by fun_prop) ((eventually_ge_atTop 0).mono fun R l => ?_)
    y.integrable_sq (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_ge_atTop (x ^ 2)).mono (by simp)))
  exact .of_forall fun x => by simp [abs_of_nonneg, l, sq_nonneg]

theorem norm_sq_le_sqTail : ‖y‖ ^ 2 ≤ y.sqTail R + rk (⊤ : α) * R := by
  simpa [integral_sub y.integrable_sq, norm_sq, sqTail] using
    integral_mono (y.integrable_sq.sub (integrable_const R)) (y.integrable_sqTail R) fun _ => le_max_left ..

theorem integral_le_sqTail (pos : ∀ p, 0 ≤ f p) (h : ∀ p, f p ≤ C * (max (p.1 ^ 2 - R) 0 + max (p.2 ^ 2 - R) 0)) :
    ∫ p, f p ∂joint y z ≤ C * (y.sqTail R + z.sqTail R) := by
  have a := ((memLp_fst y z).integrable_sq.sub' (integrable_const R)).pos_part
  have b := ((memLp_snd y z).integrable_sq.sub' (integrable_const R)).pos_part
  rw [sqTail, sqTail, ← integral_fst y z _, ← integral_snd y z _, ← integral_add a b, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall pos) ((a.add b).const_mul C) (.of_forall h)

theorem integrable_joint (c : Continuous f) (h : ∀ p, |f p| ≤ C * (p.1 ^ 2 + p.2 ^ 2 + 1)) : Integrable f (joint y z) :=
  ((((memLp_fst y z).integrable_sq.add (memLp_snd y z).integrable_sq).add (integrable_const 1)).const_mul C).mono' (by fun_prop) (.of_forall h)

theorem integral_outside (r : 1 ≤ R) (h : ∀ p, |f p| ≤ C * (p.1 ^ 2 + p.2 ^ 2 + 1)) :
    ∫ p in (Metric.closedBall 0 (2 * R))ᶜ, |f p| ∂joint y z ≤ 4 * C * (y.sqTail R + z.sqTail R) := by
  have c : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  rw [← integral_indicator measurableSet_closedBall.compl]
  refine integral_le_sqTail y z R (indicator_nonneg (by simp)) fun p => indicator_apply_le' (fun m => (h p).trans ?_) fun _ => by positivity
  rw [mul_comm 4, mul_assoc]; gcongr C * ?_
  have a := le_max_left (p.1 ^ 2 - R) 0; have b := le_max_left (p.2 ^ 2 - R) 0
  have m : 2 * R < |p.1| ∨ 2 * R < |p.2| := by simpa [Prod.norm_def, imp_iff_not_or] using m
  obtain m | m := m <;> nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2]

end

variable {γ : ι → Type*} [∀ i, Lattice (γ i)] [∀ i, BoundedOrder (γ i)] [∀ i, RankLattice (γ i)] {x y z : ∀ i, Flag (γ i)}

/-- `∀ ε > 0, ∃ R, ∀ᶠ i in l, (y i).sqTail R ≤ ε`, as used in `Flag.Lim.tame`, `Flag.UnifSq.add`. -/
def UnifSq (l : Filter ι) (y : ∀ i, Flag (γ i)) : Prop := ∀ ε > 0, ∃ R, ∀ᶠ i in l, (y i).sqTail R ≤ ε

namespace UnifSq

theorem eventually (h : UnifSq l y) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ R in atTop, ∀ᶠ i in l, (y i).sqTail R ≤ ε :=
  eventually_atTop.2 ((h ε pos).imp fun _ h _ l => h.mono fun _ => (antitone_sqTail _ l).trans)

theorem of_growth {g : ℝ → ℝ} (grow : ∀ δ > 0, ∃ R, ∀ x, max (x ^ 2 - R) 0 ≤ δ * g x) {C : ℝ}
    (h : ∀ᶠ i in l, Integrable g (y i).law ∧ ∫ x, g x ∂(y i).law ≤ C) : UnifSq l y := fun ε pos =>
  let ⟨δ, p, lt⟩ := exists_pos_mul_lt pos C
  (grow δ p).imp fun R e => h.mono fun i h => (integral_mono (integrable_sqTail _ R) (h.1.const_mul δ) e).trans (by rw [integral_const_mul]; nlinarith)

theorem of_fourth {C : ℝ} (h : ∀ᶠ i in l, Integrable (· ^ 4) (y i).law ∧ ∫ x, x ^ 4 ∂(y i).law ≤ C) : UnifSq l y :=
  of_growth (fun δ p => ⟨δ⁻¹, fun x => max_le (by field_simp; nlinarith [sq_nonneg (δ * x ^ 2 - 1)]) (by positivity)⟩) h

variable [∀ i, CompleteSpace (γ i)]

theorem add (h : UnifSq l y) (h' : UnifSq l z) : UnifSq l fun i => y i + z i := fun ε pos => by
  obtain ⟨R, a, b⟩ := ((h.eventually (ε := ε / 4) (by positivity)).and (h'.eventually (ε := ε / 4) (by positivity))).exists
  refine ⟨4 * R, (a.and b).mono fun i h => ?_⟩
  rw [sqTail, integral_law_add _ _ _]
  refine (integral_le_sqTail (C := 2) _ _ R (by simp) fun p => max_le ?_ (by positivity)).trans (by linarith)
  linarith [le_max_left (p.1 ^ 2 - R) 0, le_max_left (p.2 ^ 2 - R) 0, sq_nonneg (p.1 - p.2)]

theorem opposite (h : UnifSq l y) (o : ∀ᶠ i in l, y i + z i = 0) : UnifSq l z := fun ε pos =>
  (h ε pos).imp fun R h => (h.and o).mono fun i h => by simpa [sqTail, integral_opposite h.2] using h.1

end UnifSq

variable (l γ β) in
/-- Structure for limit with fields `Rel`, `top`, `inf`, `tendsto`. See `Flag.Lim.le`. -/
structure Lim where
  /-- Field of `Lim` used by `Flag.Lim.le`, `Flag.Lim.tame`. -/
  Rel : (∀ i, γ i) → β → Prop
  top : Rel (fun _ => ⊤) ⊤
  inf {X Y a b} : Rel X a → Rel Y b → Rel (fun i => X i ⊓ Y i) (a ⊓ b)
  tendsto {X a} : Rel X a → Tendsto (fun i => rk (X i)) l (𝓝 (rk a))

/-- `∃ Y, (∀ t, Λ.Rel (y · t) (Y t)) ∧ Near w Y`, as used in `Flag.Lim.tends_reg`, `Flag.Lim.Tends.add`. -/
def Lim.Tends (Λ : Lim β l γ) (y : ∀ i, Flag (γ i)) (w : Flag β) : Prop := ∃ Y, (∀ t, Λ.Rel (y · t) (Y t)) ∧ Near w Y

namespace Lim
variable {Λ : Lim β l γ} {u v w : Flag β}

theorem le [l.NeBot] {X Y a b} (h : Λ.Rel X a) (h' : Λ.Rel Y b) (e : ∀ᶠ i in l, X i ≤ Y i) : a ≤ b :=
  inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_tendsto_of_tendsto (Λ.tendsto h) (Λ.tendsto (Λ.inf h h')) (e.mono fun i e => by simp [e])))

theorem tame [l.NeBot] {Y : ℝ → β} (h : ∀ t, Λ.Rel (y · t) (Y t)) (U : UnifSq l y) : Tame Y := by
  obtain ⟨R, b⟩ := U 1 one_pos
  have pos (k : ℕ) : 0 ≤ k * tails Y k := mul_nonneg (by simp) (tails_nonneg ..)
  refine ⟨fun s t e => le (h t) (h s) (.of_forall fun i => (y i).antitone e), summable_of_sum_range_le (c := 1 + rk (⊤ : β) * R) pos fun n => ?_⟩
  refine (le_add_of_nonneg_right (pos n)).trans ((Finset.sum_range_succ _ n).ge.trans ?_)
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun (k : ℕ) _ => ((Λ.tendsto (h k)).add ((Λ.tendsto Λ.top).sub (Λ.tendsto (h (-k))))).const_mul _)
    (((Λ.tendsto Λ.top).mul_const R).const_add 1) (b.mono fun i b => (sum_tails_le (y i) n).trans (by linarith [norm_sq_le_sqTail (y i) R]))

theorem tends_reg [CompleteSpace β] {Y : ℝ → β} (h : ∀ t, Λ.Rel (y · t) (Y t)) (t : Tame Y) : Λ.Tends y (reg Y t) := ⟨Y, h, near_reg t⟩

namespace Tends
variable (h : Λ.Tends y v) (h' : Λ.Tends z w) (U : UnifSq l y) (U' : UnifSq l z)
include h U

section
include h' U'

theorem integral_joint {f : ℝ × ℝ → ℝ} (c : Continuous f) (C : ℝ) (g : ∀ p, |f p| ≤ C * (p.1 ^ 2 + p.2 ^ 2 + 1)) :
    Tendsto (fun i => ∫ p, f p ∂joint (y i) (z i)) l (𝓝 (∫ p, f p ∂joint v w)) := by
  obtain ⟨Y, r, n⟩ := h; obtain ⟨Z, r', n'⟩ := h'
  refine tendsto_integral_plane (Measure.dense_of_ae ((n.ae v.antitone).and (n'.ae w.antitone))) (by simpa using Λ.tendsto Λ.top)
    (fun s a t b => ?_) c (fun _ => integrable_joint _ _ c g) (integrable_joint _ _ c g) fun ε pos => ?_
  · simpa only [joint_quadrant, a.1, b.2] using Λ.tendsto (Λ.inf (r s) (r' t))
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (8 * C)
  have : 0 ≤ C := by simpa using (abs_nonneg _).trans (g 0)
  obtain ⟨R, r, ⟨a, b⟩, c, d⟩ := ((eventually_ge_atTop 1).and (((U.eventually p).and (U'.eventually p)).and
    ((v.tendsto_sqTail.eventually_le_const p).and (w.tendsto_sqTail.eventually_le_const p)))).exists
  exact ⟨_, isCompact_closedBall 0 (2 * R), (integral_outside v w R r g).trans (by nlinarith),
    (a.and b).mono fun i h => (integral_outside _ _ R r g).trans (by nlinarith)⟩

theorem pair : Tendsto (fun i => pair (y i) (z i)) l (𝓝 (pair v w)) :=
  h.integral_joint h' U U' (by fun_prop) 1 fun p => abs_le.2 ⟨by nlinarith [sq_nonneg (p.1 + p.2)], by nlinarith [sq_nonneg (p.1 - p.2)]⟩

theorem dist : Tendsto (fun i => dist (y i) (z i)) l (𝓝 (dist v w)) := h.integral_joint h' U U' (by fun_prop) 1 fun p => by
  rw [abs_abs]; nlinarith [abs_sub p.1 p.2, sq_abs p.1, sq_abs p.2, sq_nonneg (|p.1| - 1), sq_nonneg (|p.2| - 1)]

theorem add [l.NeBot] [∀ i, CompleteSpace (γ i)] [CompleteSpace β] (H : Λ.Tends x u) (e : ∀ᶠ i in l, x i = y i + z i) : u = v + w := by
  have V : UnifSq l x := fun ε pos => (U.add U' ε pos).imp fun R h => (h.and e).mono fun i h => h.2 ▸ h.1
  have := le_of_tendsto_of_tendsto (((H.pair H V V).add (h.pair h U U)).add (h'.pair h' U' U'))
    ((((H.pair h V U).add (H.pair h' V U')).sub (h.pair h' U U')).const_mul 2) <| e.mono fun i e => by
      simp only [e, pair_self, Flag.norm_add_sq, pair_add_self]; rw [add_comm (y i), pair_add_self, pair_comm]; linarith
  simp only [pair_self] at this
  exact eq_of_le_pair (by rw [Flag.norm_add_sq]; linarith [le_pair_add_right u v w])

end

theorem integral {f : ℝ → ℝ} (c : Continuous f) (C : ℝ) (g : ∀ x, |f x| ≤ C * (x ^ 2 + 1)) :
    Tendsto (fun i => ∫ x, f x ∂(y i).law) l (𝓝 (∫ x, f x ∂v.law)) := by
  have : 0 ≤ C := by simpa using (abs_nonneg _).trans (g 0)
  simpa only [integral_fst _ _ f] using h.integral_joint h U U (f := fun p => f p.1) (by fun_prop) C fun p => by nlinarith [g p.1, sq_nonneg p.2]

theorem mean : Tendsto (fun i => (y i).mean) l (𝓝 v.mean) := h.integral U (by fun_prop) 1 fun x => by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
theorem norm : Tendsto (fun i => ‖y i‖) l (𝓝 ‖v‖) := by simpa using (h.pair h U U).sqrt

theorem integral_le [l.NeBot] {g : ℝ → ℝ} (c : Continuous g) {B : ℝ} (b : ∀ x, B ≤ g x) {m : ι → ℝ} {M : ℝ} (t : Tendsto m l (𝓝 M))
    (e : ∀ᶠ i in l, Integrable g (y i).law ∧ ∫ x, g x ∂(y i).law ≤ m i) : Integrable g v.law ∧ ∫ x, g x ∂v.law ≤ M := by
  have bd (n : ℝ) x : |min (g x) n| ≤ |B| + |n| := by have := b x; grind
  have int (n : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fun x => min (g x) n) μ := .of_bound (by fun_prop) _ (.of_forall (bd n))
  have le (n : ℕ) : ∫ x, min (g x) n ∂v.law ≤ M := le_of_tendsto_of_tendsto
    (h.integral U (by fun_prop) _ fun x => (bd n x).trans (le_mul_of_one_le_right (by positivity) (by simp [sq_nonneg]))) t
    (e.mono fun i e => (integral_mono (int n _) e.1 fun _ => min_le_left ..).trans e.2)
  have mono x : Monotone fun n : ℕ => min (g x) n := monotone_const.min Nat.mono_cast
  have lim x : Tendsto (fun n : ℕ => min (g x) n) atTop (𝓝 (g x)) :=
    tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (g x)).mono (by simp))
  have i : Integrable g v.law := integrable_of_tendsto (.of_forall lim) (fun n => (int n _).1) <|
    ne_top_of_le_ne_top (b := .ofReal (M + rk (⊤ : β) * (2 * |B|))) (by simp) <| liminf_le_of_frequently_le' <| .of_forall fun n => by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (int n _)]
      refine ENNReal.ofReal_le_ofReal ((integral_mono (int n _).abs ((int n _).add (integrable_const (2 * |B|))) fun x => ?_).trans ?_)
      · have := le_min ((neg_abs_le B).trans (b x)) ((neg_nonpos.2 (abs_nonneg B)).trans n.cast_nonneg)
        simp only [Pi.add_apply, abs_le]; constructor <;> linarith [abs_nonneg B]
      · rw [integral_add' (int n v.law) (integrable_const _)]; simpa using le n
  exact ⟨i, le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => int n _) i (.of_forall mono) (.of_forall lim)) le⟩

end Tends
end Lim

end GaussianFoundations.Flag
