-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Centre.LatticeBuilding
import GaussianModel.Foundations.Flag.Integrals
import GaussianModel.Foundations.Flag.Subquotient

noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Topology Set MeasureTheory

theorem tendsto_of_integrable {ψ : ℝ → ℝ} (m : Antitone ψ) (h0 : ∀ a, 0 ≤ ψ a) (i : IntegrableOn ψ (Ioi 0)) : Tendsto ψ atTop (𝓝 0) := by
  have t := tendsto_atTop_ciInf m ⟨0, forall_mem_range.2 h0⟩
  rwa [IntegrableAtFilter.eq_zero_of_tendsto ⟨_, Ioi_mem_atTop 0, i⟩ (fun s hs => ?_) t] at t
  obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
  exact top_le_iff.1 ((Real.volume_Ici (a := b)).ge.trans (measure_mono hb))

theorem tail_integral {G ψ : ℝ → ℝ} (m : Antitone G) (h0 : ∀ a, 0 ≤ G a) (e : ∀ a b, ∫ t in a..b, G t = ψ a - ψ b)
    (t : Tendsto ψ atTop (𝓝 0)) : Tendsto G atTop (𝓝 0) ∧ ∀ a, ∫ t in Ioi a, G t = ψ a := by
  have l a : Tendsto (fun b => ∫ t in a..b, G t) atTop (𝓝 (ψ a)) := by simpa [e] using t.const_sub (ψ a)
  have i a : IntegrableOn G (Ioi a) := integrableOn_Ioi_of_intervalIntegral_norm_tendsto (ψ a) a
    (fun b => (m.intervalIntegrable (a := a) (b := b)).1) tendsto_id (by simpa [abs_of_nonneg (h0 _)] using l a)
  exact ⟨tendsto_of_integrable m h0 (i 0), fun a => tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi a (i a) tendsto_id) (l a)⟩

variable {α : Type*} {β : Type} [Lattice α] [Building α] [Lattice β] [BoundedOrder β] [RankLattice β] {X Y Z A B M : α}

/-- Predicate for view from lattice used in `Cube.Space.under_tw`, `Cube.Space.Under.sup`. -/
def Under (X Y : α) : Prop := IntegrableOn (fun a => ex (tw a X) Y) (Ioi 0)

/-- `2 * ∫ a in Ioi 0, (ex (tw a X) Y + ex (tw a Y) X)`, as used in `Cube.Space.View.d2_le`, `Cube.Space.View.norm_flag`. -/
def auxiliarySquare (X Y : α) : ℝ := 2 * ∫ a in Ioi 0, (ex (tw a X) Y + ex (tw a Y) X)

theorem Under.of_le {f : ℝ → ℝ} (i : IntegrableOn f (Ioi 0)) (h : ∀ a, ex (tw a X) Y ≤ f a) : Under X Y :=
  Integrable.mono' i (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun a => by simpa [abs_of_nonneg (ex_nonneg ..)] using h a)

theorem Under.scale (h : Under X Y) {c : ℝ} (hc : 0 < c) : IntegrableOn (fun a => ex (tw (c * a) X) Y) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff (fun a => ex (tw a X) Y) 0 hc).2 (by rwa [mul_zero])

theorem Under.trans (h : Under X Y) (h' : Under Y Z) : Under X Z :=
  .of_le ((h.scale (c := 2⁻¹) (by simp)).add (h'.scale (c := 2⁻¹) (by simp))) fun a => by simpa using ex_two_le X Z Y (2⁻¹ * a)

theorem under_tw {c : ℝ} (h : tw c X ≤ Y) : Under X Y :=
  IntegrableOn.of_forall_sdiff_eq_zero (s := Icc 0 c) (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Ioi fun a l =>
    ex_of_le ((tw_anti X (not_lt.1 fun k => l.2 ⟨le_of_lt l.1, k.le⟩)).trans h)

theorem Under.sup (h : Under X Z) (h' : Under Y Z) : Under (X ⊔ Y) Z :=
  .of_le (Integrable.add h h') fun a => by simpa [tw_sup] using ex_sup (tw a X) (tw a Y) Z Z

theorem Under.tendsto (h : Under X Y) : Tendsto (fun a => ex (tw a X) Y) atTop (𝓝 0) :=
  tendsto_of_integrable (fun _ _ l => ex_mono (tw_anti _ l) le_rfl) (fun _ => ex_nonneg ..) h

/-- `Under X Y ∧ Under Y X`, as used in `Cube.Space.View.above`, `Cube.Space.View.d2_le`. -/
def Near (X Y : α) : Prop := Under X Y ∧ Under Y X

theorem Near.tw_right (h : Near X Y) (c : ℝ) : Near X (tw c Y) := ⟨h.1.trans (under_tw le_rfl), (under_tw (c := -c) (by simp)).trans h.2⟩

theorem dsq_le_two_mul_add_and_isMid_iff (hA : Near A M) (hB : Near B M) :
    auxiliarySquare A B ≤ 2 * auxiliarySquare A M + 2 * auxiliarySquare B M ∧ (IsMid A B M ↔ 2 * auxiliarySquare A M + 2 * auxiliarySquare B M ≤ auxiliarySquare A B) := by
  let f (A B : α) (a : ℝ) := ex (tw a A) M + ex (tw a M) B - ex (tw (2 * a) A) B
  have pos A B a : 0 ≤ f A B a := sub_nonneg.2 (ex_two_le ..)
  have sy a : f B A a = f A B (-a) := by simp only [f, mid_defect, neg_neg, inf_comm (tw a B) (tw _ A)]; ring
  have k {A B} (hA : Near A M) (hB : Near B M) : IntegrableOn (f A B) (Ioi 0) ∧ ∫ a in Ioi 0, f A B a =
      (∫ a in Ioi 0, ex (tw a A) M) + (∫ a in Ioi 0, ex (tw a M) B) - 2⁻¹ * ∫ a in Ioi 0, ex (tw a A) B := by
    have i := (hA.1.trans hB.2).scale two_pos
    refine ⟨(Integrable.add hA.1 hB.2).sub i, (integral_sub (Integrable.add hA.1 hB.2) i).trans ?_⟩
    rw [integral_add' hA.1 hB.2, integral_comp_mul_left_Ioi (fun a => ex (tw a A) B) 0 two_pos]; simp
  have e : 2 * auxiliarySquare A M + 2 * auxiliarySquare B M - auxiliarySquare A B = 4 * ∫ a in Ioi 0, (f A B + f B A) a := by
    unfold auxiliarySquare
    rw [integral_add' (k hA hB).1 (k hB hA).1, (k hA hB).2, (k hB hA).2, integral_add hA.1 hA.2, integral_add hB.1 hB.2,
      integral_add (hA.1.trans hB.2) (hB.1.trans hA.2)]; ring
  have p : 0 ≤ f A B + f B A := fun a => add_nonneg (pos ..) (pos ..)
  have n := integral_nonneg (μ := volume.restrict (Ioi 0)) p
  refine ⟨by linarith, fun h => ?_, fun h a => ?_⟩
  · have z a : f A B a = 0 := (sub_nonpos.2 (h a)).antisymm (pos ..)
    simp [sy, z] at e; linarith
  have c : Continuous (f A B + f B A) := .add (by fun_prop) (by fun_prop)
  have z := (Measure.eqOn_open_of_ae_eq ((integral_eq_zero_iff_of_nonneg p ((k hA hB).1.add (k hB hA).1)).1 (by linarith)) isOpen_Ioi
    c.continuousOn continuousOn_const).closure c continuous_const (x := |a|) (by simp)
  refine sub_nonpos.1 (show f A B a ≤ 0 from ?_)
  obtain e | e := abs_choice a <;> simp [e, sy] at z <;> linarith [pos A B (-a)]

/-- Structure for view from lattice with fields including `top`, `top_inf`, `top_sup`, `one`. See `Cube.Space.View.mono`. -/
structure View (β : Type) [Lattice β] [BoundedOrder β] [RankLattice β] (M : α) where
  /-- Field of `View` used by `Cube.Space.View.mono`, `Cube.Space.View.anti`. -/
  top : α → β
  top_inf (X : α) : top (X ⊓ M) = top X
  top_sup {X Y : α} : X ≤ M → Y ≤ M → top (X ⊔ Y) = top X ⊔ top Y
  one : rk (⊤ : β) = 1
  tendsto (X : α) : Tendsto (fun ε => (ex (tw (-ε) X) M - ex X M) / ε) (𝓝[>] 0) (𝓝 (rk (top X)))

namespace View
variable (W : View β M)

theorem mono (h : X ≤ Y) : W.top X ≤ W.top Y := by
  rw [← W.top_inf X, ← W.top_inf Y, ← sup_eq_right, ← W.top_sup inf_le_right inf_le_right, sup_eq_right.2 (inf_le_inf_right _ h)]

theorem anti (X : α) : Antitone fun t => rk (W.top (tw t X)) := fun _ _ h => rk_mono (W.mono (tw_anti _ h))

theorem integral_above (X : α) (a b : ℝ) : ∫ t in a..b, rk (W.top (tw t X)) = ex (tw a X) M - ex (tw b X) M := by
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun b => ex (tw (-b) X) M) (f' := fun b => rk (W.top (tw (-b) X)))
    (a := -b) (b := -a) (Continuous.continuousOn (by fun_prop)) (fun x _ => ?_) ((W.anti X).comp fun _ _ => neg_le_neg).intervalIntegrable
  · simpa [intervalIntegral.integral_comp_neg fun t => rk (W.top (tw t X))] using this
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine ((W.tendsto (tw (-x) X)).comp (f := (· - x)) (tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left inf_le_left, eventually_nhdsWithin_of_forall (by simp)⟩)).congr fun y => ?_
  simp [slope_def_field, sub_add_eq_add_sub]

theorem integral_below (X : α) (a b : ℝ) : ∫ t in a..b, (1 - rk (W.top (tw (-t) X))) = ex (tw a M) X - ex (tw b M) X := by
  rw [intervalIntegral.integral_comp_neg fun t => 1 - rk (W.top (tw t X)), intervalIntegral.integral_sub (by simp) (W.anti X).intervalIntegrable,
    integral_above, ex_swap X (tw a M), ex_swap X (tw b M), ex_tw_right, ex_tw_right]
  simp; ring

theorem le_one (x : β) (W : View β M) : rk x ≤ 1 := W.one ▸ rk_mono le_top

theorem above (h : Near X M) : Tendsto (fun t => rk (W.top (tw t X))) atTop (𝓝 0) ∧ ∀ a, ∫ t in Ioi a, rk (W.top (tw t X)) = ex (tw a X) M :=
  tail_integral (W.anti X) (by simp) (W.integral_above X) h.1.tendsto

theorem anti' (X : α) : Antitone fun t => 1 - rk (W.top (tw (-t) X)) := fun _ _ l => sub_le_sub_left (W.anti X (neg_le_neg l)) _

theorem below (h : Near X M) : Tendsto (fun t => 1 - rk (W.top (tw (-t) X))) atTop (𝓝 0) ∧
    ∀ a, ∫ t in Ioi a, (1 - rk (W.top (tw (-t) X))) = ex (tw a M) X :=
  tail_integral (W.anti' X) (fun _ => sub_nonneg.2 (W.le_one _)) (W.integral_below X) h.2.tendsto

theorem exists_law (h : Near X M) : ∃ μ, Flag.IsLaw (fun t => W.top (tw t X)) μ := by
  have step {G : ℝ → ℝ} (m : Antitone G) {a b} (l : a ≤ b) : (b - a) * G b ≤ ∫ t in a..b, G t := by
    simpa using intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const m.intervalIntegrable fun x hx => m hx.2
  have left t : Tendsto (fun t => rk (W.top (tw t X))) (𝓝[≤] t) (𝓝 (rk (W.top (tw t X)))) := by
    refine tendsto_order.2 ⟨fun c l => eventually_nhdsWithin_of_forall fun s hs => l.trans_le (W.anti X hs), fun c l => ?_⟩
    obtain ⟨ε, h1, (h2 : 0 < ε)⟩ := (((W.tendsto (tw t X)).eventually_lt_const l).and self_mem_nhdsWithin).exists
    have : Continuous fun s => (ex (tw (-ε + s) X) M - ex (tw s X) M) / ε := by fun_prop
    rw [tw_tw] at h1
    filter_upwards [nhdsWithin_le_nhds ((this.tendsto t).eventually_lt_const h1)] with s hs
    exact lt_of_le_of_lt ((le_div_iff₀' h2).2 (by simpa [integral_above] using step (W.anti X) (by linarith : -ε + s ≤ s))) hs
  have bot : Tendsto (fun t => rk (W.top (tw t X))) atBot (𝓝 1) := by simpa using ((W.below h).1.comp tendsto_neg_atBot_atTop).const_sub 1
  obtain ⟨μ, f, e⟩ := Flag.exists_tail (W.anti X) left (W.above h).1 bot
  refine ⟨μ, f, tendsto_nhds_unique (Flag.tail_atBot μ) (by simpa [e, W.one] using bot), e, ?_⟩
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall sq_nonneg)).2 ?_⟩
  have := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun x => |x|) (.of_forall abs_nonneg) (by fun_prop) two_pos
  norm_num at this; rw [this]
  refine ENNReal.mul_lt_top (by simp) (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_)
    (((h.1.scale (c := 2⁻¹) (by simp)).add (h.2.scale (c := 2⁻¹) (by simp))).const_mul 2).lintegral_lt_top)
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]; refine ENNReal.ofReal_le_ofReal ?_
  have h1 := step (W.anti X) (by linarith : 2⁻¹ * t ≤ t); have h2 := step (W.anti' X) (by linarith : 2⁻¹ * t ≤ t)
  have h3 := (measureReal_mono (μ := μ) (show {a | t < |a|} ⊆ Ici t ∪ (Ici (-t))ᶜ from
    fun a (l : t < |a|) => (lt_abs.1 l).imp le_of_lt fun l (k : -t ≤ a) => by linarith)).trans (measureReal_union_le ..)
  rw [measureReal_compl measurableSet_Ici, e, e, tendsto_nhds_unique (Flag.tail_atBot μ) (b := 1) (by simpa [e] using bot)] at h3
  rw [integral_above] at h1; rw [integral_below] at h2; dsimp
  nlinarith [ex_nonneg (tw t X) M, ex_nonneg (tw t M) X]

/-- Construction for view from lattice used in `Cube.Space.View.mean_flag`, `Cube.Space.View.norm_flag`. -/
def flag (h : Near X M) : Flag β := ⟨fun t => W.top (tw t X), fun _ _ l => W.mono (tw_anti _ l), W.exists_law h⟩

theorem flag_apply (h : Near X M) (t : ℝ) : W.flag h t = W.top (tw t X) := rfl

theorem pos_part (h : Near X M) (a : ℝ) : ∫ x, max (x - a) 0 ∂(W.flag h).law = ex (tw a X) M :=
  ((W.flag h).integral_above a).2.symm.trans ((W.above h).2 a)

theorem neg_part (h : Near X M) (a : ℝ) : ∫ x, max (-a - x) 0 ∂(W.flag h).law = ex (tw a M) X := by
  rw [← ((W.flag h).integral_below (-a)).2, ← integral_comp_neg_Ioi, W.one]; exact (W.below h).2 a

theorem mean_flag (h : Near X M) : (W.flag h).mean = vl X - vl M := by
  have h1 := W.pos_part h 0; have h2 := W.neg_part h 0
  have := integral_sub (W.flag h).integrable.pos_part (W.flag h).integrable.neg_part
  simp at h1 h2 this; rw [Flag.mean, this, h1, h2, ex_swap X M]; ring

theorem dsq_tw_eq_norm_sq_add_mean_add_sq (h : Near X M) (c : ℝ) : auxiliarySquare X (tw c M) = ‖W.flag h‖ ^ 2 + 2 * c * (W.flag h).mean + c ^ 2 := by
  have h1 := (Flag.integral_sq_eq (X := fun x => x + c) (by fun_prop) ((W.flag h).memLp.add (memLp_const c))).2
  rw [← Flag.integral_fst _ (W.flag h) (fun x => (x + c) ^ 2), Flag.integral_quad _ _ 1 0 0 (2 * c) 0 (c ^ 2), W.one] at h1
  refine Eq.trans ?_ (h1.symm.trans (by ring))
  unfold auxiliarySquare; congr 2; ext a
  rw [ex_tw_right, tw_tw, tw_tw, ← W.pos_part h, ← W.neg_part h]; congr 2 <;> ext <;> ring_nf

theorem norm_flag (h : Near X M) : ‖W.flag h‖ ^ 2 = auxiliarySquare X M := by simpa using (W.dsq_tw_eq_norm_sq_add_mean_add_sq h 0).symm

theorem tail_le (h : Near X M) (h' : Near Y M) (a : ℝ) :
    ∫ p, max (p.1 - p.2 - a) 0 ∂(W.flag h).joint (W.flag h') ≤ ex (tw a X) Y := by
  have n : Near (tw a X ⊔ Y) M := ⟨((under_tw (c := -a) (by simp)).trans h.1).sup h'.1, h'.2.trans (under_tw (c := 0) (by simp))⟩
  refine ((Flag.integrates_excess_shift ..).le (Flag.integrates_rk_sub (W.flag n) (W.flag h')) fun t => ?_).trans (by simp [mean_flag, ex])
  exact sub_le_sub_right (rk_mono (sup_le (W.mono (by simp [tw_sup])) (W.mono (by simp [tw_sup])))) _

theorem d2_le (h : Near X M) (h' : Near Y M) : auxiliarySquare X M - 2 * (W.flag h).pair (W.flag h') + auxiliarySquare Y M ≤ auxiliarySquare X Y := by
  obtain ⟨i, e⟩ := Flag.integral_sq_eq (by fun_prop) (Flag.memLp_sub (W.flag h) (W.flag h'))
  rw [← W.norm_flag h, ← W.norm_flag h', ← Flag.d2_sq, Flag.d2_sq_eq_integral, e]
  refine mul_le_mul_of_nonneg_left (integral_mono i (Integrable.add (h.1.trans h'.2) (h'.1.trans h.2)) fun a => ?_) two_pos.le
  refine add_le_add (W.tail_le h h' a) ?_
  rw [Flag.integral_swap]; simpa using W.tail_le h' h a

theorem opposite (hA : Near A M) (hB : Near B M) (m : IsMid A B M) :
    (W.flag hA).mean + (W.flag hB).mean = 0 ∧ ∀ᵐ p ∂(W.flag hA).joint (W.flag hB), p.1 + p.2 = 0 := by
  have z : (W.flag hA).mean + (W.flag hB).mean = 0 := by
    have h1 := (dsq_le_two_mul_add_and_isMid_iff hA hB).2.1 m
    have h2 := (dsq_le_two_mul_add_and_isMid_iff (hA.tw_right (-((W.flag hA).mean + (W.flag hB).mean) / 2)) (hB.tw_right _)).1
    rw [W.dsq_tw_eq_norm_sq_add_mean_add_sq hA, W.dsq_tw_eq_norm_sq_add_mean_add_sq hB, norm_flag, norm_flag] at h2; nlinarith
  have s (a : ℝ) : 1 ≤ rk (W.flag hA a ⊔ W.flag hB (-a)) := by
    rw [flag_apply, flag_apply, ← W.top_inf, ← W.top_inf (tw _ B), ← W.top_sup inf_le_right inf_le_right]
    refine ge_of_tendsto (W.tendsto _) (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
    rw [le_div_iff₀ hε, ex_of_le (X := _ ⊔ _) (by simp), ex_swap, volume_twist₂]
    linarith [m a, mid_defect A B M a, volume_modular (tw a A ⊓ M) (tw (-a) B ⊓ M), ex_nonneg M (tw (-ε) (tw a A ⊓ M ⊔ tw (-a) B ⊓ M)),
      volume_mono₂ (inf_le_inf (inf_le_left : tw a A ⊓ M ≤ _) (inf_le_left : tw (-a) B ⊓ M ≤ _))]
  have q (a : ℚ) : ∀ᵐ p ∂(W.flag hA).joint (W.flag hB), (a : ℝ) ≤ p.1 ∨ -(a : ℝ) ≤ p.2 := by
    refine (measureReal_eq_zero_iff (s := {p : ℝ × ℝ | (a : ℝ) ≤ p.1 ∨ -(a : ℝ) ≤ p.2}ᶜ)).1 (le_antisymm ?_ measureReal_nonneg)
    rw [measureReal_compl (by measurability), Flag.joint_or, Flag.joint_univ, W.one]; linarith [s a]
  refine ⟨z, (integral_eq_zero_iff_of_nonneg_ae ((ae_all_iff.2 q).mono fun p hp => not_lt.1 fun l => ?_)
    ((Flag.memLp_add ..).integrable one_le_two)).1 (by simpa [integral_add (Flag.integrable_fst ..) (Flag.integrable_snd ..)] using z)⟩
  obtain ⟨a, h1, h2⟩ := exists_rat_btwn (lt_neg_iff_add_neg.2 l)
  obtain h | h := hp a <;> linarith

open scoped symmDiff in
theorem cube [CompleteSpace β] {s : Type} [Fintype s] [DecidableEq s] (Q : Finset s → α) (g : Finset s → ℝ → ℝ) {D : ℝ} (hD : 0 < D)
    (hg : ∀ Z Z' a, ex (tw a (Q Z)) (Q Z') = g (Z ∆ Z') a) (eu : ∀ Z, ∫ a in Ioi 0, g Z a = D * Z.card) (m : IsMid (Q ∅) (Q .univ) M) :
    ∃ y : Finset s → Flag β, (∀ Z t, y Z t = W.top (tw t (Q Z))) ∧ (∀ Z, (y Z).mean = 0) ∧
      (∀ Z, ∀ᵐ p ∂(y Z).joint (y Zᶜ), p.1 + p.2 = 0) ∧ (∀ Z, ‖y Z‖ ^ 2 = D * Fintype.card s) ∧
      (∀ Z Z', D * (Fintype.card s - 2 * (Z ∆ Z').card) ≤ (y Z).pair (y Z')) ∧
      ∀ Z Z' a, ∫ p, max (p.1 - p.2 - a) 0 ∂(y Z).joint (y Z') ≤ g (Z ∆ Z') a := by
  have u Z Z' : Under (Q Z) (Q Z') := by
    obtain rfl | h := eq_or_ne Z Z'
    · exact under_tw (c := 0) (by simp)
    · exact Integrable.of_integral_ne_zero (by simp [hg, eu, hD.ne', h])
  have n Z : Near (Q Z) M :=
    ⟨(u Z ∅).trans (.of_le ((u ∅ .univ).scale two_pos) fun a => (le_add_of_nonneg_right (ex_nonneg ..)).trans (m a)),
      .trans (.of_le ((u ∅ .univ).scale two_pos) fun a => (le_add_of_nonneg_left (ex_nonneg ..)).trans (m a)) (u .univ Z)⟩
  have d Z Z' : auxiliarySquare (Q Z) (Q Z') = 4 * D * (Z ∆ Z').card := by
    rw [auxiliarySquare, integral_add (u ..) (u ..)]; simp only [hg, eu, symmDiff_comm Z']; ring
  have cc (Z : Finset s) : (Zᶜ.card : ℝ) = Fintype.card s - Z.card := eq_sub_of_add_eq (mod_cast Z.card_compl_add_card)
  have le Z : auxiliarySquare (Q Z) M ≤ D * Fintype.card s := by
    have h1 := W.d2_le (n ∅) (n Z); have h2 := W.d2_le (n .univ) (n Z); have h3 := (dsq_le_two_mul_add_and_isMid_iff (n ∅) (n .univ)).1
    have h4 := Flag.le_pair_add_right (W.flag (n Z)) (W.flag (n ∅)) (W.flag (n .univ))
    rw [Flag.pair_comm] at h1 h2
    rw [Flag.add_eq_zero_iff_ae.2 (W.opposite (n ∅) (n .univ) m).2] at h4
    simp only [d, show ∀ Z : Finset s, ∅ ∆ Z = Z from bot_symmDiff, show Finset.univ ∆ Z = Zᶜ from top_symmDiff Z, cc, Finset.card_univ] at h1 h2 h3
    simp at h4; linarith
  have dc Z : auxiliarySquare (Q Z) (Q Zᶜ) = 4 * D * Fintype.card s := by simp [d]
  have e Z : auxiliarySquare (Q Z) M = D * Fintype.card s := by linarith [le Z, le Zᶜ, dc Z, (dsq_le_two_mul_add_and_isMid_iff (n Z) (n Zᶜ)).1]
  have o Z := W.opposite (n Z) (n Zᶜ) ((dsq_le_two_mul_add_and_isMid_iff (n Z) (n Zᶜ)).2.2 (by linarith [le Z, le Zᶜ, dc Z]))
  refine ⟨fun Z => W.flag (n Z), fun _ _ => rfl, fun Z => ?_, fun Z => (o Z).2, fun Z => by rw [norm_flag, e], fun Z Z' => ?_,
    fun Z Z' a => hg Z Z' a ▸ W.tail_le ..⟩
  · have h1 := hg Z Zᶜ 0; have h2 := hg Zᶜ Z 0
    rw [tw_zero] at h1 h2; rw [symmDiff_comm] at h2
    linarith [(o Z).1, W.mean_flag (n Z), W.mean_flag (n Zᶜ), ex_swap (Q Z) (Q Zᶜ)]
  · linarith [W.d2_le (n Z) (n Z'), e Z, e Z', d Z Z']

end View
end GaussianFoundations.Cube.Space
