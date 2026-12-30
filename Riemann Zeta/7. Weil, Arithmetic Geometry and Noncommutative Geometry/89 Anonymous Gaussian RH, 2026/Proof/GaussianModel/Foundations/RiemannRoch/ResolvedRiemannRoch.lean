-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.ZeroEstimate

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ] {a w x x' : ℝ} {j k : ℕ}

theorem exists_tendsto_of_antitone {L : Lin} [World L] {U : ℕ → L.Sub ι} (h : Antitone U) : ∃ V, Tendsto U atTop (𝓝 V) := by
  have c := (tendsto_atTop_ciInf (f := fun n => rk (U n)) (fun _ _ l => rk_mono (h l)) ⟨0, by simp [lowerBounds]⟩).cauchySeq
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε p => (Metric.cauchySeq_iff'.1 c ε p).imp fun N e n l => ?_)
  rw [dist_of_le (h l)]; linarith [(abs_lt.1 (e n l)).1]

namespace Tower
variable (Ω : Tower)

/-- `rk (Ω.Γ k Y ⊓ Ω.Δ k x B)`, as used in `RiemannRochFamily.Tower.le_g`, `RiemannRochFamily.Tower.g_le`. -/
def g (k : ℕ) (B Y : Ω.L'.Sub ι) (x : ℝ) : ℝ := rk (Ω.Γ k Y ⊓ Ω.Δ k x B)

variable {Ω} {B Y : Ω.L'.Sub ι}

theorem T_le_Δ (o : On Ω.Sᶜ B) (l : x ≤ k) : (Ω.T k x).left ι ≤ Ω.Δ k x B := Δ_bot (ι := ι) l ▸ sec_mono (by simp) o bot_le
theorem Δ_self (o : On Ω.Sᶜ B) : Ω.Δ k k B = ⊤ := by simpa using T_le_Δ (k := k) o le_rfl

theorem map_widen (o : On Ω.Sᶜ Y) (h : j ≤ k) (l : w ≤ j) :
    (Ω.Γ j Y ⊓ (Ω.T j w).left ι).map ((Mat.widen h).left ι) = Ω.Γ k Y ⊓ (Ω.T k w).left ι := by
  rw [Γ, ← sec_widen o h, inf_comm, map_inf_comap, ← left_map, Ω.map_T h l, inf_comm]

theorem exc_delta_inf_T_le_mul_rk (o : On Ω.Sᶜ B) (l : x ≤ w) (l' : w ≤ k) : exc (Ω.Δ k x B ⊓ (Ω.T k w).left ι) ((Ω.T k x).left ι) ≤ (w - x) * rk B := by
  have := sub_nonneg.2 l
  grw [← Δ_bot l', ← Δ_bot (l.trans l'), exc_delta_inf_le_mul_res_sub (by simp) o bot_le l, res_eq Ω.Resolved.bot, res_le o, rk_bot, sub_zero]

@[simp] theorem Γ_bot : Ω.Γ k (⊥ : Ω.L'.Sub ι) = ⊥ :=
  bot_unique ((Γ_le (by simp)).trans ((Δ_bot (x := 0) (by simp)).trans (by simp [Ω.T_eq_bot le_rfl])).le)

section
variable (q : IsSubbundlePair B Y) (oB : On Ω.Sᶜ B) (oY : On Ω.Sᶜ Y)
include q oB oY

theorem le_Γ_step (lt : a < -x) (l : x ≤ k) : Ω.Γ k Y ⊓ Ω.Δ k x B ≤ Ω.Γ k (step B Y a) :=
  have o := on_step q oB oY a
  (inf_le_inf_left _ (sec_mono oB o (le_step q a))).trans (zero_estimate (subquotient_step_right q a) o oY (slopesLe_step q a) lt l)

theorem g_sub_le (lt : a < -x) (l' : x' ≤ x) (l : x ≤ k) : Ω.g k B Y x - Ω.g k B Y x' ≤ (x - x') * (Ω.res (step B Y a) - Ω.res B) := by
  have o := on_step q oB oY a
  refine le_trans ?_ ((excess_mono₃ (le_inf ((le_Γ_step q oB oY lt l).trans (Γ_le o)) inf_le_right) le_rfl).trans (exc_delta_inf_le_mul_res_sub oB o (le_step q a) l'))
  rw [excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (by order)) _

theorem tendsto_g_le {r : ℝ} (h : ∀ᶠ x in atBot, r ≤ Ω.g k B Y x) : r ≤ rk (Ω.Γ k B) := by
  have o := on_step q oB oY
  have m : Antitone fun m : ℕ => Ω.Γ k (step B Y m) := fun _ _ l => sec_mono (o _) (o _) (step_anti q (Nat.cast_le.2 l))
  obtain ⟨U, t⟩ := exists_tendsto_of_antitone m
  refine (ge_of_tendsto' ((continuous_rk.tendsto U).comp t) fun m => ?_).trans
    (rk_mono (le_sec_of_tendsto (fun _ => o _) ((tendsto_step_atTop q).comp tendsto_natCast_atTop_atTop) (m.le_of_tendsto t)))
  obtain ⟨x, h, l, l'⟩ := (h.and ((eventually_le_atBot (k : ℝ)).and (eventually_lt_atBot (-m : ℝ)))).exists
  exact h.trans (rk_mono (le_Γ_step q oB oY (by linarith) l))

end

section
variable (q : IsSubbundlePair B Y) (r : Ω.Resolved B) (o : On Ω.Sᶜ Y)
include q r o

theorem g_mono (l' : x' ≤ x) (l : x ≤ k) : Ω.g k B Y x - h0 B Y x ≤ Ω.g k B Y x' - h0 B Y x' := by
  obtain rfl | l' := l'.eq_or_lt
  · rfl
  have key {δ : ℝ} (p : 0 < δ) (m : ℕ) : Ω.g k B Y x - h0 B Y (x + 2 * δ) ≤ Ω.g k B Y (x - m * δ) - h0 B Y (x - m * δ + 2 * δ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have l : x - m * δ ≤ k := (sub_le_self _ (by positivity)).trans l
      rw [Nat.cast_succ, add_one_mul, ← sub_sub]
      generalize x - m * δ = y at ih l
      have a := g_sub_le (a := -(y - δ + 2 * δ)) q r.1 o (by linarith) (sub_le_self y p.le) l
      have b := h0_add_le q (y - δ + 2 * δ) (y + 2 * δ)
      rw [res_eq r] at a
      linear_combination ih + a + b + δ * res_le (on_step q r.1 o (-(y - δ + 2 * δ)))
  have t y : Tendsto (fun m => h0 B Y (y + 2 * ((x - x') * stageTolerance m))) atTop (𝓝 (h0 B Y y)) :=
    ((continuous_h0 q).tendsto y).comp (by simpa using ((tendsto_tolerance_atTop.const_mul (x - x')).const_mul 2).const_add y)
  refine le_of_tendsto_of_tendsto' ((t x).const_sub _) ((t x').const_sub _) fun m => ?_
  have := key (mul_pos (sub_pos.2 l') (tolerance_pos₂ m)) (m + 1)
  rwa [show x - (m + 1 : ℕ) * ((x - x') * stageTolerance m) = x' by unfold stageTolerance; push_cast; field_simp; ring] at this

theorem le_g (l : x ≤ k) : rk (Ω.Γ k Y) - h0 B Y k ≤ Ω.g k B Y x - h0 B Y x := by simpa [g, Δ_self r.1] using g_mono q r o l le_rfl

theorem g_le (l : x ≤ k) : Ω.g k B Y x - h0 B Y x ≤ rk (Ω.Γ k B) :=
  tendsto_g_le q r.1 o ((eventually_le_atBot x).mono fun y l' => (g_mono q r o l' l).trans (sub_le_self _ (h0_nonneg q y)))

end

theorem rk_Γ_inf (r : Ω.Resolved B) (b : Bdl B) (l : w ≤ k) : rk (Ω.Γ k B ⊓ (Ω.T k w).left ι) = h0 ⊥ B w := by
  have q := isSubbundlePair_bot b
  refine le_antisymm (by simpa [g, Δ_bot l] using g_le q Ω.Resolved.bot r.1 l) (sub_nonpos.1 ?_)
  refine ge_of_tendsto ((tendsto_h1 q).comp tendsto_natCast_atTop_atTop) ((eventually_ge_atTop k).mono fun m h => ?_)
  have l' := l.trans (Nat.cast_le.2 h)
  have deficiency := le_g q Ω.Resolved.bot r.1 l'
  rw [g, Δ_bot l', ← map_widen r.1 h l, rk_map_widen] at deficiency
  have riemann := (le_g (isSubbundlePair_top b) r (by simp) l').trans (g_le (isSubbundlePair_top b) r (by simp) l')
  have := h0_sub_h1 ⊥ B m
  simp [h0_top b m.cast_nonneg] at riemann this ⊢; linarith

theorem rk_Γ (r : Ω.Resolved B) (b : Bdl B) : rk (Ω.Γ k B) = h0 ⊥ B k := by simpa using rk_Γ_inf (k := k) r b le_rfl

theorem tendsto_g (q : IsSubbundlePair B Y) (r : Ω.Resolved B) (r' : Ω.Resolved Y) (x : ℝ) :
    Tendsto (fun k => Ω.g k B Y x - rk (Ω.Γ k B)) atTop (𝓝 (h0 B Y x)) := by
  have e := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x
  have t := (((tendsto_h1 (isSubbundlePair_bot q.1)).add (tendsto_h1 q)).const_sub (h0 B Y x)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using t) tendsto_const_nhds (e.mono fun k l => ?_)
    (e.mono fun k l => by linarith [g_le q r r'.1 l])
  rw [Function.comp]
  linarith [le_g q r r'.1 l, rk_Γ (k := k) r q.1, rk_Γ (k := k) r' q.2, h0_sub_h1 ⊥ B k, h0_sub_h1 ⊥ Y k, h0_sub_h1 B Y k, h1_nonneg (isSubbundlePair_bot q.2) k]

theorem hasSteps_resolved : Ω.Resolved.HasSteps := fun ι _ B Y q r r' a => resolved_of_approx fun ε p => by
  obtain ⟨b, d, l : b < a⟩ := ((Metric.tendsto_nhds.1 ((tendsto_step q a).mono_left (nhdsWithin_mono a Set.Iio_subset_Iic_self)) ε p).and
    self_mem_nhdsWithin).exists
  refine ⟨_, on_step q r.1 r'.1 b, d, ?_⟩
  obtain ⟨x, l, l'⟩ := exists_between (neg_lt_neg l)
  have : h0 B Y x - h0 B Y (-a) ≤ (x - -a) * (Ω.res (step B Y b) - Ω.res B) :=
    le_of_tendsto ((tendsto_g q r r' x).sub (tendsto_g q r r' (-a))) <| ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x).mono
      fun k h => by linarith [g_sub_le (a := b) q r.1 r'.1 (by linarith) l.le h]
  have h := h0_add_le q (-a) x
  rw [neg_neg, ← res_eq r] at h
  nlinarith

end Tower
end GaussianFoundations.RiemannRochFamily
