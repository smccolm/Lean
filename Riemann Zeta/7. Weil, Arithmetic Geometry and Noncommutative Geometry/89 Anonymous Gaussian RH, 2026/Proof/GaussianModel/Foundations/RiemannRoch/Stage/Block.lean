-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Stage.LargeNumbers
import GaussianModel.Foundations.RiemannRoch.Stage.RobustPositions

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Finset Real Filter
variable {L : Lin} [World L] {A I J : L.Sub Unit} {g : ℕ → Equiv.Perm Site} {γ σ η s D Q : ℝ}

theorem ht_lower_bound_of_robust (b : Bdl A) (i : Pairwise fun j k => Indep (perm (g j) A) (perm (g k) A)) {d : Finset ℕ} (γ0 : 0 < γ) (γ4 : 4 * γ ≤ 1)
    (σ0 : 0 < σ) (large : 1 ≤ γ * #d) (mean : #d * ht A = σ * (1 - rk A))
    (robust : ∀ X, Bdl X → (1 - γ) * ht A ≤ ht X + γ ^ 2 * σ * dist X A) (hJ : J = d.sup fun j => perm (g j) A) (X) (x : Bdl X) :
    σ * (1 - rk (X ⊔ J)) - 7 * γ * σ * (1 - rk J) ≤ ht X + 2 * γ * σ * exc J X := by
  have γ1 : γ ≤ 1 := by linarith
  have k0 : (0 : ℝ) < #d := pos_of_mul_pos_right (one_pos.trans_le large) γ0.le
  obtain ⟨e, he⟩ : ∃ e, 1 - rk A = #d * e := ⟨(1 - rk A) / #d, by field_simp⟩
  have e0 : 0 ≤ e := nonneg_of_mul_nonneg_right (by linarith [rk_le_one A]) k0
  have ha : ht A = σ * e := mul_left_cancel₀ k0.ne' (by rw [mean, he]; ring)
  have q := isSubbundlePair_bot b
  have on {S g t} (o : On S (perm g A)) := on_perm.2 (on_step q (On _).bot (on_perm.1 o) t)
  obtain ⟨Y, y, l, low, hY, iY⟩ : ∃ Y, Bdl Y ∧ Y ≤ A ∧ SlopesGe 0 ⊥ Y (-(2 * γ * σ)) ∧ ht Y ≤ ht A + -(2 * γ * σ) * (rk A - rk Y) ∧
      Pairwise fun j k => Indep (perm (g j) Y) (perm (g k) Y) :=
    ⟨_, bundle_step q _, step_le q _, slopesGe_step q _, ht_step_le_right q _, fun j k n => (i n).imp fun S => .imp on on⟩
  have r := sub_nonneg.2 (rk_mono l)
  have near : rk A - rk Y ≤ e := by
    have := robust Y y
    rw [dist_of_le l, ha] at this
    refine le_of_mul_le_mul_left ?_ (mul_pos γ0 σ0)
    linarith [mul_le_mul_of_nonneg_left γ1 (by positivity : 0 ≤ γ * σ * (rk A - rk Y))]
  have power : (1 - rk Y) ^ #d ≤ 3 * (1 - rk J) := calc
    _ ≤ ((1 + (#d : ℝ)⁻¹) * (1 - rk A)) ^ #d := pow_le_pow_left₀ (sub_nonneg.2 (rk_le_one _)) (by rw [he]; field_simp; linarith) _
    _ ≤ 3 * (1 - rk A) ^ #d := by rw [mul_pow, he]; gcongr; exact one_add_inv_pow_le_exp.trans exp_one_lt_three.le
    _ = _ := by simp [hJ, rk_finsetSup_indep (i.set_pairwise _)]
  have tail := h1_power_le (m := (1 - 3 * γ) * σ / #d) (τ := γ ^ 2 * σ) y iY d (by positivity) γ0 γ1 fun X x lX => by
    have := robust X x
    grw [dist_triangle_left X A Y, dist_of_le l, dist_of_le lX, near, ha] at this
    have lo : e ≤ (1 - rk Y) / #d := by rw [le_div_iff₀ k0]; linarith
    have hi : (1 - rk Y) / #d ≤ (1 + γ) * e := by rw [div_le_iff₀ k0]; linarith [mul_le_mul_of_nonneg_left large e0]
    linear_combination this + σ * hi + (3 * γ * σ) * lo + (γ * σ * e) * γ1
  rw [show #d * (1 - γ) * ((1 - 3 * γ) * σ / #d) = (1 - 4 * γ + 3 * γ ^ 2) * σ by field_simp; ring,
    show γ ^ 2 * σ / γ = γ * σ by field_simp] at tail
  have slopes := SlopesGe.finsetSup (s := d) (fun j _ => low.perm (isSubbundlePair_bot y) (g j)) fun j _ => (isSubbundlePair_bot y).perm (g j)
  set J' := d.sup fun j => perm (g j) Y
  have j' : Bdl J' := Bdl.finsetSup fun j _ => (subbundle_perm_iff _).2 y
  have lJ : J' ≤ J := hJ ▸ sup_mono_fun fun j _ => by simpa
  have upper := (le_h1 (isSubbundlePair_top j') (Bdl.sup x j') le_sup_right le_top _).trans tail
  have lower := slopesGe_zero.1 slopes (J' ⊓ X) (Bdl.inf j' x) (by simp) inf_le_left
  rw [ht_top, rk_top, Nat.card_unique, Nat.cast_one] at upper
  rw [← excess_eq_rank_sub_rank_inf₂] at lower
  have := sub_nonneg.2 γ4
  linear_combination upper + lower + ht_sup_add_inf x j' - congrArg ht (inf_comm X J') + γ * σ * power + 2 * γ * σ * excess_mono₃ lJ (le_refl X) +
    3 * γ ^ 2 * σ * rk_le_one (X ⊔ J') + (1 - 4 * γ) * σ * rk_mono (sup_le_sup_left lJ X) + 4 * γ * σ * rk_mono (le_sup_right : J ≤ X ⊔ J)

/-- Conditions for block with fields including `bdl`, `pos`, `le`, `slopes`. See `RiemannRochFamily.Block.mono`. -/
structure Block (η Q s D : ℝ) (I : L.Sub Unit) : Prop where
  bdl : Bdl I
  pos : 0 < D
  le : D ≤ η * s
  slopes : SlopesLe 0 I ⊤ (Q * s)
  ht_le : ht I ≤ 2 * D
  moderate (X) : Bdl X → X ≤ I → D ≤ ht X + η ^ 3 * s / 8 * (rk I - rk X)

theorem Block.mono {η'} (h : Block η Q s D I) (η0 : 0 < η) (s0 : 0 < s) (l : η ≤ η') : Block η' Q s D I :=
  { h with le := by grw [h.le, l], moderate X x k := by have := sub_nonneg.2 (rk_mono k); grw [h.moderate X x k, l] }

theorem Block.rk_step_le (h : Block η Q s D I) (η0 : 0 < η) (η1 : η ≤ 1) (s0 : 0 < s)
    (i : Pairwise fun j k => Indep (perm (g j) I) (perm (g k) I)) {d : Finset ℕ} (l : #d * D ≤ 2 * s) :
    rk (step ⊥ (d.inf fun j => perm (g j) I) (η * s - #d * D)) ≤ η := by
  have q := isSubbundlePair_bot (Bdl.finsetInf (s := d) fun j _ => (subbundle_perm_iff (g j)).2 h.bdl)
  have := (mul_step_le q (η * s - #d * D) _).trans <| h0_power_le (β := η / 4) h.bdl i d (τ := η ^ 3 * s / 8) (by positivity) (by positivity)
    (by linarith) fun X x l => (mul_le_of_le_one_right h.pos.le (rk_le_one _)).trans (h.moderate X x l)
  grw [pow_le_one₀ (rk_nonneg I) (rk_le_one I), rk_bot, sub_zero, show η ^ 3 * s / 8 / (η / 4) * 1 = η * s / 2 * η by field_simp; ring] at this
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (by linear_combination η / 4 * l) (rk_nonneg _)).trans this) (by positivity)

theorem block_step (b : Bdl J) (η0 : 0 < η) (η2 : η ≤ 1 / 2) (s0 : 0 < s) (σ0 : 0 < σ) (γ0 : 0 < γ) (γη : 112 * γ ≤ η ^ 2)
    (γQ : 16 * γ * Q ≤ η ^ 3) (lo : (1 + η / 4) * σ ≤ Q * s) (hi : Q * s ≤ (1 + η / 2) * σ) (e0 : 0 < 1 - rk J) (small : Q * (1 - rk J) ≤ η)
    (mean : ht J = σ * (1 - rk J)) (h : ∀ X, Bdl X → σ * (1 - rk (X ⊔ J)) - 7 * γ * σ * (1 - rk J) ≤ ht X + 2 * γ * σ * exc J X) :
    Block η Q s ((1 - η) * (Q * s) * (1 - rk J)) (step J ⊤ (Q * s)) := by
  have q := isSubbundlePair_top b
  obtain ⟨i, l, hI, slopes⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨bundle_step q (Q * s), le_step q (Q * s), ht_step_le_left q (Q * s), slopesLe_step q (Q * s)⟩
  generalize step J ⊤ (Q * s) = I at *
  have σQ : σ ≤ Q * s := by linarith [mul_pos η0 σ0]
  have Q0 := σ0.trans_le σQ
  have η1 : 0 < 1 - η := by linarith
  have r := sub_nonneg.2 (rk_mono l)
  have near : rk I - rk J ≤ η / 4 * (1 - rk J) := by
    have := h I i
    rw [sup_eq_left.2 l, excess_eq_zero₂.2 l] at this
    refine le_of_mul_le_mul_left ?_ (mul_pos η0 σ0)
    linear_combination 4 * (this + hI + mean + (rk I - rk J) * lo) + σ * (1 - rk J) / 4 * γη
  refine ⟨i, by positivity, ?_, slopes, ?_, fun X x k => ?_⟩
  · linear_combination s * small + (1 - rk J) * (mul_pos Q0 η0).le
  · linear_combination hI + mean + (1 - rk J) * σQ + mul_nonneg Q0.le r + 2 * (1 - rk J) * mul_le_mul_of_nonneg_left η2 Q0.le
  · have := h X x
    have r' := sub_nonneg.2 (rk_mono k)
    grw [sup_le k l, excess_mono₃ l (le_refl X), excess_of_ge₂ k] at this
    linear_combination this + σ * near + (1 - η) * (1 - rk J) * hi + (rk I - rk X) * (2 * γ * σQ + s / 8 * γQ) +
      σ * (1 - rk J) * (by linarith [mul_le_mul_of_nonneg_left η2 η0.le] : 7 * γ ≤ η / 4 + η ^ 2 / 2)

theorem exists_blocks {Z : Flow} {F : Family Z} {B : Bounds} (h : F.Obeys B) (robust : F.HasRobustPositions) (η0 : 0 < η) (η2 : η ≤ 1 / 2) (Q0 : 0 < Q) :
    ∃ k₁ : ℕ, ∀ ξ : ℝ, ∃ x k, |x - ξ| ≤ k₁ ∧ 0 < k ∧ k ≤ k₁ ∧ ∀ (g : ℕ → Equiv.Perm Site) (d : Finset ℕ), #d = k →
      Pairwise (fun j k => Disjoint (g j '' B.S) (g k '' B.S)) →
      Block η Q ξ.exp ((1 - η) * (Q * ξ.exp) * (1 - B.r) ^ k) (step (d.sup fun j => perm (g j) (F.A (Z.real x))) ⊤ (Q * ξ.exp)) := by
  obtain ⟨E0, C0, a0⟩ : _ ∧ _ ∧ _ := ⟨h.corank_pos, h.C_pos, B.a_pos⟩
  obtain ⟨γ, γ0, γη, γQ⟩ : ∃ γ > 0, 112 * γ ≤ η ^ 2 ∧ 16 * γ * Q ≤ η ^ 3 :=
    ⟨min (η ^ 2 / 112) (η ^ 3 / (16 * Q)), by positivity, by grw [min_le_left]; linarith, by grw [min_le_right]; apply le_of_eq; field_simp⟩
  obtain ⟨n, robust⟩ := robust γ γ0
  have big {c : ℝ} (p : 0 < c) (b) : ∀ᶠ k : ℕ in atTop, b ≤ c * k := (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop b
  obtain ⟨k₀, large⟩ := eventually_atTop.1 <| (eventually_gt_atTop 0).and <| (big γ0 1).and <| (big (pow_pos γ0 2) (n + 1)).and <| (big η0 5).and <|
    ((tendsto_pow_atTop_nhds_zero_of_lt_one E0.le (sub_lt_self 1 h.r_pos)).const_mul Q).eventually_le_const (u := η) (by simpa)
  have k₀0 := (large k₀ le_rfl).1
  obtain ⟨c, c0, hc⟩ : ∃ c > 0, Q = (1 + η / 4) * c / (1 - B.r) := ⟨Q * (1 - B.r) / (1 + η / 4), by positivity, by field_simp⟩
  obtain ⟨w, hw⟩ : ∃ w, exp w = c / (B.C * k₀) := ⟨_, exp_log (by positivity)⟩
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge (max (n + |w - n|) (c / (B.a * exp (w - 2 * n))))
  rw [max_le_iff] at hk₁
  refine ⟨k₁, fun ξ => ?_⟩
  obtain ⟨x, hx, robust⟩ := robust (ξ + (w - n))
  have a := h.ht_pos (Z.real x)
  obtain ⟨k, lo, hi⟩ : ∃ k : ℕ, k ≤ c * ξ.exp / ht (F.A (Z.real x)) ∧ c * ξ.exp / ht (F.A (Z.real x)) < k + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  obtain ⟨k0, kγ, kn, kη, small⟩ := large k <| Nat.le_of_lt_succ <| (Nat.cast_lt (α := ℝ)).1 <| lt_of_le_of_lt (by
    grw [le_div_iff₀ a, h.ht_le, Z.exp_real, show x ≤ ξ + w by linarith [le_of_abs_le hx], exp_add, hw]
    apply le_of_eq; field_simp) (Nat.cast_succ (R := ℝ) k ▸ hi)
  refine ⟨x, k, ?_, k0, Nat.cast_le.1 (lo.trans (le_trans ?_ hk₁.2)), fun g d e p => ?_⟩
  · grw [abs_sub_le x (ξ + (w - n)) ξ, hx, add_sub_cancel_left, hk₁.1]
  · grw [div_le_iff₀ a, ← h.le_ht_self, Z.exp_real, ← show ξ + (w - 2 * n) ≤ x by linarith [neg_le_of_abs_le hx], exp_add]
    apply le_of_eq; field_simp
  have i : Pairwise fun j k => Indep (perm (g j) (F.A (Z.real x))) (perm (g k) (F.A (Z.real x))) :=
    p.mono fun _ _ => On.indep (On.image (h.on_A _) _) (On.image (h.on_A _) _)
  have b := h.bdl (Z.real x)
  have r := h.rk_eq (Z.real x)
  generalize F.A (Z.real x) = A at *
  have rJ : 1 - rk (d.sup fun j => perm (g j) A) = (1 - B.r) ^ k := by simp [rk_finsetSup_indep (i.set_pairwise _), r, e]
  have bg j (_ : j ∈ d) := (subbundle_perm_iff (g j)).2 b
  have σ0 : 0 < k * ht A / (1 - B.r) := by positivity
  rw [le_div_iff₀ a] at lo
  rw [div_lt_iff₀ a] at hi
  rw [← rJ] at small ⊢
  refine block_step (Bdl.finsetSup bg) η0 η2 (exp_pos _) σ0 γ0 γη γQ ?_ ?_ (rJ ▸ pow_pos E0 _) small ?_
    (ht_lower_bound_of_robust b i γ0 (by nlinarith only [γη, η0, η2]) σ0 (e ▸ kγ) (by rw [e, r]; field_simp) (fun X bX => ?_) rfl)
  · rw [hc]; linear_combination (1 + η / 4) / (1 - B.r) * lo
  · rw [hc]; linear_combination (1 + η / 4) / (1 - B.r) * hi.le + ht A / (1 - B.r) * (by linarith : 1 + η / 4 ≤ η * k / 4)
  · rw [ht_finsetSup_copies bg (i.set_pairwise _) (r := B.r) (by simp [r]) fun j _ => ht_perm _ b, rJ, e, ← pow_sub_one_mul k0.ne']
    field_simp
  · obtain l | l := le_total (dist X A) (1 / (n + 1))
    · exact le_add_of_le_of_nonneg (robust X bX l) (by positivity)
    · calc _ ≤ ht A := mul_le_of_le_one_left a.le (by linarith)
        _ ≤ ht A / (1 - B.r) := le_div_self a.le E0 (by linarith [h.r_pos])
        _ = 0 + (n + 1) * (ht A / (1 - B.r)) * (1 / (n + 1)) := by rw [zero_add]; field_simp
        _ ≤ ht X + γ ^ 2 * k * (ht A / (1 - B.r)) * dist X A := by gcongr; exact ht_nonneg bX
        _ = _ := by ring

end GaussianFoundations.RiemannRochFamily
