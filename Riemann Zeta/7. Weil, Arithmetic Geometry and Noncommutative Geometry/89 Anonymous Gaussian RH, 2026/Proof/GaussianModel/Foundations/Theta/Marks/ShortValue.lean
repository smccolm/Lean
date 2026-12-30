-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.TestFunctions
import GaussianModel.Foundations.Hecke.Defs

noncomputable section
namespace GaussianFoundations.Theta.Marks
open Finset Filter Topology MeasureTheory
open Ideles hiding Class
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} (X : Line 𝓜) {a b : K} {C : ℝ}

/-- `X.restrict (X.mark · ≠ ⊤)`, as used in `Theta.Marks.mem_marked`, `Theta.Marks.marked_mark`. -/
def marked : Line 𝓜 := X.restrict (X.mark · ≠ ⊤)

/-- `#(marked X).pts / #X.pts`, as used in `Theta.Marks.exists_part`, `Theta.Marks.separate`. -/
def part : ℝ := #(marked X).pts / #X.pts

/-- Predicate for short value used in `Theta.Marks.exists_short`, `Theta.Marks.separate`. -/
def Short (m : ℕ) (s γ : ℝ) : Prop := ∃ D ≤ m * #(marked X).pts, rk (X.sections m D) + γ * m * #(marked X).pts ≤ D * s

variable {X} in
theorem mem_marked : b ∈ (marked X).pts ↔ X.mark b ≠ ⊤ := by simpa [marked] using not_imp_comm.1 X.mark_eq_top
theorem marked_subset : (marked X).pts ⊆ X.pts := fun _ => by simp +contextual [marked]
@[simp] theorem marked_mark : (marked X).mark b = X.mark b := by simp +contextual [marked]
theorem card_marked : #(marked X).pts = #X.pts - #X.unmarkedPoints := by
  rw [← card_sdiff_of_subset X.unmarkedPoints_subset]; congr 1; ext; simp +contextual [marked]

theorem mark_ne_top {T : Test 𝓜} {x z} : (T.line x z).mark a ≠ ⊤ ↔ a ∈ Ideles.box x z ∧ ‖arch (site x z a)‖ ≤ 2⁻¹ := by simp [T.eq_top]

variable (𝓜) in
theorem exists_part : ∃ μ > 0, ∀ δ > 0, ∀ᶠ x in fine K, ∀ (T : Test 𝓜) z, |part (T.line x z) - μ| < δ := by
  refine ⟨(law K).real {z | ‖arch z - 0‖ ≤ 2⁻¹}, ?_, fun δ p =>
    ((IsTest.ball one_ne_zero 0 (ρ := 2⁻¹) (by simp)).proportion_near (fun p => p) p).mono fun x h T z => ?_⟩
  · have p {s} (n : s ∈ 𝓝 0) (l : s ⊆ cube K 1) : 0 < volume.real s :=
      ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n).ne' (measure_ne_top_of_subset l isCompact_cube.measure_ne_top)
    rw [law_real]
    exact div_pos (p (inter_mem (cube_mem_nhds one_pos) (mem_of_superset (cube_mem_nhds (r := 2⁻¹) (by simp)) fun z h => by simpa using h.1))
      Set.inter_subset_left) (p (cube_mem_nhds one_pos) le_rfl)
  · rw [part, Test.line_pts]; convert h z using 6; ext; rw [mem_marked, mark_ne_top]; simp

theorem rk_sections_le [Lines 𝓜] {m D : ℕ} (l : D ≤ m) (a b) : rk (X.sections m D) ≤ D * rk (X.mark a ⊓ X.mark b) := by
  obtain ⟨o, h⟩ := Infinite.exists_notMem_finset X.pts
  rw [← Lines.sum_rk_step X m D (X.mark_eq_top h)]
  refine (sum_le_card_nsmul _ _ _ fun j k => rk_mono (le_inf (Lines.step_le_mark X o a ?_) (Lines.step_le_mark X o b ?_))).trans (by simp) <;>
    exact (mem_range.1 k).trans_le l

variable [PrimeFacts K]

variable (𝓜) in
theorem exists_bubbles : ∃ k > 0, ∀ h > (0 : ℝ), ∀ᶠ x in fine K, ∀ (T : Test 𝓜) z, let X := marked (T.line x z)
    ∃ ρ r p θ, IsRadius X.pts ρ r ∧ (∀ a ∈ X.pts, #(X.bubble p θ a).pts ≤ k) ∧ ∀ m : ℕ, 1 ≤ h * m * 2 → X.Bubbling ρ p θ m 2 h := by
  obtain ⟨t, pt, lt⟩ := exists_between (a₁ := 0) (a₂ := volume.real (interior (cube K 2⁻¹))) (ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds _ (interior_mem_nhds.2 (cube_mem_nhds (by simp)))).ne'
    (measure_ne_top_of_subset interior_subset isCompact_cube.measure_ne_top))
  obtain ⟨d, pd, H⟩ := eventually_fine.1 ((lt_sites isCompact_cube le_rfl lt).and ((card_box_bounds K).and
    ((tendsto_inorm.eventually_le_const pt).and (tendsto_inorm.eventually_le_const one_pos))))
  obtain ⟨A, pA, S, ρ, hρ⟩ := exists_radii K
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * volume.real (cube K 1) / (d / 2))
  refine ⟨k + 1, by simp, fun h ph => ?_⟩
  have big : Tendsto (fun x => (inorm x)⁻¹ * (d / 2)) (fine K) atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_inorm, .of_forall inorm_pos⟩)).atTop_mul_const (by positivity)
  filter_upwards [big.eventually (PrimeFacts.exists_prime (K := K) 2 one_lt_two), S.eventually_all.2 fun v _ => big.eventually_ge_atTop (pnorm v),
    big.eventually_ge_atTop (Real.exp (A / (d / 2) / (h ^ 2 * 2))), tendsto_inorm.eventually_le_const one_pos] with x ⟨⟨v, _⟩, lo, hi⟩ out log one T z X
  obtain ⟨y, rfl⟩ := mul_right_surjective (primeIdele v ^ 1) x
  dsimp only at *
  have e : inorm (y * primeIdele v ^ 1) * pnorm v = inorm y := by simp [(pnorm_pos v).ne']
  replace out : v ∉ S := fun m => (out v m).not_gt lo
  replace log := (Real.le_log_iff_exp_le (pnorm_pos v)).2 (log.trans lo.le)
  rw [inv_mul_lt_iff₀ (inorm_pos _), e] at lo; rw [mul_left_comm, le_inv_mul_iff₀ (inorm_pos _), e] at hi
  obtain ⟨two, few, small, one'⟩ := H y (by linarith)
  obtain ⟨rad, val, same⟩ := hρ y one'
  have mem {a} (m : a ∈ X.pts) b : b ∈ (X.bubble v (ord v y) a).pts ↔ site y (site (y * primeIdele v ^ 1) z a) (b - a) ∈ cube K 2⁻¹ := by
    have i := mem_bubble (b := b - a) (mark_ne_top.1 (mem_marked.1 m)).1
    have e : arch (site (y * primeIdele v ^ 1) z b) = arch (site y (site (y * primeIdele v ^ 1) z a) (b - a)) := by simp [site]; ring
    rw [add_sub_cancel] at i
    simp only [Line.bubble, Line.restrict_pts, mem_filter]
    rw [mem_marked, mark_ne_top, and_right_comm, ← i, e, Ideles.mem_box]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨cube_mono (by norm_num) h, h.1⟩⟩
  have sub {a} (m : a ∈ X.pts) b k := Ideles.mem_box.2 (cube_mono (by norm_num) ((mem m b).1 k))
  refine ⟨_, _, v, ord v y, fun a i b j => (hρ _ one).1 z a (marked_subset _ i) b (marked_subset _ j), fun a m => ?_, fun m l =>
    ⟨two_pos, ph, l, (same v out 1).trans_le (val v), fun a m => ?_, fun a m => ⟨ρ y, (same v out 1).symm, fun b i c j n => ?_⟩⟩⟩
  · refine (card_le_card_of_injOn (· - a) (sub m) sub_left_injective.injOn).trans (Nat.le_succ_of_le (Nat.cast_le.1 (le_trans ?_ hk)))
    exact (le_div_iff₀' (by positivity)).2 (le_trans (mul_le_mul_of_nonneg_right lo.le (Nat.cast_nonneg _)) (few _).2)
  · have := Nat.one_lt_cast.1 ((lt_mul_iff_one_lt_right (inorm_pos y)).1 (small.trans_lt (two (site (y * primeIdele v ^ 1) z a))))
    obtain ⟨b, i, c, j, n⟩ := (Set.one_lt_ncard (finite_sites isCompact_cube ..)).1 this
    exact_mod_cast one_lt_card.2 ⟨b + a, (mem m _).2 (by rwa [add_sub_cancel_right]), c + a, (mem m _).2 (by rwa [add_sub_cancel_right]), by simpa⟩
  · have := rad _ _ (sub m b i) _ (sub m c j) (by simpa)
    rw [sub_sub_sub_cancel_right] at this
    refine ⟨this.1, fun w => (this.2 w).trans ?_⟩
    gcongr; exact le_trans (by gcongr) ((div_le_iff₀' (by positivity)).1 log)

theorem exists_short [Lines 𝓜] (B : Bubbles 𝓜 C) {c : ℝ} (pc : 0 < c) : ∃ γ > 0, ∃ m₀, ∀ᶠ x in fine K, ∀ (T : Test 𝓜) z s, let X := T.line x z
    (∀ a b, X.mark a ≠ ⊤ → X.mark b ≠ ⊤ → a ≠ b → rk (X.mark a ⊓ X.mark b) ≤ s - c) → ∀ m ≥ m₀, Short X m s γ := by
  obtain ⟨k, pk, H⟩ := exists_bubbles 𝓜
  have := B.one_le
  obtain ⟨h, ph, e⟩ : ∃ h > 0, c = 4 * k * (C * h) := ⟨c / (4 * k * C), by positivity, by field_simp⟩
  obtain ⟨m₀, big⟩ := exists_nat_ge h⁻¹
  refine ⟨C * h, by positivity, k + m₀, (H h ph).mono fun x H T z s => ?_⟩
  intro X far m l
  obtain ⟨ρ, r, p, θ, rad, few, bub⟩ := H T z
  replace bub := bub m (by linarith [(inv_le_iff_one_le_mul₀ ph).1 (big.trans (Nat.cast_le.2 (le_of_add_le_right l)))])
  refine ⟨m / k * #(marked X).pts, by gcongr; apply Nat.div_le_self, ?_⟩
  have main := (B.rk_le _ rad bub (m.div_le_self k)).trans (sum_le_card_nsmul _ _ ((m / k : ℕ) * (s - c) + C * h * m) fun a i => by
    have two := bub.le_card a i
    obtain ⟨b, hb, b', hb', n⟩ := one_lt_card.1 (Nat.ofNat_le_cast.1 two)
    rw [add_le_add_iff_right, div_le_iff₀ (by linarith)]
    refine (rk_sections_le _ ((Nat.mul_le_mul_left _ (few a i)).trans (m.div_mul_le_self k)) b b').trans ?_
    rw [Nat.cast_mul, mul_right_comm]; gcongr
    simp only [Line.bubble, Line.restrict_pts, mem_filter, mem_marked] at hb hb'
    simpa only [Line.bubble, Line.restrict_mark, hb.2, hb'.2, ↓reduceIte, marked_mark] using far b b' hb.1 hb'.1 n)
  rw [Lines.rk_sections_affine X (marked X) (a := 0) _ _ one_ne_zero (by simp), nsmul_eq_mul] at main
  have : C * h * m * #(marked X).pts ≤ C * h * (2 * k * (m / k) : ℕ) * #(marked X).pts := by
    gcongr; nlinarith [m.div_add_mod k, m.mod_lt pk, Nat.div_pos (le_of_add_le_left l) pk]
  subst e; push_cast at this ⊢; linarith

end GaussianFoundations.Theta.Marks
