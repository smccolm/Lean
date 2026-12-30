-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Volumes.Rank
import GaussianModel.Foundations.Cube.Volumes.ConvexDuality

noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix GaussianFoundations.Cost

variable {K A s ι κ : Type} [Field K] [Ring A] [DecidableEq s] [Fintype ι] [Fintype κ]

theorem eq_exp {φ : ℝ → ℝ} (h : Antitone φ) (H : ∀ (n : ℕ) e, 0 < n → n * φ (Real.log n + e) = φ e) (e : ℝ) :
    φ e = Real.exp (-e) * φ 0 := by
  have key (d e : ℝ) : Real.exp d * φ (d + e) ≤ φ e := by
    refine le_of_tendsto (((tendsto_nat_floor_mul_div_atTop (Real.exp_nonneg d)).comp
      tendsto_natCast_atTop_atTop).mul_const _) ?_
    filter_upwards [eventually_gt_atTop 0, (tendsto_nat_floor_mul_atTop _ (Real.exp_pos d)).eventually_gt_atTop 0]
      with q hq hp
    have := Real.log_le_log (Nat.cast_pos.2 hp) (Nat.floor_le (by positivity))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    have e1 := H q (e - Real.log q) hq
    rw [add_sub_cancel, ← H _ (e - _) hp] at e1
    rw [Function.comp_apply, div_mul_eq_mul_div, div_le_iff₀' (by positivity), e1]
    exact mul_le_mul_of_nonneg_left (h (by linarith)) (by positivity)
  refine le_antisymm ?_ (by simpa using key (-e) e)
  rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos e)]; simpa using key e 0

theorem _root_.GaussianFoundations.Cost.IsComplexityMeasure.mono' {O O' : Subring (Lam A s)} {c} (h : IsComplexityMeasure O O' c) : Mono O O' c :=
  ⟨h.left, h.right⟩

theorem exists_isRank {O O' : Subring (Lam A s)} {c : MatFun (Lam A s)} (h : IsComplexityMeasure O O' c) (H : Orders O O')
    (h1 : 1 ≤ c (1 : Matrix Unit Unit (Lam A s))) (m : Matrix ι κ (Lam A s)) :
    ∃ r, (IsRank O O' r ∧ r ≤ c) ∧ r m = c m := by
  let C := h.mono'.lift
  have add (a b) : C (a + b) ≤ C a + C b := by induction a; induction b; exact h.add ..
  have mono (a z) : C z ≤ C (a + z) := by
    induction a with | h a => induction z with | h z =>
    exact h.mono'.le (m' := fromBlocks a.m 0 0 z.m) .inr .inr fun _ _ => rfl
  have copies (n : ℕ) (hn : 0 < n) (a : Mx (Lam A s)) (z) :
      C (n • cls (shift A s (Real.log n) • a.m) + z) = C (cls a.m + z) := by
    induction z with | h z =>
    rw [show n • cls (shift A s (Real.log n) • a.m) = cls (blockDiagonal fun _ : Fin n => shift A s (Real.log n) • a.m) by
      simp [cls_sum]]
    exact h.copies n hn a.m z.m
  have smul (n : ℕ) (a) : C (n • a) = n * C a := by
    rcases n.eq_zero_or_pos with rfl | hn
    · have := h.smul (-Real.log 2) (0 : Matrix Empty Empty (Lam A s))
      rw [smul_zero, neg_neg, Real.exp_log two_pos] at this
      have : C 0 = 2 * C 0 := this
      simp; linarith
    induction a with | h a =>
    simpa [smul_smul, ← shift_add, C, h.smul, Real.exp_log (Nat.cast_pos.2 hn)] using
      copies n hn ⟨shift A s (-Real.log n) • a.m⟩ 0
  obtain ⟨R, hm, rule⟩ := exists_additive C add smul mono (cls m)
  have le (a) : R a ≤ C a := by simpa using rule a 0 (C a) fun z => by simpa [add_comm] using add a z
  have rule' (a b : Mx (Lam A s)) (H : ∀ z : Mx (Lam A s), c (fromBlocks a.m 0 0 z.m) ≤ c (fromBlocks b.m 0 0 z.m)) :
      R (cls a.m) ≤ R (cls b.m) := by
    simpa using rule (cls a.m) (cls b.m) 0 fun z => by induction z; rw [add_zero]; exact H _
  have M : Mono O O' fun _ _ _ _ m => R (cls m) := by
    classical
    refine ⟨fun f m hf => rule' ⟨f * m⟩ ⟨m⟩ fun z => ?_, fun m a ha => rule' ⟨m * a⟩ ⟨m⟩ fun z => ?_⟩
    · simpa [fromBlocks_multiply] using h.left (fromBlocks f 0 0 (1 : Matrix z.ι z.ι (Lam A s)))
        (fromBlocks m 0 0 z.m) (by simp [hf])
    · simpa [fromBlocks_multiply] using h.right (fromBlocks m 0 0 z.m)
        (fromBlocks a 0 0 (1 : Matrix z.κ z.κ (Lam A s))) (by simp [ha])
  refine ⟨_, ⟨⟨M, H, ?_, fun m => ?_, fun a b => R.map_add (cls a) (cls b), fun a x b => ?_, fun e m => ?_⟩,
    fun _ _ _ _ m => le (cls m)⟩, hm⟩
  · refine ((le _).trans h.one).antisymm ?_
    simpa using rule 0 (cls (1 : Matrix Unit Unit (Lam A s))) (-1) fun z => by
      induction z with | h z =>
      have a : 0 < C (cls z.m) → 1 + C (cls z.m) ≤ C (cls (1 : Matrix Unit Unit (Lam A s)) + cls z.m) := h.unit z.m
      have b := h1.trans (mono (cls z.m) (cls (1 : Matrix Unit Unit (Lam A s))))
      rw [add_comm] at b
      rw [zero_add]; by_contra!; linarith [a (by linarith)]
  · simpa using rule 0 (cls m) 0 (by simpa using mono _)
  · rw [← map_add]
    refine rule' ⟨fromBlocks a 0 0 b⟩ ⟨fromBlocks a x 0 b⟩ fun z => ?_
    convert h.tri a (fromCols x (0 : Matrix _ z.κ _)) (fromBlocks b 0 0 z.m) using 1 <;>
      exact h.mono'.eq (.sumAssoc ..) (.sumAssoc ..) (by simp)
  · refine (eq_exp (φ := fun e => R (cls (shift A s e • m))) (fun a b l => M.le_of_cols fun k =>
      ⟨k, _, H.shift (sub_nonneg.2 l), fun i => ?_⟩) (fun n e hn => ?_) e).trans (by simp)
    · rw [shift_comm]; simp [← mul_assoc, ← shift_add]
    · have := copies n hn ⟨shift A s e • m⟩
      rw [shift_add, mul_smul, ← nsmul_eq_mul, ← map_nsmul]
      exact le_antisymm (by simpa only [add_zero] using rule _ _ 0 fun z => ((this z).trans (add_zero _).symm).le)
        (by simpa only [add_zero] using rule _ _ 0 fun z => ((this z).symm.trans (add_zero _).symm).le)

variable [Fintype s] (𝒞 : ComplexityMeasureFamily K) (Φ : Coeffs K A)

variable (s) in
/-- Construction for maximum of ranks used in `Cube.CubeVolumes.convex_ranks`, `Cube.CubeVolumes.Scales.gates_le`. -/
def ranks (j : ℕ) (v : AbsoluteValue K ℝ) (ε : ℝ) : Set (MatFun (Lam A s)) :=
  {r | IsRank (Φ.int s v ε) (Φ.intLoc s v ε) r ∧ r ≤ 𝒞.cost Φ s j v ε}

variable (s) in
/-- `ranks s 𝒞 Φ j (zero K) 1`, as used in `Cube.CubeVolumes.exists_rank₀`, `Cube.CubeVolumes.Δ_le`. -/
abbrev ranks₀ (j : ℕ) := ranks s 𝒞 Φ j (zero K) 1

@[simp] theorem combo_apply {Λ : Type} (a b : ℝ) (x y : MatFun Λ) (m : Matrix ι κ Λ) :
    (a • x + b • y) m = a * x m + b * y m := rfl

theorem convex_ranks (j v ε) : Convex ℝ (ranks s 𝒞 Φ j v ε) := by
  rintro x ⟨h, l⟩ y ⟨h', l'⟩ a b ha hb e
  refine ⟨⟨⟨fun f m H => ?_, fun m f H => ?_⟩, h.orders, ?_, fun m => ?_, fun m n => ?_, fun m z n => ?_, fun e m => ?_⟩,
    fun ι κ _ _ m => ?_⟩ <;> simp only [combo_apply]
  · grw [h.left f m H, h'.left f m H]
  · grw [h.right m f H, h'.right m f H]
  · simpa [h.one, h'.one]
  · have := h.nonneg m; have := h'.nonneg m; positivity
  · rw [h.add, h'.add]; ring
  · grw [← h.tri m z n, ← h'.tri m z n]; linarith
  · rw [h.smul, h'.smul]; ring
  · grw [l ι κ _ _ m, l' ι κ _ _ m, ← add_mul, e, one_mul]

theorem isComplexityMeasure_zero_place_for_cost (j) : IsComplexityMeasure (Φ.int s (zero K) 1) (Φ.intLoc s (zero K) 1) (𝒞.cost Φ s j (zero K) 1) :=
  𝒞.isComplexityMeasure₂Cost _ _ _ _ _ (bounded_zero Φ) one_pos

theorem cost_one_le_maxRank_one (j) : 1 ≤ 𝒞.cost Φ s j (zero K) 1 (1 : Matrix Unit Unit (Lam A s)) := by
  obtain ⟨L, n, γ, h⟩ := 𝒞.lower Φ
  have c := isComplexityMeasure_zero_place_for_cost (s := Fin L) 𝒞 Φ 0
  have c' := (isComplexityMeasure_zero_place_for_cost (s := s) 𝒞 Φ j).mono'
  have h1 := (c.unit _ (one_pos.trans h)).trans (c.add _ _)
  refine (le_of_add_le_add_right h1).trans <| le_trans ?_ <|
    (𝒞.same Φ Φ 0 j (∅ : Finset (Fin L)) (∅ : Finset s) (fun _ : Unit => 0) rfl rfl (by simp)).trans ?_
  · exact c.mono'.le (fun _ => ((), ())) (fun _ => (false, ())) (by simp [mergeRow])
  · exact c'.le (fun _ => ()) (fun _ => ()) (by simp [mergeRow, blockDiagonal_apply])

theorem cost_one_le_constant {P : Type} [Fintype P] {v : P → AbsoluteValue K ℝ} (hv : Φ.Covers v) (j p) {ε : ℝ}
    (hε : 0 < ε) : 1 ≤ 𝒞.cost Φ s j (v p) ε (1 : Matrix Unit Unit (Lam A s)) :=
  (eq_of_mean (fun p => (𝒞.isComplexityMeasure₂Cost Φ s j (v p) ε (hv.bounded p) hε).one)
    (le_trans (by gcongr; exact cost_one_le_maxRank_one ..) (𝒞.product Φ s j v ε _ hv hε)) p).ge

theorem exists_rank₀ (j) (m : Matrix ι κ (Lam A s)) : ∃ r ∈ ranks₀ s 𝒞 Φ j, r m = 𝒞.cost Φ s j (zero K) 1 m :=
  exists_isRank (isComplexityMeasure_zero_place_for_cost ..) (orders (bounded_zero Φ) one_pos) (cost_one_le_maxRank_one ..) m

/-- `(2 ^ j)⁻¹`, as used in `Cube.CubeVolumes.τ_pos`, `Cube.CubeVolumes.τ_le`. -/
def τ (j : ℕ) : ℝ := (2 ^ j)⁻¹

theorem τ_pos (j) : 0 < τ j := by unfold τ; positivity

/-- Predicate for maximum of ranks used in `Cube.CubeVolumes.exists_tails`, `Cube.CubeVolumes.zoom_tail`. -/
def Tails (C : ℝ) : Prop := 0 ≤ C ∧ ∀ {A s : Type} [Ring A] [Fintype s] [DecidableEq s] (Φ : Coeffs K A) (j) (x : s) (a : ℝ),
  0 ≤ a → 𝒞.cost Φ s j (zero K) 1 (mergeRow A {x} (τ j * a)) ≤ 1 + C * Real.exp (-a) * τ j

theorem exists_tails : ∃ C, Tails 𝒞 C := by
  obtain ⟨C, h⟩ := 𝒞.upper
  refine ⟨|C|, abs_nonneg C, fun {A s} _ _ _ Φ j x a ha => ?_⟩
  have := 𝒞.same Φ Φ j j {x} {()} (fun _ : Unit => τ j * a) rfl rfl (by simp)
  rw [← (isComplexityMeasure_zero_place_for_cost 𝒞 Φ j).mono'.lift_cls, ← (isComplexityMeasure_zero_place_for_cost 𝒞 Φ j).mono'.lift_cls] at this
  simp only [cls_sum, Fintype.sum_unique, Mono.lift_cls] at this
  grw [this, h Φ j _ (mul_nonneg (τ_pos j).le ha)]
  rw [τ, mul_inv_cancel_left₀ (by positivity), div_eq_mul_inv, mul_right_comm]
  gcongr; exact le_abs_self C

end GaussianFoundations.Cube.CubeVolumes
