-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.HeightOfValue
import GaussianModel.Foundations.Limit.Basic

noncomputable section
namespace GaussianFoundations.Theta
open Finset Filter Topology MeasureTheory
open Ideles hiding Class
open scoped BigOperators Nat
variable {K : Type} [Field K] [NumberField K] {L L' : Lin} [World L] [World L'] [Reductions L] {C ε : ℝ}

theorem exists_sample {β : Type} {G : Adele K → β} (s : IsStep G) (e : 0 < ε) : ∃ (κ : Type) (_ : Fintype κ) (ω : κ → G '' cube K 1),
    ∀ (f : β → ℝ) B, (∀ b ∈ G '' cube K 1, |f b| ≤ B) → |𝔼 k, f (ω k) - ∫ z, f (G z) ∂law K| ≤ ε * B := by
  have := s.finite.fintype
  let w (b : G '' cube K 1) := (law K).real {z ∈ cube K 1 | G z = b}
  have I (f : β → ℝ) : ∫ z, f (G z) ∂law K = ∑ b, w b * f b := by
    have m : ∀ b : G '' cube K 1, MeasurableSet {z ∈ cube K 1 | G z = b} := by rintro ⟨_, z, m, rfl⟩; exact s.measurableSet z m
    simp only [w, ← smul_eq_mul, ← integral_indicator_const _ (m _)]
    rw [← integral_finsetSum _ fun b _ => (integrable_const _).indicator (m b)]
    refine integral_congr_ae (ae_mem_cube.mono fun z m => .symm <| (Fintype.sum_eq_single ⟨G z, z, m, rfl⟩ fun b n => ?_).trans (by simp [m]))
    exact Set.indicator_of_notMem (fun h => n (Subtype.ext h.2.symm)) _
  have one : ∑ b, w b = 1 := by simpa using (I 1).symm
  have t b := tendsto_nat_floor_mul_div_atTop (a := w b) measureReal_nonneg
  have := tendsto_finsetSum univ fun b _ => (((t b).div (tendsto_finsetSum univ fun b _ => t b) (by simp [one])).sub_const (w b)).abs
  obtain ⟨M, h, p⟩ := ((this.eventually_le_const (u := ε) (by simpa [one])).and (eventually_gt_atTop 0)).exists
  simp only [Pi.div_apply, ← sum_div, div_div_div_cancel_right₀ p.ne'] at h
  refine ⟨Σ b, Fin ⌊w b * M⌋₊, inferInstance, (·.1), fun f B l => ?_⟩
  have : 0 ≤ B := (abs_nonneg _).trans (l _ ⟨0, mem_of_mem_nhds (cube_mem_nhds one_pos), rfl⟩)
  simp only [I, Fintype.expect_eq_sum_div_card, Fintype.sum_sigma, sum_const, card_fin, nsmul_eq_mul, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
  grw [sum_div, ← sum_sub_distrib, abs_sum_le_sum_abs, ← h, sum_mul]
  exact sum_le_sum fun b _ => by grw [mul_div_right_comm, ← sub_mul, abs_mul, l b b.2]

theorem exists_mix {ι : Type} [Finite ι] {f : ι → Adele K → L.Sub Unit} (s : ∀ i, IsStep (f i)) (b : ∀ i z, Bdl (f i z)) (e : 0 < ε) :
    ∃ A : ι → L.Sub Unit, (∀ i, Bdl (A i) ∧ ht (A i) ≤ ∫ z, ht (f i z) ∂law K + ε) ∧
      ∀ V i j, |dist (red V (A i)) (red V (A j)) - meanDist V (f i) (f j)| ≤ ε := by
  obtain ⟨B, B1, l⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i =>
    (IsStep.pi s).finite.eventually_all.2 fun X _ => eventually_ge_atTop |ht (X i)|)).exists
  obtain ⟨κ, _, ω, h⟩ := exists_sample (IsStep.pi s) (ε := ε / B) (by positivity)
  replace h f l := (h f B l).trans (div_mul_cancel₀ _ (by positivity)).le
  have b i k : Bdl ((ω k).1 i) := by obtain ⟨z, -, e⟩ := (ω k).2; exact e ▸ b i z
  refine ⟨fun i => avg fun k => (ω k).1 i, fun i => ⟨bundle_avg (b i), ?_⟩, fun V i j => ?_⟩
  · linarith [ht_avg (b i), (abs_le.1 (h _ (l i))).2]
  · rw [dist_red_avg]
    exact h (fun X => dist (red V (X i)) (red V (X j))) fun X _ => by grw [abs_dist, (red V).dist_le, dist_le_one, B1]

variable {c : ℕ → ℝ}

variable (K) in
/-- `realIdele K (-Real.log (n ! / c n))`, as used in `Theta.inorm_shift`, `Theta.Fast.const`. -/
def shift (c : ℕ → ℝ) (n : ℕ) : Idele K := realIdele K (-Real.log (n ! / c n))

theorem inorm_shift {n} (p : 0 < c n) : inorm (shift K c n) = n ! / c n := by simp [shift, Real.exp_log (by positivity : 0 < n ! / c n)]

/-- Predicate for theta code used in `Theta.Fast.const`, `Theta.eventually_fast`. -/
def Fast (c : ℕ → ℝ) (Q : ℕ → Idele K → Prop) : Prop :=
  ∀ (x : ℕ → Idele K) r, Tendsto (fun n => inorm (x n)) atTop (𝓝 r) → ∀ᶠ n in atTop, Q n ! (x n * shift K c n)

theorem Fast.const {Q : ℕ → Idele K → Prop} (h : Fast c Q) (x) : ∀ᶠ n in atTop, Q n ! (x * shift K c n) := h (fun _ => x) _ tendsto_const_nhds

theorem eventually_fast {Q : ℕ → ℕ → Idele K → Prop} (h : ∀ i, ∃ g > 0, ∀ᶠ m in atTop, g ∣ m → ∀ᶠ x in fine K, Q i m x) :
    ∀ᶠ c in atTop, ∀ i, Fast c (Q i) := by
  choose b p H using fun n => eventually_fine.1 ((range n).eventually_all.2 fun i _ =>
    (eventually_imp_distrib_left (q := Q i n !) (f := fine K)).2 id)
  refine (eventually_ge_atTop fun n : ℕ => n * n ! / b n).mono fun c l i x r t => ?_
  obtain ⟨g, g0, h⟩ := h i
  filter_upwards [factorial_tendsto_atTop.eventually h, eventually_ge_atTop g, eventually_gt_atTop i,
    t.eventually_le_const (lt_add_one r), tendsto_natCast_atTop_atTop.eventually_ge_atTop (r + 1)] with n h gn lt u v
  have := p n
  have := g0.trans_le gn
  have c0 : 0 < c n := lt_of_lt_of_le (by positivity) (l n)
  refine H n _ ?_ i (mem_range.2 lt) (h (Nat.dvd_factorial g0 gn))
  grw [map_mul, inorm_shift c0, u, v, ← mul_div_assoc, div_le_comm₀ c0 (p n)]; exact l n

variable (K) in
theorem exists_nets : ∃ r : ℕ → Ideles.Class K → Idele K, (∀ n, (Set.range (r n)).Finite) ∧
    ∀ z, Tendsto (fun n => (r n z : Ideles.Class K)) atTop (𝓝 z) := by
  obtain ⟨e, d⟩ := TopologicalSpace.exists_dense_seq (flow K)
  refine ⟨fun n z => ((toFlow K).symm (SimpleFunc.nearestPt e n (toFlow K z))).out, fun n => ?_, fun z => ?_⟩
  · exact ((SimpleFunc.nearestPt e n).finite_range.image fun z => ((toFlow K).symm z).out).subset (Set.range_subset_iff.2 fun z => ⟨_, ⟨_, rfl⟩, rfl⟩)
  · simp only [QuotientGroup.out_eq']
    exact ((map_continuous (toFlow K).symm).tendsto' _ z rfl).comp (SimpleFunc.tendsto_nearestPt (d (toFlow K z)))

variable {𝓜 : LargeMatrices K L} [Lines 𝓜] (T : Test 𝓜) (B : Bubbles 𝓜 C)

/-- Predicate for theta code used in `Theta.Test.steady`, `Theta.Test.exists_stages`. -/
def Test.Steady (c : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ V ∈ 𝓝 (1 : Ideles.Class K), ↑(U K T.N) ⊆ V ∧
  Fast c fun m x => inorm x ≤ 1 ∧ ∀ x' : Idele K, ↑(x' / x) ∈ V → ∀ D, meanDist D (T.val m x') (T.val m x) ≤ ε

theorem Test.steady : ∀ᶠ c in atTop, T.Steady c := by
  choose V v u H using fun i : ℕ => T.exists_near (Nat.one_div_pos_of_nat (n := i))
  refine (eventually_fast (Q := fun i m x => inorm x ≤ 1 ∧ ∀ x' : Idele K, ↑(x' / x) ∈ V i → ∀ D,
    meanDist D (T.val m x') (T.val m x) ≤ 2 * (1 / (i + 1))) fun i => ⟨1, one_pos, ?_⟩).mono fun c h ε e => ?_
  · filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).eventually_le_const (Nat.one_div_pos_of_nat (n := i))] with m l _
    exact (tendsto_inorm.eventually_le_const one_pos).and ((H i).mono fun x H x' v D => meanDist_le fun z k => by linarith [(H x' v z k).1 m])
  obtain ⟨i, l⟩ := exists_nat_one_div_lt (half_pos e)
  exact ⟨V i, v i, u i, fun x r t => (h i x r t).mono fun n h => ⟨h.1, fun x' v D => by linarith [h.2 x' v D]⟩⟩

include B in
theorem Test.exists_stages (p : ∀ n, 0 < c n) (S : T.Steady c) : ∃ X : ℕ → Ideles.Class K → L.Sub Unit,
    (∀ z, ∀ᶠ n in atTop, Bdl (X n z) ∧ ht (X n z) / c n ≤ (C * radiusSize K + 2) * Real.exp (pos z)) ∧
    ∀ x x' : Idele K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ V,
      |dist (red V (X n x)) (red V (X n x')) - meanDist V (T.val n ! (x * shift K c n)) (T.val n ! (x' * shift K c n))| ≤ ε := by
  obtain ⟨r, fin, t⟩ := exists_nets K
  have low (n : ℕ) (x) : ∃ f : Adele K → L.Sub Unit, IsStep f ∧ (∀ z, Bdl (f z)) ∧ (inorm x ≤ 1 →
      (∀ z, dist (f z) (T.val n ! x z) ≤ C / n !) ∧ ∫ z, ht (f z) ∂law K ≤ (C * radiusSize K + 1) * (n ! / inorm x)) := by
    by_cases l : inorm x ≤ 1
    · simpa [l] using T.exists_low B n.factorial_pos l
    · exact ⟨_, T.isTest.isStep.comp fun _ => ⊥, by simp [l]⟩
  choose f s b low using low
  choose A h d using fun n => have := (fin n).to_subtype
    exists_mix (fun x : Set.range (r n) => s n (x * shift K c n)) (fun _ => b _ _) (ε := min 1 (c n) * (1 / (n + 1))) (by have := p n; positivity)
  have tiny := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have norm z : Tendsto (fun n => inorm (r n z)) atTop (𝓝 (Real.exp (-pos z))) := by
    simpa only [inorm_eq_exp] using! ((continuous_pos.tendsto z).comp (t z)).neg.rexp
  have le z := ((S 1 one_pos).choose_spec.2.2 _ _ (norm z)).mono fun _ => And.left
  refine ⟨fun n z => A n ⟨_, z, rfl⟩, fun z => ?_, fun x x' ε e => ?_⟩
  · filter_upwards [le z, ((((norm z).inv₀ (Real.exp_ne_zero _)).const_mul (C * radiusSize K + 1)).add tiny).eventually_le_const
      (u := (C * radiusSize K + 2) * Real.exp (pos z)) (by simp [Real.exp_neg, Real.exp_pos])] with n l u
    have := p n
    refine ⟨(h ..).1, le_trans ?_ u⟩
    grw [(h ..).2, (low n _ l).2, min_le_right, map_mul, inorm_shift this]; apply le_of_eq; field
  have near (x : Idele K) : ∀ᶠ n in atTop, ∀ V, meanDist V (f n (r n x * shift K c n)) (T.val n ! (x * shift K c n)) ≤ 2 * (ε / 5) := by
    obtain ⟨V, v, -, F⟩ := S (ε / 5) (by positivity)
    filter_upwards [le x, F.const x, (tendsto_div_nhds_one_iff.2 (t x)).eventually_mem v, factorial_tendsto_atTop.eventually
      ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (by positivity : 0 < ε / 5))] with n l F v k D
    grw [meanDist_triangle (s ..) (T.isStep_val n ! (r n x * shift K c n)) (T.isStep_val ..), meanDist_le fun z _ => (low n _ l).1 z,
      F.2 _ (by rwa [mul_div_mul_right_eq_div]), k, two_mul]
  filter_upwards [near x, near x', tiny.eventually_le_const (by positivity : 0 < ε / 5)] with n a a' l V
  refine ((abs_sub_le _ _ _).trans (add_le_add (d ..) (abs_meanDist_sub (s ..) (s ..) (T.isStep_val ..) (T.isStep_val ..)))).trans ?_
  grw [min_le_left]; linarith [a V, a' V]

/-- Conditions for theta code with fields including `ne_zero`, `level`, `uniform`, `bdl`. See `Theta.exists_theta`. -/
structure IsTheta (D : PrimeDivisors L' (Spot K)) (N : ℕ) (A : Ideles.Class K → L'.Sub Unit) : Prop where
  ne_zero : N ≠ 0
  level : ∀ u ∈ U K N, ∀ z, A (z * u) = A z
  uniform : ∀ ε > 0, ∀ᶠ u in 𝓝 1, ∀ z, dist (A (z * u)) (A z) ≤ ε
  bdl (z) : Bdl (A z)
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Real.exp (pos z)
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p in cofinite, ∀ z, ∀ j : ℕ,
    distAt ((h * Real.exp (pos z) * Real.log (pnorm p)) • D.div (some p)) (A (z * primeClass p ^ j)) (A z) ≤ C * h

include B in
theorem exists_theta [PrimeFacts K] [MarksSeparate 𝓜] {u : Ideles.Class K} (u0 : pos u = 0) (ne : u ≠ 1) : ∃ O ∈ 𝓝 u, ∀ᶠ c in atTop,
    ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L') (D : PrimeDivisors L' (Spot K)),
      (∀ n p, Λ.term n (D.div p) = c n • 𝓜.div p) → ∃ N A, IsTheta D N A ∧ ∀ v ∈ O, A v ≠ A 1 := by
  induction u using QuotientGroup.induction_on with | H u
  obtain ⟨T, a, a0, apart⟩ := exists_apart B (u := u) (by simp [inorm_eq_exp, u0]) ne
  obtain ⟨C', cong⟩ := T.congruent B
  choose P big cong using fun g : ℕ => cong (g + 1) g.succ_pos
  obtain ⟨O, o, -, near⟩ := T.exists_near (ε := a / 3) (by positivity)
  refine ⟨{v | v / u ∈ O}, (continuous_div_right' _).tendsto' _ _ (div_self' _) o, ?_⟩
  have F₁ := eventually_fast fun g => ⟨g + 1, g.succ_pos, (eventually_gt_atTop 0).mono (cong g)⟩
  have F₂ := eventually_fast (Q := fun _ m x => ∀ v : Idele K, ↑(v / u) ∈ O → a / 3 ≤ meanDist 0 (T.val m (v * x)) (T.val m x)) fun _ => by
    refine apart.imp fun g => .imp_right fun h => ?_
    filter_upwards [h, (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).eventually_le_const (by positivity : 0 < a / 3)] with m h l d
    have t : Tendsto (u * ·) (fine K) (fine K) := tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_inorm.const_mul (inorm u))
    filter_upwards [h d, t.eventually near] with x h near v o
    have := meanDist_le (V := 0) fun z k => (near (v * x) (by rwa [mul_div_mul_right_eq_div]) z k).1 m
    rw [meanDist_comm] at this
    linarith [meanDist_triangle (V := 0) (T.isStep_val m (u * x)) (T.isStep_val m (v * x)) (T.isStep_val m x)]
  filter_upwards [T.steady, F₁, F₂] with c S F₁ F₂ 𝒰 L' _ Λ D term
  obtain ⟨X, h, d⟩ := T.exists_stages B Λ.pos S
  choose A lim using fun z => Λ.exists_lim (.of_ht_le (Λ.le_atTop (h z)))
  replace h z := (lim z).ht_le (Λ.le_atTop (h z))
  have mean {x x' : Idele K} (V : ℕ → L.Div) {r} (t : Tendsto (fun n => dist (red (V n) (X n x)) (red (V n) (X n x'))) 𝒰 (𝓝 r)) :
      Tendsto (fun n => meanDist (V n) (T.val n ! (x * shift K c n)) (T.val n ! (x' * shift K c n))) 𝒰 (𝓝 r) :=
    t.congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => Λ.le_atTop ((d x x' ε e).mono fun n h => by simpa using! h (V n)))
  have mean₀ (x x' : Idele K) := mean (x := x) (x' := x') (r := dist (A x) (A x')) (fun _ => 0) (by simpa using (lim x).tendsto_dist (lim x'))
  have unif (ε) (e : 0 < ε) : ∃ V ∈ 𝓝 1, ↑(U K T.N) ⊆ V ∧ ∀ v ∈ V, ∀ z, dist (A (z * v)) (A z) ≤ ε := by
    obtain ⟨V, n, s, F⟩ := S ε e
    refine ⟨V, n, s, QuotientGroup.forall_mk.2 fun v m => QuotientGroup.forall_mk.2 fun x => le_of_tendsto (mean₀ (x * v) x) ?_⟩
    exact Λ.le_atTop ((F.const x).mono fun n h => h.2 _ (by rwa [mul_div_mul_right_eq_div, mul_div_cancel_left]) 0)
  refine ⟨T.N, A, ⟨T.isTest.ne_zero, fun v m z => eq_of_forall_dist_le fun ε e => ?_, fun ε e => ?_, fun z => (h z).1, ⟨_, fun z => (h z).2⟩,
    C', fun h h0 => ?_⟩, QuotientGroup.forall_mk.2 fun v o => dist_pos.1 ?_⟩
  · obtain ⟨V, -, s, H⟩ := unif ε e; exact H v (s m) z
  · obtain ⟨V, n, -, H⟩ := unif ε e; exact mem_of_superset n H
  · obtain ⟨g, l⟩ := exists_nat_one_div_lt h0
    refine mem_of_superset (big g) fun p m => QuotientGroup.forall_mk.2 fun x j => ?_
    have lp := log_pnorm_pos p
    have x0 := inorm_pos x
    refine le_of_tendsto (mean (x := x * primeIdele p ^ j) (x' := x) (fun n => (h * n ! / inorm (x * shift K c n) * Real.log (pnorm p)) • 𝓜.div (some p))
      (((lim _).tendsto_distAt (lim _) (by rw [map_smul, D.divisorDegree_div]; positivity)).congr fun n => ?_)) (Λ.le_atTop (((F₁ g).const x).mono fun n H => ?_))
    · have := inorm_pos (x * shift K c n)
      rw [← distAt_eq (.smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity)), map_smul, term, smul_smul]
      congr 2
      rw [map_mul, inorm_shift (Λ.pos n), inorm_eq_exp, Real.exp_neg]; field
    · rw [mul_right_comm x]; exact H p m j h (by simpa using l.le)
  · exact (by positivity : 0 < a / 3).trans_le (ge_of_tendsto (mean₀ v 1) (Λ.le_atTop (((F₂ 0).const 1).mono fun n H => by simpa using H v o)))

end GaussianFoundations.Theta
