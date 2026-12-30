-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.CodesAnyClasses

noncomputable section
namespace GaussianFoundations.Cat
open Filter Topology Probe
variable {Z : Flow} {L L' : Lin} [World L] [World L'] {S : Set Site} {A : Z → L.Sub Unit}

/-- Structure for finite offset test objects with fields including `depth`, `depth_pos`, `offsets`, `bounded`. See `Cat.FiniteOffsetProbes.rich`. -/
structure FiniteOffsetProbes (S : Set Site) (A : Z → L.Sub Unit) where
  /-- Field of `FiniteOffsetProbes` used by `Cat.FiniteOffsetProbes.kernels`, `Cat.Solved.kernels`. -/
  depth : ℝ → ℝ
  depth_pos {ε} : 0 < ε → 0 < depth ε
  /-- Field of `FiniteOffsetProbes` with values in `ℕ → Finset Z`. -/
  offsets : ℕ → Finset Z
  bounded (m) : ∀ σ ∈ offsets m, Z.pos σ ∈ Set.Icc (-1) 1
  /-- Field of `FiniteOffsetProbes` with values in `(ℤ × ℕ) × Z → L.Div`. -/
  part : (ℤ × ℕ) × Z → L.Div
  nonneg (q) : 0 ≤ part q
  inf : Pairwise fun q q' => part q ⊓ part q' = 0
  total (i) : ∑ σ ∈ offsets i.2, ddeg (part (i, σ)) = 1
  /-- Field of `FiniteOffsetProbes` used by `Cat.FiniteOffsetProbes.rich`, `Cat.FiniteOffsetProbes.exists_divisors`. -/
  Y : ℤ × ℕ → Z → L.Sub Unit
  neutral (i z) : Neutral (Y i z)
  on (i z) : On S (Y i z)
  rk_eq (i z z') : rk (Y i z) = rk (A z')
  far : ∃ c > 0, ∀ i z z', c ≤ dist (A z) (Y i z')
  congruent {ε q} : 0 < ε → 0 < ddeg (part q) → ∀ z, distAt ((depth ε * Z.exp z) • part q) (A z) (Y q.1 (z * q.2)) ≤ ε + 1 / (q.1.2 + 1)

namespace FiniteOffsetProbes
variable (M : FiniteOffsetProbes S A)

theorem exists_divisors {ε : ℝ} (e : 0 < ε) : ∃ c > 0, ∃ (V : ℤ → L.Div) (m : ℕ) (σ : ℤ → Z), Pairwise (fun i j => V i ⊓ V j = 0) ∧
    ∀ i, 0 ≤ V i ∧ c ≤ ddeg (V i) ∧ ∀ z, distAt (Z.exp z • V i) (A z) (M.Y (i, m) (z * σ i)) ≤ ε := by
  obtain ⟨m, l⟩ := exists_nat_one_div_lt (half_pos e)
  have d := M.depth_pos (half_pos e)
  have ne : (M.offsets m).Nonempty := Finset.nonempty_of_sum_ne_zero ((M.total (0, m)).trans_ne one_ne_zero)
  choose σ _ heavy using fun i => Finset.exists_le_of_sum_le ne (f := fun _ => ((M.offsets m).card : ℝ)⁻¹)
    (le_trans (by simp [ne.card_ne_zero]) (M.total (i, m)).ge)
  refine ⟨M.depth (ε / 2) * ((M.offsets m).card : ℝ)⁻¹, by positivity, fun i => M.depth (ε / 2) • M.part ((i, m), σ i), m, σ,
    fun i j n => smul_inf_smul d.le d.le (M.inf (by simp [n])), fun i => ⟨smul_nonneg d.le (M.nonneg _), by simpa [d] using heavy i, fun z => ?_⟩⟩
  rw [smul_smul, mul_comm]
  exact (M.congruent (half_pos e) (lt_of_lt_of_le (by positivity) (heavy i)) z).trans (by linarith)

include M

theorem congruences : Congruences S A := fun _ e =>
  have ⟨c, p, V, m, σ, d, h⟩ := M.exists_divisors e
  ⟨c, p, fun _ => ⟨(V ·.1), fun i z => M.Y (i.1, m) (z * σ i.1), fun i j n => d (by simpa [Fin.val_inj]),
    fun _ => ⟨(h _).1, (h _).2.1, fun z => ⟨M.neutral .., M.on .., M.rk_eq .., (h _).2.2 z⟩⟩⟩⟩

theorem le_ht : ∃ a > 0, ∀ z X, Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X := by
  obtain ⟨a, a0, far⟩ := M.far
  obtain ⟨c, c0, V, m, σ, -, h⟩ := M.exists_divisors (ε := a / 4) (by positivity)
  obtain ⟨p, l, h⟩ := h 0
  refine ⟨min (a / 4) (c * a / 8), by positivity, fun z X b d => ?_⟩
  have z0 := Z.exp_pos z
  have v := smul_nonneg z0.le p
  have n := M.neutral (0, m) (z * σ 0)
  have far := (far (0, m) z (z * σ 0)).trans (dist_triangle_left _ _ X)
  have low := loss_le v b n.1
  grw [loss, n.2, lenDist_triangle v X (A z), lenDist_le v X, lenDist, h z] at low
  · have : Z.exp z * c ≤ ddeg (Z.exp z • V 0) := by simpa [z0]
    grw [min_le_right]; nlinarith [divisor_degree_nonneg v, d.trans_le (min_le_left ..)]
  · exact divisor_degree_nonneg v

theorem linear (s : S.Countable) (o : ∀ z, On S (A z)) (b : ∀ z, Bdl (A z)) (u : UniformContinuous A) (h : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z) :
    RiemannRochFamily.Family.Linear ⟨L, A⟩ := by
  have r z := (M.rk_eq 0 1 z).symm.trans (M.rk_eq 0 1 1)
  have r1 : rk (A 1) < 1 := not_le.1 fun l => by
    obtain ⟨a, p, H⟩ := M.le_ht
    exact p.not_ge (by simpa using H 1 ⊤ Bdl.top (by rwa [eq_of_le_of_rk_le (a := A 1) le_top (by simpa), dist_self]))
  refine ⟨b, r, u, h, M.le_ht, S, s, o, fun δ d => ?_⟩
  obtain ⟨C, -, H⟩ := M.congruences.exists_neutral o b h.choose_spec r r1 d
  exact ⟨C, fun s g z ξ R hg hξ hR hz => (H s g z ξ R hg hξ hR hz).imp fun _ h => ⟨h.1, h.2.2⟩⟩

/-- Construction for finite offset test objects used in `Cat.FiniteOffsetProbes.rich`. -/
def bounds (b : Shape Z) (C : ℝ) : Bounds Z := ⟨b, C, _, Z.isCompact_setOf_pos_mem_Icc (-1) 1, M.depth, M.depth_pos⟩

theorem rich {b : Shape Z} {C} (f : b.Fits C A) (f' : ∀ i, b.Fits 0 (M.Y i)) {𝒰} {ξ : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun n => (ξ n).exp) L')
    {A' : Z → L'.Sub Unit} (t : ∀ z, Λ.To (fun n => A (z * Z.real (ξ n))) (A' z)) : Rich (M.bounds b C) Λ.constants.toClass A' := by
  let J i : Window L (M.bounds b C).offsets := .finite (M.offsets i.2) (σ := id) (fun σ => M.nonneg (i, σ)) (fun _ _ n => M.inf (by simpa))
    (M.bounded _) (M.total i)
  choose p hY hJ using fun x : ℝ => Probe.exists_limit Λ (b := M.bounds b C) (A := fun n z => A (z * Z.real (ξ n))) t
    (Y := fun n z => M.Y (⌊x * n⌋, n) (z * Z.real (ξ n))) (fun n => by simpa using! (f' _).translate₀ _) tendsto_const_nhds
    (fun n => J (⌊x * n⌋, n)) fun ε e z η l => by
      filter_upwards [Λ.le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (sub_pos.2 l))] with n (l : _ ≤ _)
      have d := (mul_pos (M.depth_pos e) (Z.exp_pos (z * Z.real (ξ n)))).le
      rw [mul_assoc, ← Z.exp_real, ← Z.exp_mul]
      refine Window.finite_crosses _ _ _ _ _ d ((Finset.sum_le_sum fun σ _ => ?_).trans
        ((Finset.sum_mul ..).symm.trans ((congrArg (· * _) (M.total (⌊x * n⌋, n))).trans (one_mul _))).le)
      rw [lenDist, map_smul, smul_eq_mul, mul_comm _ (ddeg _), mul_assoc (ddeg _)]
      obtain h | h := (divisor_degree_nonneg (M.nonneg ((⌊x * n⌋, n), σ))).eq_or_lt
      · simp [← h]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ d) h.le
      simpa only [id, mul_assoc, Z.real_comm] using (M.congruent e h (z * Z.real (ξ n))).trans (le_sub_iff_add_le'.1 l)
  refine ⟨b.fits_limit Λ (A := fun n z => A (z * Z.real (ξ n))) (fun n => by simpa using! f.translate (Z.real (ξ n))) t, p,
    fun x z => ⟨_, hY x z, fun _ => M.neutral ..⟩, Window.separate_limit Λ hJ fun x y e => ?_⟩
  filter_upwards [Λ.le_atTop ((tendsto_natCast_atTop_atTop.const_mul_atTop (abs_sub_pos.2 e)).eventually_ge_atTop 1)] with n (l : _ ≤ _)
  have e i : (J i).part .univ = _ := Window.finite_univ ..
  rw [e, e, sum_inf_sum (fun _ => M.nonneg _) (fun _ => M.nonneg _) fun _ _ _ _ => M.inf fun e => l.not_gt ?_, map_zero]
  simpa [← sub_mul] using Int.abs_sub_lt_one_of_floor_eq_floor (congrArg (·.1.1) e)

end FiniteOffsetProbes
end GaussianFoundations.Cat
