-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Curve.Translation
import GaussianModel.Foundations.Places.Values
import GaussianModel.Foundations.Sheaves.Reduction.Main
import GaussianModel.Foundations.Sheaves.Reduction.Basic
import GaussianModel.Foundations.Sheaves.Reduction.Primes

noncomputable section
namespace GaussianFoundations.Orbits
open Lin.Sub Filter Topology MeasureTheory Places
variable {Z : Flow} {π : Primes Z} {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {d : PrimeDivisors L π.P} {B : Z → L.Sub ι} {ε δ : ℝ}

/-- Conditions for congruence with fields `bdl`, `ht_le`, `congruent`. See `Orbits.Lipschitz.tr`. -/
structure Lipschitz (d : PrimeDivisors L π.P) (B : Z → L.Sub ι) : Prop where
  bdl (z) : Bdl (B z)
  ht_le : ∃ C, ∀ z, ht (B z) ≤ C * Z.exp z
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p in cofinite, ∀ z, ∀ j ≥ (1 : ℕ),
    distAt ((h * Z.exp z * Z.pos (π.cls p)) • d.div p) (B (z * π.cls p ^ j)) (B z) ≤ C * h

theorem _root_.GaussianFoundations.Code.Lipschitz.family {c : Code L π} (h : c.Lipschitz) : Orbits.Lipschitz c.toPrimeDivisors c.A := ⟨c.bdl, c.ht_le, h⟩

theorem posDiv_depth (d : PrimeDivisors L π.P) {h : ℝ} (pos : 0 < h) (z p) : PosDiv ((h * Z.exp z * Z.pos (π.cls p)) • d.div p) :=
  Reduction.posDiv_prime d p (mul_pos (mul_pos pos (Z.exp_pos z)) (π.pos_pos p))

theorem Lipschitz.small (l : Lipschitz d B) {h : ℝ} (pos : 0 < h) (ε₀ : 0 < ε) :
    ∀ᶠ p in cofinite, ∀ z, ht (B z) ≤ ddeg ((h * Z.exp z * Z.pos (π.cls p)) • d.div p) * ε := by
  obtain ⟨C, b⟩ := l.ht_le
  filter_upwards [(π.tendsto_pos.const_mul_atTop (mul_pos pos ε₀)).eventually_ge_atTop C] with p k z
  rw [map_smul, d.divisorDegree_div, smul_eq_mul]
  linarith [b z, mul_le_mul_of_nonneg_right k (Z.exp_pos z).le]

variable [Sheaves L]

namespace Lipschitz

theorem const {X : L.Sub ι} (n : Neutral X) : Lipschitz d fun _ => X :=
  ⟨fun _ => n.1, ⟨0, by simp [n.2]⟩, 0, fun h pos => .of_forall fun p z _ _ => by simp [distAt_self (posDiv_depth d pos z p)]⟩

variable (l : Lipschitz d B)
include l

omit [Sheaves L] in
theorem perm (g) : Lipschitz d fun z => perm g (B z) :=
  ⟨fun z => Invariant.bdl_perm g (l.bdl z), by simpa only [Invariant.ht_perm g (l.bdl _)] using l.ht_le, by simpa only [distAt_perm] using l.congruent⟩

theorem prod {B' : Z → L.Sub κ} (l' : Lipschitz d B') : Lipschitz d fun z => (B z).prod (B' z) := by
  obtain ⟨b, ⟨C, t⟩, D, c⟩ := l
  obtain ⟨b', ⟨C', t'⟩, D', c'⟩ := l'
  refine ⟨fun z => Bdl.prod (b z) (b' z), ⟨C + C', fun z => by linarith [ht_prod (b z) (b' z), t z, t' z]⟩, D + D', fun h pos => ?_⟩
  filter_upwards [c h pos, c' h pos] with p c c' z j k
  rw [distAt_prod (posDiv_depth d pos z p)]; linarith [c z j k, c' z j k]

theorem step {B' : Z → L.Sub κ} (b : ∀ z, Bdl (B' z)) (t : ∀ z, ht (B' z) ≤ ht (B z))
    (le : ∀ {V} (_ : PosDiv V) (z' z ε), ht (B z) ≤ ddeg V * ε →
      dist (red V (B' z')) (red V (B' z)) ≤ 2 * (dist (red V (B z')) (red V (B z)) + ε)) : Lipschitz d B' := by
  obtain ⟨C, c⟩ := l.congruent
  refine ⟨b, l.ht_le.imp fun _ k z => (t z).trans (k z), 2 * (C + 1), fun h pos => ?_⟩
  filter_upwards [c h pos, l.small pos pos] with p c s z j k
  have v := posDiv_depth d pos z p
  have := le v (z * π.cls p ^ j) z h (s z)
  simp only [← distAt_eq v] at this
  linarith [c z j k]

theorem map (f : Mat ι κ) {r} (e : ∀ z, rk ((B z).map f) = r) : Lipschitz d fun z => (B z).map f := by
  refine l.step (fun z => Bdl.map (l.bdl z)) (fun z => ht_map_le f (l.bdl z)) fun {V} v z' z ε s => ?_
  have b := l.bdl z
  have : exc (red V ((B z).map f)) ((red V (B z)).map f) ≤ ε := by
    rw [excess_of_ge₂ ((red V).map_le ..), Spec.rk_eq, ← mul_le_mul_iff_right₀ v.pos, mul_sub, mul_rk_map_red v.nonneg]
    linarith [lenAt_liouville f V b, ht_nonneg (X := B z ⊓ ker f) (by in_class), ht_nonneg (Bdl.map (f := f) b)]
  rw [dist_comm, dist_comm (red V (B z')), dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq, e, e]
  linarith [excess_triangle₄ (red V ((B z).map f)) ((red V (B z)).map f) (red V ((B z').map f)),
    (excess_mono₃ le_rfl ((red V).map_le (B z') f)).trans ((excess_map_le₃ f (red V (B z)) _).trans (excess_le_dist₂ ..))]

theorem comap (f : Mat κ ι) {r} (e : ∀ z, rk ((B z).comap f) = r) : Lipschitz d fun z => (B z).comap f := by
  refine l.step (fun z => Bdl.comap (l.bdl z)) (fun z => ht_comap_le f (l.bdl z)) fun {V} v z' z ε s => ?_
  have n : Neutral (Lin.Sub.map f ⊤ : L.Sub ι) := by in_class
  have : exc ((red V (B z)).comap f) (red V ((B z).comap f)) ≤ ε := by
    rw [excess_of_ge₂ ((red V).comap_le ..), Spec.rk_eq, rk_comap, rk_comap, ← (red V).map_top, ← red_map f Neutral.top, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂,
      rk_inf_red v, Spec.rk_eq, ← mul_le_mul_iff_right₀ v.pos]
    linarith [distAt_liouville v.nonneg n.1 (l.bdl z), n.2]
  rw [dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq, e, e]
  linarith [excess_triangle₄ (red V ((B z').comap f)) ((red V (B z)).comap f) (red V ((B z).comap f)),
    (excess_mono₃ ((red V).comap_le (B z') f) le_rfl).trans ((excess_comap_le₄ f _ (red V (B z))).trans (excess_le_dist₂ ..))]

end Lipschitz

variable [Places L] {c : Curve L Z} {X Y : L.Sub ι}

theorem Lipschitz.tr (l : Lipschitz d c.A) (h : c.Expr X) : Lipschitz d fun z => c.tr z X := by
  refine Class.adjoin_induction (p := fun X => Lipschitz d fun z => c.tr z X) h (fun X h => ?_) (fun g => ?_) (fun X Y h h' a b => ?_)
    (fun f X h a => ?_) fun f X h a => ?_
  · simpa only [c.tr_const h] using const (c.C.neutral h)
  · simp only [c.tr_perm, c.tr_code]
    obtain ⟨b, ⟨C, t⟩, D, k⟩ := l
    refine perm ⟨fun _ => b _, ⟨C * Z.exp g.2, fun z => by simpa [mul_assoc] using t (g.2 * z)⟩, D / Z.exp g.2, fun h pos => ?_⟩ _
    have := Z.exp_pos g.2
    filter_upwards [k (h / Z.exp g.2) (by positivity)] with p k z j i
    convert k (g.2 * z) j i using 1
    · rw [mul_assoc g.2, Z.exp_mul]; congr 2; field_simp
    · ring
  · have e z := ((c.tr z).map_inf (c.alg_of_expr h) (c.alg_of_expr h')).trans (inf_eq_comap ..)
    simpa only [e] using (a.prod b).comap (.pair 1 1) (r := rk (X ⊓ Y)) fun z => by rw [← e, c.rk_tr]
  · have e z := (c.tr z).map_map f (c.alg_of_expr h)
    simpa only [e] using a.map f (r := rk (X.map f)) fun z => by rw [← e, c.rk_tr]
  · have e z := (c.tr z).map_comap f (c.alg_of_expr h)
    simpa only [e] using a.comap f (r := rk (X.comap f)) fun z => by rw [← e, c.rk_tr]

variable (d) (p : π.P)

/-- Construction for congruence used in `Orbits.integral_above`, `Orbits.markov`. -/
def above : Measure L.Place := volume.withDensity fun v => .ofReal (order (d.div p) v)

theorem integral_above (g : L.Place → ℝ) : ∫ v, g v ∂above d p = ∫ v, order (d.div p) v * g v := by
  rw [above, integral_withDensity_eq_integral_toReal_smul (measurable_order _).ennreal_ofReal (by simp)]; simp [order_nonneg]

instance : IsProbabilityMeasure (above d p) := isProbabilityMeasure_iff_real.2 <| by
  simpa [integral_order (d.div_nonneg p), d.divisorDegree_div] using integral_above d p 1

theorem integrable_dist (X Y : L.Sub ι) : Integrable (fun v => dist (val v X) (val v Y)) (above d p) :=
  .of_bound (continuous_dist_val X Y).aestronglyMeasurable (dist X Y) (.of_forall fun v => by simpa using (val v).dist_le X Y)

theorem integral_dist_le {t : ℝ} (pos : 0 < t) (X Y : L.Sub ι) : ∫ v, dist (val v X) (val v Y) ∂above d p ≤ distAt (t • d.div p) X Y := by
  have := Places.integral_dist_le (Reduction.prime_nonneg d p pos.le) X Y
  rwa [integral_congr_ae (g := fun v => t * (order (d.div p) v * dist (val v X) (val v Y)))
    ((order_smul (d.div_nonneg p) pos.le).mono fun v e => by simp only [e, mul_assoc]), integral_const_mul, map_smul, d.divisorDegree_div, smul_eq_mul, mul_one,
    mul_le_mul_iff_right₀ pos, ← integral_above] at this

variable {d p}

theorem markov {g : L.Place → ℝ} (i : Integrable g (above d p)) (n : ∀ v, 0 ≤ g v) (pos : 0 < δ) (l : ∫ v, g v ∂above d p ≤ δ * ε) :
    above d p {v | δ ≤ g v} ≤ .ofReal ε := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (.of_forall n) i δ).trans l) pos)

namespace Lipschitz
variable (l : Lipschitz d c.A)
include l

theorem mean_le (h : c.Expr X) (pos : 0 < ε) : ∀ᶠ p in cofinite, ∀ j ≥ (1 : ℕ), ∫ v, dist (val v (c.tr (π.cls p ^ j) X)) (val v X) ∂above d p ≤ ε := by
  obtain ⟨C, k⟩ := (l.tr h).congruent
  obtain ⟨t, t₀, lt⟩ := exists_pos_mul_lt pos C
  filter_upwards [k t t₀] with p k j i
  exact (integral_dist_le d p (mul_pos t₀ (π.pos_pos p)) ..).trans (by simpa using (k 1 j i).trans lt.le)

theorem le_mean (h : c.Expr X) (h' : c.Expr Y) (pos : 0 < ε) : ∀ᶠ p in cofinite, dist X Y - ε ≤ ∫ v, dist (val v X) (val v Y) ∂above d p := by
  obtain ⟨C, k⟩ := (l.tr h).congruent
  obtain ⟨C', k'⟩ := (l.tr h').congruent
  obtain ⟨t, t₀, lt⟩ := exists_pos_mul_lt pos (C + C' + 4)
  filter_upwards [k t t₀, k' t t₀, (l.tr h).small t₀ t₀, (l.tr h').small t₀ t₀] with p k k' s s'
  have lim : Tendsto (fun j : ℕ => t * Z.exp (π.cls p ^ j)⁻¹ * Z.pos (π.cls p)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun j => mul_pos (mul_pos t₀ (Z.exp_pos _)) (π.pos_pos p)⟩
    simpa [Flow.exp] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (π.pos_pos p))).const_mul t).mul_const _
  rw [integral_above]
  refine ge_of_tendsto ((tendsto_distAt (d.div_nonneg p) X Y).comp lim) ((eventually_ge_atTop 1).mono fun j i => ?_)
  simp only [Function.comp, d.divisorDegree_div, one_mul]
  have e := inv_mul_cancel (π.cls p ^ j)
  generalize (π.cls p ^ j)⁻¹ = z at e
  have v := posDiv_depth d t₀ z p
  specialize k z j i; specialize k' z j i; specialize s z; specialize s' z
  generalize (t * Z.exp z * Z.pos (π.cls p)) • d.div p = V at *
  rw [e, c.tr_one] at k k'
  have a := distAt_liouville v.nonneg ((l.tr h).bdl z) ((l.tr h').bdl z)
  rw [(c.tr z).dist_eq (c.alg_of_expr h) (c.alg_of_expr h')] at a
  have : dist X Y - distAt V (c.tr z X) (c.tr z Y) ≤ 4 * t := le_of_mul_le_mul_left (by linarith) v.pos
  linarith [distAt_triangle v (c.tr z X) X (c.tr z Y), distAt_triangle v X Y (c.tr z Y), distAt_comm v X (c.tr z X)]

theorem tendsto_dist (h : c.Alg X) (h' : c.Alg Y) (lt : δ < dist X Y) :
    Tendsto (above d · {v | dist (val v X) (val v Y) ≤ δ}) cofinite (𝓝 0) := by
  obtain ⟨η, η₀, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) 5
  obtain ⟨X', h, a⟩ := Class.closure_iff.1 h η η₀
  obtain ⟨Y', h', b⟩ := Class.closure_iff.1 h' η η₀
  refine ENNReal.tendsto_nhds_zero.2 fun _ pos => ?_
  obtain ⟨ε, _, pos, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 pos
  filter_upwards [l.le_mean h h' (mul_pos η₀ (ENNReal.ofReal_pos.1 pos))] with p k
  refine le_trans (measure_mono fun v m => ?_) <| (markov (g := fun v => dist X' Y' - dist (val v X') (val v Y'))
    ((integrable_const _).sub (integrable_dist ..)) (fun v => sub_nonneg.2 ((val v).dist_le ..)) η₀ ?_).trans le.le
  · rw [Set.mem_ofPred_eq] at m ⊢
    linarith [dist_triangle4 X X' Y' Y, dist_triangle4 (val v X') (val v X) (val v Y) (val v Y'), (val v).dist_le X' X, (val v).dist_le Y Y',
      dist_comm X X', dist_comm Y Y']
  · rw [integral_sub (integrable_const _) (integrable_dist ..), integral_const, probReal_univ, one_smul]; linarith

end Lipschitz
end GaussianFoundations.Orbits
