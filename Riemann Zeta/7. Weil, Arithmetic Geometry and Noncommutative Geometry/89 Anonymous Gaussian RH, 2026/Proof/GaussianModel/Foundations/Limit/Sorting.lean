import GaussianModel.Foundations.Limit.TiltedDegreeBounds
import GaussianModel.Foundations.Sites.Independence
import GaussianModel.Foundations.Classes.Metric

namespace GaussianFoundations.Limit
open Filter Topology Lin.Sub
variable {L : Lin} [Tensor L] [Degrees L] [Invariant L] {ι : Type} [Finite ι] {X R' R : L.Sub ι} {B T : L.Sub Unit} {S : Set Site}
  {D : ι → L.Div} {w a m : ℝ}

theorem le_of_sorting {f : L.Sub ι → ℝ} {K : ℝ} (s : S.Countable) (k : 0 ≤ K) (sup : ∀ X Y, Bdl X → Bdl Y → f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y))
    (inv : ∀ (g : Equiv.Perm Site) X, (∀ s ∈ S, g s = s) → Bdl X → f (perm g X) = f X) (le : ∀ X, Bdl X → f X ≤ m)
    (lip : ∀ X Y, Bdl X → Neutral Y → f X ≤ f Y + K * dist X Y) (b : On Sᶜ B) (t : On Sᶜ T) (l : B ≤ T) (x : Bdl X) (u : B.pow ι ≤ X)
    (v : X ≤ T.pow ι) : f X ≤ rk B * f ⊤ + (1 - rk T) * f ⊥ + (rk T - rk B) * m := by
  have key {δ : ℝ} (d : 0 ≤ 1 - 2 * δ) (n : ℕ) : f X ≤ rk B * f ⊤ + (1 - rk T) * f ⊥ + (rk T - rk B) * m +
      K * Nat.card ι * (δ + (1 - 2 * δ) ^ n * (rk B * (1 - rk B) + rk T * (1 - rk T) - δ)) := by
    induction n generalizing B T X with
    | zero =>
      have p := lip X ⊤ x (by simp); have q := lip X ⊥ x (by simp)
      rw [dist_of_le le_top, rk_top] at p; rw [dist_bot] at q
      replace u := rk_mono u; replace v := rk_mono v; rw [rk_pow] at u v
      have := rk_nonneg B; have := sub_nonneg.2 (rk_le_one T); have := sub_nonneg.2 (rk_mono l)
      linear_combination rk B * (p + K * u) + (1 - rk T) * (q + K * v) + (rk T - rk B) * le X x
    | succ n ih =>
      obtain ⟨A, a, p, q⟩ := Site.exists_large ((eventually_on B).and (eventually_on T))
      obtain ⟨g, e, o⟩ := exists_copy (T := Sᶜ ∩ A) s (a.mono (by simp)) (s.union a) (by grind)
      have b' := On.compl (On.image (On.inter b p) g) o; have t' := On.compl (On.image (On.inter t q) g) o
      have i := On.indep_compl (On.inr p) b'; have j := On.indep_compl (On.inr q) t'
      replace b' : On Sᶜ _ := On.mono b' (by simp); replace t' : On Sᶜ _ := On.mono t' (by simp)
      have x' := Invariant.bdl_perm g x
      have u' := (perm g).mono u; have v' := (perm g).mono v; rw [Lax.map_pow] at u' v'
      have p := ih ((On _).sup b b') ((On _).sup t t') (sup_le_sup l ((perm g).mono l)) (Bdl.sup x x')
        (by rw [Lin.Sub.pow_sup]; exact sup_le_sup u u') (by rw [Lin.Sub.pow_sup]; exact sup_le_sup v v')
      have q := ih ((On _).inf b b') ((On _).inf t t') (inf_le_inf l ((perm g).mono l)) (Bdl.inf x x')
        (by rw [Lin.Sub.pow_inf]; exact inf_le_inf u u') (by rw [Lin.Sub.pow_inf]; exact inf_le_inf v v')
      simp only [i.rk_sup, j.rk_sup, i.rk_inf, j.rk_inf, Emb.rk_eq] at p q
      have : 0 ≤ K * Nat.card ι * (1 - 2 * δ) ^ n * ((rk B * (1 - rk B) - δ) ^ 2 + (rk T * (1 - rk T) - δ) ^ 2) := by positivity
      rw [pow_succ]; generalize (1 - 2 * δ) ^ n = r at *
      linear_combination (p + q + sup _ _ x x' - inv g X e x) / 2 + this
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun δ => rk B * f ⊤ + (1 - rk T) * f ⊥ + (rk T - rk B) * m + K * Nat.card ι * δ)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT one_half_pos] with δ ⟨_, _⟩
  have d : 0 ≤ 1 - 2 * δ := by linarith
  simpa using ge_of_tendsto' (((((tendsto_pow_atTop_nhds_zero_of_lt_one d (by linarith)).mul_const _).const_add _).const_mul _).const_add _) (key d)

theorem Bound.layer (h : Bound D w a R' R m) (p : 0 ≤ a) (r' : On S R') (r : On S R) (b : On Sᶜ B) (t : On Sᶜ T) (l : B ≤ T) (x : Bdl X)
    (u : B.pow ι ≤ X) (v : X ≤ T.pow ι) : deg D X + w * rk X ≤
      rk B * (deg D ⊤ + w * Nat.card ι) + (rk T - rk B) * m + a * (exc X (R ⊔ B.pow ι) + exc (R' ⊓ T.pow ι) X) := by
  obtain ⟨A, c, o', o⟩ := Site.exists_large ((eventually_on R').and (eventually_on R))
  obtain ⟨V, V0, hV⟩ := exists_abs_le D
  have := divisor_degree_nonneg V0
  have sub (R X Y : L.Sub ι) : rk (X ⊔ Y ⊔ R) + rk (X ⊓ Y ⊔ R) ≤ rk (X ⊔ R) + rk (Y ⊔ R) := by
    rw [← rk_sup_add_inf (X ⊔ R) (Y ⊔ R)]; exact add_le_add (rk_mono (by order)) (rk_mono (by order))
  have key := le_of_sorting (S := S ∩ A) (f := fun X => deg D X + w * rk X - a * (exc X R + exc R' X)) (m := m) (K := ddeg V + |w| + a)
    (c.mono (by simp)) (by positivity) (fun X Y x y => by
      simp only [exc, sup_comm R']
      linear_combination deg_sup_add_inf D x y + a * (sub R X Y + sub R' X Y) - (w + a) * rk_sup_add_inf X Y)
    (fun g X e x => by
      conv_lhs => rw [← On.fixed (On.inter r o) e, ← On.fixed (On.inter r' o') e]
      simp [deg_perm, x])
    (fun X x => by linarith [h X x]) (fun X Y x y => by
      have := (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (abs_rk_sub_le X Y) (abs_nonneg w)))
      unfold deg
      linear_combination this + le_of_abs_le (abs_vol_sub_le hV X Y) + ht_nonneg x + y.2 + a * (excess_triangle₄ Y X R + excess_triangle₄ R' X Y - dist_eq_excess_add_excess X Y))
    (On.mono b (by simp)) (On.mono t (by simp)) l x u v
  simp only [excess_eq_zero₂.2 le_top, excess_eq_zero₂.2 bot_le, excess_bot₂, deg_bot, rk_bot, excess_of_ge₂ le_top, rk_top] at key
  have e := excess_triangle₄ X (R ⊔ B.pow ι) R; have e' := excess_triangle₄ R' (R' ⊓ T.pow ι) X
  rw [excess_of_ge₂ le_sup_left, rk_sup_pow (On.indep_compl r b)] at e
  rw [excess_of_ge₂ inf_le_left, rk_inf_pow (On.indep_compl r' t)] at e'
  linear_combination key + a * (e + e')

end GaussianFoundations.Limit
