import GaussianModel.Foundations.Theta.MatrixAction
import GaussianModel.Foundations.Theta.Defs
import GaussianModel.Foundations.Slopes.Morphism
import GaussianModel.Foundations.Sheaves.Reduction.Basic
import GaussianModel.Foundations.Sheaves.Reduction.Primes

noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub Reduction NumberField Filter
open Ideles (Place pnorm)
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L) {ι κ : Type} {a : Big K κ ι} {p : Place K}

theorem log_pnorm_pos (p : Place K) : 0 < Real.log (pnorm p) := Real.log_pos (mod_cast Ideles.one_lt_pnorm p)

theorem abs_le_of_valuation {x : K} {k : ℤ} (h : p.valuation K x ≤ .exp k) : Spot.abs (some p) x ≤ Real.exp (k * Real.log (pnorm p)) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log (Ideles.pnorm_pos p), Real.rpow_intCast]
  have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal p)).monotone h
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at this
  exact NNReal.coe_le_coe.2 this

theorem house_term (j r t e : ℕ) (c : K) : house ((-1) ^ j * r.choose t * c ^ e) ≤ 2 ^ r * house c ^ e := by
  rw [mul_assoc]
  refine (house_mul_le ..).trans ?_
  rw [house_nat_mul, house_pow, house_pow, show house (-1 : K) = 1 by simp [house], one_pow, one_mul]
  exact mul_le_mul_of_nonneg_right (mod_cast r.choose_le_two_pow t) (pow_nonneg (house_nonneg c) e)

theorem valuation_natCast (p : Place K) (n : ℕ) : p.valuation K n ≤ 1 := by simpa using p.valuation_le_one (K := K) n

theorem valuation_term (p : Place K) (j r t e : ℕ) (c : K) : p.valuation K ((-1) ^ j * r.choose t * c ^ e) ≤ p.valuation K c ^ e := by
  simpa using mul_le_of_le_one_left' (valuation_natCast p _)

theorem eventually_abs_le (c : K) : ∀ᶠ D : Spot K →₀ ℝ in atTop, ∀ v : Spot K, v.abs c ≤ Real.exp (D v) := by
  have f : (Function.support fun v : Spot K => Real.log (max 1 (v.abs c))).Finite := by
    refine (((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 K) c).image some).insert none).subset ?_
    rintro (_ | p) h
    · simp
    · refine .inr ⟨p, show 1 < p.valuation K c from not_le.1 fun l => h ?_, rfl⟩
      have := abs_le_of_valuation (k := 0) l; simp_all
  filter_upwards [eventually_ge_atTop (.ofSupportFinite _ f)] with D h v
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by simp)).1 (h v))

theorem admissible_of_terms {σ : Type} [Finite σ] (c : σ → K) (M : ℕ)
    (h : ∀ n k i, ∃ s, ∃ j r t e : ℕ, a n k i = (-1) ^ j * r.choose t * c s ^ e ∧ r ≤ M * n ! ∧ e ≤ M * n !) : Admissible a := by
  obtain ⟨D, p, h2, hc⟩ := ((eventually_ge_atTop 0).and ((eventually_abs_le (2 : K)).and
    (eventually_all.2 fun s => eventually_abs_le (c s)))).exists
  refine ⟨(2 * M : ℝ) • D, fun v n k i => ?_⟩
  obtain ⟨s, j, r, t, e, q, hr, he⟩ := h n k i
  have o : 1 ≤ Real.exp (D v) := Real.one_le_exp (p v)
  calc v.abs (a n k i) ≤ Real.exp (D v) ^ r * v.abs (c s) ^ e := by
        rw [q]; cases v
        · refine (pow_le_pow_left₀ (house_nonneg _) (house_term ..) _).trans ?_
          rw [mul_pow, pow_right_comm, pow_right_comm _ e]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (pow_nonneg (Spot.abs_nonneg none _) _)
          simpa [Spot.abs, show house (2 : K) = 2 by simpa using house_intCast (K := K) 2] using h2 none
        · simp only [Spot.abs, map_mul, map_pow, map_neg_eq_map, _root_.map_one, one_pow, one_mul]
          gcongr; exact (HeightOneSpectrum.adicAbv_natCast_le_one ..).trans (one_le_pow₀ o)
    _ ≤ Real.exp (D v) ^ (M * n !) * Real.exp (D v) ^ (M * n !) :=
      mul_le_mul (pow_le_pow_right₀ o hr) ((pow_le_pow_left₀ (v.abs_nonneg _) (hc s v) _).trans (pow_le_pow_right₀ o he))
        (pow_nonneg (v.abs_nonneg _) _) (by positivity)
    _ = _ := by rw [← pow_add, ← Real.exp_nat_mul]; simp; ring

variable [Fintype ι] [Fintype κ] {D : Spot K →₀ ℝ}

theorem rel_plot (x y) : (plot 𝓜 a).Rel x y ↔ op 𝓜 a x = y := mem_plot
theorem bundle_plot : Bdl (plot 𝓜 a) := class_plot 𝓜.bdl_graph

theorem deg_plot (h : ∀ (v : Spot K) n k i, v.abs (a n k i) ≤ Real.exp (D v * n !)) :
    deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ 𝓜.div D) (plot 𝓜 a) = 0 := by
  let f : L.Map ι κ := ⟨op 𝓜 a, _, rel_plot 𝓜⟩
  have r b x y : (𝓜.graph b).Rel x y ↔ (fun _ => 𝓜.act b (x ())) = y := by simp [Lin.Sub.Rel, 𝓜.mem_graph, funext_iff, Unique.forall_iff]
  let g b : L.Map Unit Unit := ⟨_, _, r b⟩
  have m : f.Mor (fun _ => 0) fun _ => Finsupp.linearCombination ℝ 𝓜.div D := by
    refine .of_entries (a := fun k i => g (block a k i)) (fun k i => ?_) fun _ _ => rfl
    rw [Lin.Map.mor_iff, show (g (block a k i)).graph = 𝓜.graph _ from rel_ext fun _ _ => Lin.Map.rel_graph.trans (r ..).symm, 𝓜.deg_graph]
    · simp [𝓜.bdl_graph]
    · exact fun v c l => .of_forall fun n _ _ => by rw [block_val ⟨D, h⟩]; exact (h ..).trans (by gcongr)
  rw [← show f.graph = plot 𝓜 a from rel_ext fun _ _ => Lin.Map.rel_graph.trans (rel_plot ..).symm, m.deg_eq]; simp

theorem ht_image_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ n k i, house (a n k i) ≤ Real.exp (b * n !))
    (h' : ∀ (p : Place K) n k i, p.valuation K (a n k i) ≤ 1) : ht (image 𝓜 a ⊤) ≤ Nat.card ι * (Module.finrank ℚ K * b) := by
  have d := deg_plot 𝓜 (a := a) (D := .single none (Module.finrank ℚ K * b)) fun v n k i => by
    cases v
    · rw [Finsupp.single_eq_same, mul_assoc, Real.exp_nat_mul]; exact pow_le_pow_left₀ (house_nonneg _) (h ..) _
    · simpa using abs_le_of_valuation (k := 0) (h' _ n k i)
  rw [deg, sub_eq_zero, Finsupp.linearCombination_single] at d
  rw [image, Lin.Sub.comap_top, inf_top_eq]
  refine (ht_map_le _ (bundle_plot 𝓜)).trans (d.ge.trans ((vol_mono (D' := fun _ => (Module.finrank ℚ K * b) • 𝓜.div none) ?_ _).trans ?_))
  · rintro (_ | _); exacts [prime_nonneg _ _ (by positivity), le_rfl]
  · simp [rk_graph (rel_plot 𝓜), 𝓜.divisorDegree_div]

private theorem exists_poles (ha : Admissible a) (e : ℕ) (h : ∀ n k i, p.valuation K (a n k i) ≤ .exp (-(e * n !))) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ U, U ⊓ Δ • 𝓜.div p = 0 ∧ deg (Sum.elim (fun _ => 0) fun _ => U - (e * Real.log (pnorm p)) • 𝓜.div p) (plot 𝓜 a) = 0 := by
  classical
  obtain ⟨D, hD⟩ := ha
  refine ⟨Finsupp.linearCombination ℝ 𝓜.div ((D ⊔ 0).erase p), ?_, ?_⟩
  · rw [inf_comm]
    refine inf_sum_eq_zero (prime_nonneg _ _ hΔ) fun v m => ?_
    have n : v ≠ p := by rintro rfl; simp at m
    exact prime_inf _ hΔ (by simp [n]) n.symm
  · have := deg_plot 𝓜 (a := a) (D := (D ⊔ 0).erase (some p) - .single (some p) (e * Real.log (pnorm p))) fun v n k i => by
      obtain rfl | n := eq_or_ne v p
      · exact (abs_le_of_valuation (h ..)).trans (by simp; linarith)
      · exact (hD ..).trans (by gcongr; simp [n])
    rwa [map_sub, Finsupp.linearCombination_single] at this

variable [Reductions L] {Δ : ℝ}

theorem reduces (ha : Admissible a) (h : ∀ n k i, p.valuation K (a n k i) ≤ 1) (hΔ : 0 < Δ) :
    ∃ u, Reduces (red (Δ • 𝓜.div p)) (op 𝓜 a) u := by
  obtain ⟨U, i, d⟩ := exists_poles 𝓜 ha 0 (p := p) (by simpa using h) hΔ.le
  exact ⟨_, reduces_of_deg (rel_plot 𝓜) (bundle_plot 𝓜) (d.trans (by simp)) i (fun _ => neg_nonpos.2 (i ▸ inf_le_left)) (by simp)⟩

theorem reduces_zero (ha : Admissible a) {e : ℕ} (h : ∀ n k i, p.valuation K (a n k i) ≤ .exp (-(e * n !))) (hΔ : 0 < Δ)
    (l : Δ ≤ e * Real.log (pnorm p)) : Reduces (red (Δ • 𝓜.div p)) (op 𝓜 a) fun _ => 0 := by
  obtain ⟨U, i, d⟩ := exists_poles 𝓜 ha e h hΔ.le
  refine reduces_zero_of_deg (rel_plot 𝓜) (bundle_plot 𝓜) (d.trans (by simp)) i (fun _ => neg_nonpos.2 (i ▸ inf_le_left))
    (fun _ => sub_le_sub_left (sub_nonneg.1 ?_) _) (posDiv_prime _ _ hΔ)
  exact (prime_nonneg 𝓜.toPrimeDivisors p (sub_nonneg.2 l)).trans_eq (sub_smul _ _ (𝓜.div p))

end GaussianFoundations.Theta.Bubble
