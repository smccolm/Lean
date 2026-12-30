import GaussianModel.Foundations.ArtinReciprocity.RayClassGroups
import GaussianModel.Foundations.Hecke.LFunctions.Continuation

namespace GaussianFoundations.Artin
open NumberField Ideal Statement Filter Topology Complex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem Ray.exists_parity {ψ : Ideal (𝓞 F) → ℂ} (h : Ray r ψ) : ∃ n : InfinitePlace F → ℤ, (∀ v, v.IsComplex → n v = 0) ∧
    ∀ a : 𝓞 F, (r : 𝓞 F) ∣ a - 1 → ψ (span {a}) = ∏ v : InfinitePlace F, (v.embedding a / v (a : F)) ^ n v := by
  let pl (φ : F →+* ℝ) := InfinitePlace.mk (ofRealHom.comp φ)
  have real (φ : F →+* ℝ) : ComplexEmbedding.IsReal (ofRealHom.comp φ) := RingHom.ext fun _ => conj_ofReal _
  choose t d p using fun v : InfinitePlace F =>
    exists_signs (F := F) h.one_lt.le (fun φ => if pl φ = v then -1 else 1) fun φ => by split_ifs <;> simp
  have one (v) (c : v.IsComplex) : ψ (span {t v}) = 1 := h.ray (d v) fun φ => by
    simpa [show pl φ ≠ v from fun e => InfinitePlace.not_isReal_iff_isComplex.2 c ⟨_, real φ, e⟩] using p v φ
  have mul {a b : 𝓞 F} (c : (r : 𝓞 F) ∣ a - 1) (d : (r : 𝓞 F) ∣ b - 1) :
      (r : 𝓞 F) ∣ a * b - 1 ∧ ψ (span {a * b}) = ψ (span {a}) * ψ (span {b}) :=
    ⟨by simpa using dvd_mul_sub_mul c d, by rw [← h.mul (away_span c) (away_span d), span_singleton_mul_span_singleton]⟩
  refine ⟨fun v => if ψ (span {t v}) = 1 then 0 else 1, fun v c => ite_eq_left (one v c), fun a da => ?_⟩
  have a0 := (away_span da).ne_zero h.one_lt
  have k (S : Finset (InfinitePlace F)) : (r : 𝓞 F) ∣ ∏ v ∈ S, t v - 1 ∧ ψ (span {∏ v ∈ S, t v}) = ∏ v ∈ S, ψ (span {t v}) := by
    induction S using Finset.cons_induction with
    | empty => simp [h.top]
    | cons v S _ ih => rw [Finset.prod_cons, Finset.prod_cons, ← ih.2]; exact mul (d v) ih.1
  let S : Finset (InfinitePlace F) := {v | (v.embedding a).re < 0}
  rw [h.congr (b := ∏ v ∈ S, t v) (away_span da) (by simpa using (k S).1.sub da), (k S).2, Finset.prod_filter]
  · refine Finset.prod_congr rfl fun v _ => ?_
    by_cases e : ψ (span {t v}) = 1
    · simp [e]
    have m := mul (d v) (d v)
    have m := (mul_self_eq_one_iff.1 (m.2.symm.trans (h.ray m.1 (by simpa [sq] using pos_sq ((away_span (d v)).ne_zero h.one_lt))))).resolve_left e
    have hv := InfinitePlace.not_isComplex_iff_isReal.1 (mt (one v) e)
    have z := (map_ne_zero (InfinitePlace.embedding_of_isReal hv)).2 a0
    simp only [e, ite_false, zpow_one, ← InfinitePlace.embedding_of_isReal_apply hv, ← InfinitePlace.norm_embedding_of_isReal hv, ofReal_re]
    generalize InfinitePlace.embedding_of_isReal hv a = x at z
    split_ifs with l
    · simp [m, abs_of_neg l, z]
    · simp [abs_of_nonneg (not_lt.1 l), z]
  intro φ
  have := Finset.prod_pos (s := S) fun v _ => p v φ
  have m : pl φ ∈ S ↔ φ a < 0 := by simp [S, pl, InfinitePlace.embedding_mk_eq_of_isReal (real φ)]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq, m] at this
  simp only [map_mul, map_prod]
  split_ifs at this with l
  · exact mul_pos_of_neg_of_neg l (by linarith)
  · exact mul_pos ((not_lt.1 l).lt_of_ne' ((map_ne_zero φ).2 a0)) (by linarith)

theorem Ray.exists_hecke {ψ : Ideal (𝓞 F) → ℂ} (h : Ray r ψ) : ∃ H : Hecke F, H.t = 0 ∧ H.Radial ∧
    (∀ 𝔞, IsCoprime 𝔞 H.𝔪 ↔ Away r 𝔞) ∧ ∀ 𝔞, Away r 𝔞 → H.χ 𝔞 = ψ 𝔞 := by
  obtain ⟨n, rad, e⟩ := h.exists_parity
  refine ⟨⟨⟨⟨fun 𝔞 => if Away r 𝔞 then ψ 𝔞 else 0, ite_eq_right fun k => k.ne_bot h.one_lt rfl⟩, by simp [away_top, h.top], fun 𝔞 𝔟 => ?_⟩,
    span {(r : 𝓞 F)}, by simpa using h.one_lt.ne_bot, fun 𝔞 _ c => ?_, fun 𝔞 c => ite_eq_right (mt away_iff_isCoprime.1 c), 0, n,
    fun a _ m => ?_⟩, rfl, rad, fun _ => away_iff_isCoprime.symm, fun _ k => ite_eq_left k⟩
  · by_cases a : Away r 𝔞 <;> by_cases b : Away r 𝔟 <;> simp [away_mul, a, b, h.mul]
  · have k := away_iff_isCoprime.2 c
    have : Finite h.range := h.finite
    simpa [k] using (h.range.subtype.isOfFinOrder ((Units.coeHom _).isOfFinOrder (isOfFinOrder_of_finite (h.isUnit ⟨_, 𝔞, k, rfl⟩).unit))).norm_eq_one
  · have d := mem_span_singleton.1 m
    simpa [away_span d] using e a d

theorem tendsto_mangoldt (ψ : Hecke F) :
    Tendsto (fun σ : ℝ => (σ - 1) * LSeries ψ.mangoldt σ) (𝓝[>] 1) (𝓝 (if ψ.IsPower 0 then 1 else 0)) := by
  obtain ⟨m, τ, E, h⟩ := ψ.exists_E
  have an := h.mild.1.analyticAt 1
  have lim {f : ℂ → ℂ} (c : ContinuousAt f 1) : Tendsto (fun σ : ℝ => (σ - 1) * f σ) (𝓝[>] 1) (𝓝 0) := by
    simpa [Function.comp_def] using
      (((continuousAt_id.sub_const 1).mul c).comp (continuous_ofReal.tendsto 1)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have pole : Tendsto (fun σ : ℝ => (σ - 1) * (m / (σ - τ * I - 1))) (𝓝[>] 1) (𝓝 (if ψ.IsPower 0 then 1 else 0)) := by
    obtain rfl | z := eq_or_ne τ 0
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ (l : 1 < σ) => ?_)
      have : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (mod_cast l.ne')
      obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le <;> simp [h.isPower_iff, this]
    simpa [h.isPower_iff, z] using lim (f := fun s => m / (s - τ * I - 1)) (continuousAt_const.div (by fun_prop) (by simpa))
  refine (sub_zero (_ : ℂ) ▸ pole.sub (lim (f := logDeriv E) (an.deriv.div an (h.ne_zero le_rfl)).continuousAt)).congr' ?_
  exact eventually_nhdsWithin_of_forall fun σ l => by simp only [h.logDeriv_eq (s := σ) l]; ring

theorem Ray.exists_prime {B : Type*} [CommMonoid B] {ψ : Ideal (𝓞 F) → B} (h : Ray r ψ) {𝔞 : Ideal (𝓞 F)} (k : Away r 𝔞) (N : ℕ) :
    ∃ 𝔮 : Ideal (𝓞 F), 𝔮.absNorm.Prime ∧ N < 𝔮.absNorm ∧ Away r 𝔮 ∧ ψ 𝔮 = ψ 𝔞 := by
  by_contra! no
  have : Finite h.range := h.finite
  let f (𝔟 : Ideal (𝓞 F)) : h.rangeˣ := if k : Away r 𝔟 then (h.isUnit ⟨_, 𝔟, k, rfl⟩).unit else 1
  have val {𝔟} (k : Away r 𝔟) : (f 𝔟).1.1 = ψ 𝔟 := by simp [f, k]
  have hf : Ray r f := ⟨h.one_lt, fun a b => by ext; simp [val, a, b, a.mul b, h.mul], fun d p => by ext; simp [val (away_span d), h.ray d p]⟩
  choose H _ _ c e using fun χ : AddChar (Additive h.rangeˣ) ℂ => Ray.exists_hecke (ψ := fun 𝔟 => χ (.ofMul (f 𝔟))) (r := r)
    ⟨h.one_lt, fun a b => by simp [hf.mul a b, χ.map_add_eq_mul], fun d p => by simp [hf.ray d p]⟩
  have triv (χ) : (H χ).IsPower 0 ↔ χ = 0 := by
    simp +contextual only [Hecke.IsPower, c, e, cpow_zero, AddChar.eq_zero_iff]
    refine ⟨fun z x => ?_, fun z _ _ _ => z _⟩
    obtain ⟨𝔟, k, e⟩ := x.toMul.1.2
    simpa [Units.ext (Subtype.ext ((val k).trans e))] using z 𝔟 (Away.ne_bot k h.one_lt) k
  let a : ℕ → ℂ := ∑ χ : AddChar _ ℂ, χ (-.ofMul (f 𝔞)) • (H χ).mangoldt
  have one : Tendsto (fun σ : ℝ => (σ - 1) * LSeries a σ) (𝓝[>] 1) (𝓝 1) := by
    have := tendsto_finsetSum Finset.univ fun χ _ => (tendsto_mangoldt (H χ)).const_mul (χ (-.ofMul (f 𝔞)))
    simp only [triv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, AddChar.zero_apply] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun σ l => ?_)
    simp only [a, LSeries_sum fun χ _ => ((H χ).summable_mangoldt (s := σ) l).smul _, LSeries_smul, Finset.mul_sum, mul_left_comm]
  have zero (p : ℕ) (hp : p.Prime) (l : N < p) : a p = 0 := by
    simp only [a, Finset.sum_apply, Pi.smul_apply, Hecke.mangoldt_prime _ hp, Hecke.coeff, smul_eq_mul, mul_left_comm _ (Real.log p : ℂ)]
    rw [← Finset.mul_sum]; simp only [Finset.mul_sum (Hecke.ofNorm F p)]
    rw [Finset.sum_comm, Finset.sum_eq_zero, mul_zero]
    intro 𝔮 m
    obtain rfl := Hecke.mem_ofNorm.1 m
    by_cases w : Away r 𝔮
    · simp only [e _ _ w, ← AddChar.map_add_eq_mul, AddChar.sum_apply_eq_zero_iff_ne_zero, ne_eq, neg_add_eq_zero]
      exact fun e => no 𝔮 hp l w (by rw [← val w, ← val k, Additive.ofMul.injective e])
    · simp [Hecke.eq_zero _ 𝔮 (mt (c _ _).1 w)]
  have sum : Summable fun n => ‖LSeries.term a 1 n‖ := by
    refine ((ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).mul_left
      (∑ χ : AddChar (Additive h.rangeˣ) ℂ, (Module.finrank ℚ F : ℝ))).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_gt_atTop N] with n l
    rw [norm_norm, LSeries.term_of_ne_zero l.ne_bot, cpow_one, norm_div, Complex.norm_natCast, ← mul_div_assoc]
    gcongr; split_ifs with p
    · simp [zero n p l]
    simp only [a, Finset.sum_apply, Finset.sum_mul]
    exact norm_sum_le_of_le _ fun χ _ => by simpa [mul_comm, Subsingleton.eq_zero (α := ZMod 1)] using (H χ).norm_mangoldt n
  refine one_ne_zero (tendsto_nhds_unique one (Tendsto.zero_mul_isBoundedUnder_le
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ⟨∑' n, ‖LSeries.term a 1 n‖, eventually_map.2 ?_⟩))
  exact eventually_nhdsWithin_of_forall fun σ l => tsum_of_norm_bounded sum.hasSum (LSeries.norm_term_le_of_re_le_re _ (le_of_lt l))

end GaussianFoundations.Artin
