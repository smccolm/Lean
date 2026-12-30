-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.Basic
import GaussianModel.Foundations.Hecke.LFunctions.Basic

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField IsDedekindDomain Filter Topology Function Ideles Statement Hecke InfinitePlace.Completion
open scoped Real

variable {K : Type} [Field K] [NumberField K] {v : Place K} {𝔞 𝔟 𝔪 : Ideal (𝓞 K)}

theorem exists_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : AddChar E Circle) (c : Continuous f) :
    ∃ l : E →L[ℝ] ℝ, ∀ y, f y = Circle.exp (l y) := by
  obtain ⟨l, ⟨z, e⟩, u⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, c⟩ 0 0 (by simp)
  have e (y) : Circle.exp (l y) = f y := congrFun e y
  refine ⟨(AddMonoidHom.mk' l fun x y => ?_).toRealLinearMap l.continuous, fun y => (e y).symm⟩
  have := u ⟨fun y => l (x + y) - l x, by fun_prop⟩ ⟨by simp, by ext1 y; simp [e, f.map_add_eq_mul]⟩
  exact eq_add_of_sub_eq' congr($this y)

theorem exists_extend {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) (g : A →* Circle) (h : f.ker ≤ g.ker) :
    ∃ k : B →* Circle, ∀ a, k (f a) = g a := by
  have : DivisibleBy (Additive Circle) ℤ := divisibleByOfSMulRightSurj _ _ fun {n} n0 z => by
    refine ⟨.ofMul (Circle.exp (Complex.arg z.toMul / n)), Additive.toMul.injective ?_⟩
    simp only [toMul_zsmul, toMul_ofMul, ← Circle.exp_intCast_mul]
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0), Circle.exp_arg]
  obtain ⟨k, e⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    (MonoidHom.toAdditive (QuotientGroup.kerLift f)) (QuotientGroup.kerLift_injective f)
    (MonoidHom.toAdditive (QuotientGroup.lift _ g h))
  exact ⟨MonoidHom.toAdditive.symm k, fun a => congr(($e (.ofMul (a : A ⧸ f.ker))).toMul)⟩

theorem unitaryChar_exp (t : ℝ) (n : ℤ) (z : ℂ) : unitaryComplexCharacter t n z.exp = Circle.exp (t * z.re + n * z.im) := by
  rw [unitaryComplexCharacter_eq z.exp_ne_zero, Complex.norm_exp, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.exp_int_mul,
    ← Complex.exp_add, Circle.coe_exp]
  congr 1
  apply Complex.ext <;> simp

/-- Construction for characters used in `HeckeCharacters₂.prod_archimedeanCharacter₂`, `HeckeCharacters₂.exists_archimedeanCharacter₂`. -/
def archimedeanCharacter₂ (w : InfinitePlace K) (t : ℝ) (n : ℤ) : w.Completionˣ →ₜ* Circle where
  toFun u := ⟨unitaryComplexCharacter t n (extensionEmbedding w u), mem_sphere_zero_iff_norm.2 (norm_unitaryComplexCharacter (by simp))⟩
  map_one' := Circle.ext (by simp)
  map_mul' a b := Circle.ext (by simp [unitaryComplexCharacter_mul])
  continuous_toFun := by
    have c := (isometry_extensionEmbedding w).continuous.comp Units.continuous_val
    have d := Complex.continuous_ofReal.comp c.norm
    exact ((d.cpow continuous_const fun u => by simp).mul ((c.div d (by simp)).zpow₀ n (by simp))).subtype_mk _

omit [NumberField K] in
theorem waveAt_apply (w : InfinitePlace K) (t n u) : (archimedeanCharacter₂ w t n u : ℂ) = unitaryComplexCharacter t n (extensionEmbedding w u) := rfl

theorem prod_archimedeanCharacter₂ (t : InfinitePlace K → ℝ) (n : InfinitePlace K → ℤ) (a : Kˣ) :
    ((∏ w, archimedeanCharacter₂ w (t w) (n w) (inf w (diag a)) : Circle) : ℂ) = arch t n a.1 :=
  (map_prod Circle.coeHom ..).trans (Finset.prod_congr rfl fun w _ => congrArg (unitaryComplexCharacter _ _) (extensionEmbedding_coe w _))

omit [NumberField K] in
theorem exists_archimedeanCharacter₂ {w : InfinitePlace K} (f : w.Completionˣ →ₜ* Circle) : ∃ t n, f = archimedeanCharacter₂ w t n := by
  have key {𝕜 : Type} [RCLike 𝕜] (e : w.Completion ≃+* 𝕜) (c : Continuous e.symm) :
      ∃ l : 𝕜 →L[ℝ] ℝ, ∀ (u : w.Completionˣ) y, e u = NormedSpace.exp y → f u = Circle.exp (l y) := by
    let g (y : 𝕜) : w.Completionˣ := .mk0 (e.symm (NormedSpace.exp y)) (by simpa using (NormedSpace.isUnit_exp y).ne_zero)
    have h (x y) : g (x + y) = g x * g y := Units.ext (by simp [g, NormedSpace.exp_add])
    obtain ⟨l, h⟩ := exists_linear ⟨f ∘ g, by simp [g], by simp [h]⟩
      (f.continuous.comp (Units.isEmbedding_val₀.continuous_iff.2 (c.comp NormedSpace.exp_continuous)))
    exact ⟨l, fun u y k => .trans (congrArg f (Units.ext (by simp [g, ← k]))) (h y)⟩
  rcases w.isReal_or_isComplex with r | r
  · obtain ⟨l, h⟩ := key (ringEquivRealOfIsReal r) (isometryEquivRealOfIsReal r).symm.continuous
    obtain ⟨n, hn⟩ : ∃ n : ℤ, f (-1) = archimedeanCharacter₂ w (l 1) n (-1) := by
      rcases mul_self_eq_one_iff.1 (show (f (-1) : ℂ) * f (-1) = 1 by simp [← Circle.coe_mul, ← map_mul]) with e | e
      exacts [⟨0, Circle.ext (by rw [e]; simp [waveAt_apply, unitaryComplexCharacter])⟩, ⟨1, Circle.ext (by rw [e]; simp [waveAt_apply, unitaryComplexCharacter])⟩]
    have pos (u : w.Completionˣ) (p : 0 < ringEquivRealOfIsReal r u) : f u = archimedeanCharacter₂ w (l 1) n u := Circle.ext (by
      obtain ⟨y, e⟩ : ∃ y, extensionEmbeddingOfIsReal r u = Real.exp y := ⟨_, (Real.exp_log p).symm⟩
      rw [h u y (Real.exp_eq_exp_ℝ ▸ e), waveAt_apply, ← extensionEmbeddingOfIsReal_apply r, e, Complex.ofReal_exp, unitaryChar_exp]
      congr 2
      simpa [mul_comm] using l.map_smul y 1)
    refine ⟨l 1, n, ContinuousMonoidHom.ext fun u => ?_⟩
    rcases (show ringEquivRealOfIsReal r u ≠ 0 by simp).lt_or_gt with p | p
    · rw [← neg_neg u, ← neg_one_mul, map_mul, map_mul, hn, pos (-u) (by simpa using p)]
    · exact pos u p
  · obtain ⟨l, h⟩ := key (ringEquivComplexOfIsComplex r) (isometryEquivComplexOfIsComplex r).symm.continuous
    rw [← Complex.exp_eq_exp_ℂ] at h
    have e (z : ℂ) : l z = l 1 * z.re + l .I * z.im := by
      rw [mul_comm, mul_comm _ z.im, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]; simp
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 ((h 1 (2 * π * .I) (by simp)).symm.trans (map_one f))
    rw [e] at hn
    have hn : l .I = n := by simpa using hn
    refine ⟨l 1, n, ContinuousMonoidHom.ext fun u => Circle.ext ?_⟩
    obtain ⟨y, k⟩ : ∃ y : ℂ, extensionEmbedding w u = y.exp := ⟨_, (Complex.exp_log (by simp)).symm⟩
    rw [h u y k, waveAt_apply, k, unitaryChar_exp, e, hn]

/-- `-(Valued.v u.1).log`, as used in `HeckeCharacters₂.ord_mul`, `HeckeCharacters₂.ord_eq_zero`. -/
def ord (u : (v.adicCompletion K)ˣ) : ℤ := -(Valued.v u.1).log

theorem valued_eq (u : (v.adicCompletion K)ˣ) : Valued.v u.1 = WithZero.exp (-ord u) := by simp [ord]

theorem ord_mul (a b : (v.adicCompletion K)ˣ) : ord (a * b) = ord a + ord b := by simp [ord, WithZero.log_mul, add_comm]

theorem ord_eq_zero {u : (v.adicCompletion K)ˣ} (h : ‖u.1‖ = 1) : ord u = 0 := by
  simp [ord, Valued.toNormedField.norm_eq_one_iff.1 h]

theorem exists_uniformizer (v : Place K) : ∃ ϖ : (v.adicCompletion K)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) :=
  (v.valuedAdicCompletion_surjective K _).elim fun ϖ h => ⟨.mk0 ϖ fun z => WithZero.exp_ne_zero (h.symm.trans (by simp [z])), h⟩

theorem valued_algebraMap (v : Place K) (a : K) : Valued.v (algebraMap K (v.adicCompletion K) a) = v.valuation K a :=
  v.valuedAdicCompletion_eq_valuation' a

theorem coprime_iff : IsCoprime v.asIdeal 𝔪 ↔ ¬v.asIdeal ∣ 𝔪 := by
  rw [Ideal.isCoprime_iff_codisjoint, Ideal.dvd_iff_le, v.isMaximal.1.not_le_iff_codisjoint]

theorem finite_pow {M : Type} [Monoid M] (c : Place K → M) (h : 𝔞 ≠ ⊥) : HasFiniteMulSupport fun v => c v ^ multiplicity v.asIdeal 𝔞 :=
  (Ideal.finite_factors h).subset fun v n => dvd_of_multiplicity_pos (Nat.pos_of_ne_zero fun z => n (by simp [z]))

variable (c : Place K → Circle)

/-- `∏ᶠ v, c v ^ multiplicity v.asIdeal 𝔞`, as used in `HeckeCharacters₂.onIdeals_mul`, `HeckeCharacters₂.onIdeals_self`. -/
def onIdeals (𝔞 : Ideal (𝓞 K)) : Circle := ∏ᶠ v, c v ^ multiplicity v.asIdeal 𝔞

theorem onIdeals_mul (a : 𝔞 ≠ ⊥) (b : 𝔟 ≠ ⊥) : onIdeals c (𝔞 * 𝔟) = onIdeals c 𝔞 * onIdeals c 𝔟 :=
  (finprod_congr fun v => by rw [multiplicity_mul v.prime (.of_prime_left v.prime (mul_ne_zero a b)), pow_add]).trans
    (finprod_mul_distrib (finite_pow c a) (finite_pow c b))

theorem onIdeals_self : onIdeals c v.asIdeal = c v := by
  rw [onIdeals, finprod_eq_single _ v, multiplicity_self (.of_prime_left v.prime v.ne_bot), pow_one]
  intro w n
  rw [(multiplicity_eq_zero (.of_prime_left w.prime v.ne_bot)).2 fun d =>
    n (HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq w.prime v.prime).1 d)), pow_zero]

/-- Construction for characters used in `HeckeCharacters₂.onIdeles_diag`, `HeckeCharacters₂.onIdeles_apply`. -/
def onIdeles : Idele K →ₜ* Circle :=
  have h (x : Idele K) : HasFiniteMulSupport fun v => c v ^ ord (fin v x) :=
    (eventually_unit x).mono (q := fun v => c v ^ ord (fin v x) = 1) fun v h => by simp [ord_eq_zero h]
  let f : Idele K →* Circle := .mk' (fun x => ∏ᶠ v, c v ^ ord (fin v x)) fun x y => by
    simp only [map_mul, ord_mul, zpow_add, finprod_mul_distrib (h x) (h y)]
  ⟨f, continuous_of_continuousAt_one f (EventuallyEq.continuousAt (y := 1)
    (units_nhds.mono fun x h => by simp [f, ord_eq_zero (h _)]))⟩

theorem onIdeles_apply (x) : onIdeles c x = ∏ᶠ v, c v ^ ord (fin v x) := rfl

theorem onIdeles_diag {a : 𝓞 K} {x : Kˣ} (e : x.1 = a) : onIdeles c (diag x) = onIdeals c (.span {a}) := finprod_congr fun v => by
  rw [ord, fin_diag, valued_algebraMap, e, v.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (RingOfIntegers.coe_ne_zero_iff.1 (e.symm.trans_ne x.ne_zero))]
  simp

theorem exists_hecke (χ : Idele K →ₜ* Circle) (triv : ∀ a, χ (diag a) = 1) : ∃ ψ : Hecke K,
    (∀ v ϖ, IsCoprime v.asIdeal ψ.𝔪 → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → χ (atFin v ϖ) = ψ.χ v.asIdeal) ∧
      ∀ v, (∀ u, Valued.v u.val = 1 → χ (atFin v u) = 1) ↔ IsCoprime v.asIdeal ψ.𝔪 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place K), ∀ v, v ∉ S ↔ ∀ u, Valued.v u.val = 1 → χ (atFin v u) = 1 := by
    obtain ⟨S, r, pos, h⟩ := exists_level χ
    suffices ∀ v ∉ S, ∀ u, Valued.v u.val = 1 → χ (atFin v u) = 1 from
      ⟨S.filter fun v => ¬∀ u, Valued.v u.val = 1 → χ (atFin v u) = 1, fun v => by have := this v; rw [Finset.mem_filter]; tauto⟩
    refine fun v n u e => h _ (by simp) (fun v' => ?_) fun v' m => by simpa [fin_ne (ne_of_mem_of_not_mem m n)]
    rcases eq_or_ne v' v with rfl | k
    exacts [by rwa [fin_self, Valued.toNormedField.norm_eq_one_iff], by simp [fin_ne k]]
  choose ϖ hϖ using exists_uniformizer (K := K)
  let c (v) := χ (atFin v (ϖ v))
  have unram (v) (n : v ∉ S) (u) : χ (atFin v u) = c v ^ ord u := by
    rw [← map_zpow, ← map_zpow, ← div_eq_one, ← map_div, ← map_div]
    exact (hS v).1 n _ (by simp [hϖ, valued_eq u, ← WithZero.exp_zsmul])
  have (v : Place K) : ∃ k, ∀ (a : 𝓞 K) (x : Kˣ), x.1 = a → a - 1 ∈ v.asIdeal ^ (k + 1) →
      χ (atFin v (fin v (diag x))) = 1 ∧ ‖(fin v (diag x)).1‖ = 1 := by
    obtain ⟨r, pos, h⟩ := exists_radius χ v
    obtain ⟨k, lt⟩ := exists_pow_lt_of_lt_one pos (Valued.toNormedField.norm_lt_one_iff.2 ((hϖ v).trans_lt (by decide)))
    refine ⟨k, fun a x e m => h _ (lt.trans_le' ?_)⟩
    rw [← norm_pow, Valued.toNormedField.norm_le_iff, fin_diag, ← map_one (algebraMap K _), ← map_sub, valued_algebraMap, e,
      map_pow, hϖ, ← WithZero.exp_nsmul]
    exact (v.valuation_of_algebraMap (a - 1)).trans_le
      (by simpa using (v.intValuation_le_pow_iff_mem _ _).2 (Ideal.pow_le_pow_right k.le_succ m))
  choose k hk using this
  choose t n hw using fun w => exists_archimedeanCharacter₂ (χ.comp ⟨atInf w, continuous_atInf w⟩)⁻¹
  let 𝔪 := ∏ v ∈ S, v.asIdeal ^ (k v + 1)
  have cop (v : Place K) : IsCoprime v.asIdeal 𝔪 ↔ v ∉ S := by
    simp [coprime_iff, 𝔪, v.prime.dvd_finsetProd_iff, v.prime.dvd_pow_iff_dvd, prime_dvd_prime_iff_eq, HeightOneSpectrum.prime,
      ← HeightOneSpectrum.ext_iff]
  refine ⟨{
    χ.toFun 𝔞 := if 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔪 then onIdeals c 𝔞 else 0
    χ.map_zero' := by simp
    χ.map_one' := by simpa [(coprime_top 𝔪).symm] using onIdeals_mul c top_ne_bot top_ne_bot
    χ.map_mul' a b := by
      have := onIdeals_mul c (𝔞 := a) (𝔟 := b)
      simp only [ne_eq, Ideal.mul_eq_bot, IsCoprime.mul_left_iff]
      grind [Circle.coe_mul]
    𝔪, t, n
    ne_bot := Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot
    norm_eq 𝔞 h c := by simp [h, c]
    eq_zero 𝔞 h := by simp [h]
    principal a h m := ?_ }, fun v u p e => ?_, fun v => ((cop v).trans (hS v)).symm⟩
  · let x : Kˣ := .mk0 a (by simpa)
    refine (ite_eq_left ⟨by simpa, Ideal.isCoprime_iff_exists.2
      ⟨a, Ideal.mem_span_singleton_self a, _, 𝔪.neg_mem m, by ring⟩⟩).trans (.trans (congrArg _ ?_) ((prod_archimedeanCharacter₂ t n x).trans arch_eq))
    have e : ∏ᶠ v, χ (atFin v (fin v (diag x))) = onIdeles c (diag x) := finprod_congr fun v => by
      by_cases s : v ∈ S
      · obtain ⟨p, q⟩ := hk v a x rfl (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ s) m)
        rw [p, ord_eq_zero q, zpow_zero]
      · exact unram v s _
    rw [← onIdeles_diag c (x := x) rfl, ← e, eq_inv_of_mul_eq_one_right ((eq_prod χ _).symm.trans (triv x)), ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w _ => congr($(hw w) _)
  · refine .trans ?_ (ite_eq_left ⟨v.ne_bot, p⟩).symm
    simp [unram v ((cop v).1 p) u, onIdeals_self, ord, e]

theorem exists_fraction {N : 𝓞 K} (m : N ∈ 𝔪) (n : N ≠ 0) {a : K}
    (h : ∀ v : Place K, v.asIdeal ∣ 𝔪 → v.valuation K (a - 1) ≤ v.valuation K N) :
    ∃ b y : 𝓞 K, b ≠ 0 ∧ b - 1 ∈ 𝔪 ∧ y - 1 ∈ 𝔪 ∧ a * b = y := by
  rcases eq_or_ne 𝔪 ⊤ with rfl | top
  · obtain ⟨y, b, b0, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) a
    have b0 := nonZeroDivisors.ne_zero b0
    exact ⟨b, y, b0, trivial, trivial, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.2 b0)⟩
  let D : Ideal (𝓞 K) := (LinearMap.range (Algebra.linearMap (𝓞 K) K)).comap (LinearMap.toSpanSingleton _ _ ((a - 1) / N))
  have : D ⊔ 𝔪 = ⊤ := by
    by_contra k
    obtain ⟨𝔭, max, le⟩ := Ideal.exists_le_maximal _ k
    let v : Place K := ⟨𝔭, max.isPrime, NeZero.ne 𝔭⟩
    obtain ⟨x, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer ((a - 1) / N)
      (by rw [map_div₀]; exact div_le_one_of_le₀ (h v (Ideal.dvd_iff_le.2 (le_sup_right.trans le))) zero_le)
    exact d.2 (le (Ideal.mem_sup_left ⟨x, e.symm.trans (mul_comm ..)⟩))
  obtain ⟨b, ⟨x, e : (x : K) = b * ((a - 1) / N)⟩, y, my, s⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 this)
  have mb : b - 1 ∈ 𝔪 := by simpa [← s]
  refine ⟨b, b + x * N, fun z => top ((Ideal.eq_top_iff_one _).2 (by simpa [z] using mb)), mb,
    add_sub_right_comm b _ 1 ▸ add_mem mb (𝔪.mul_mem_left x m), ?_⟩
  change _ = (b : K) + x * N
  rw [e, mul_assoc, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.2 n)]
  ring

theorem exists_idelic (ψ : Hecke K) : ∃ χ : Idele K →ₜ* Circle, (∀ a, χ (diag a) = 1) ∧
    (∀ v u, IsCoprime v.asIdeal ψ.𝔪 → χ (atFin v u) = ψ.χ v.asIdeal ^ ord u) ∧ ∀ w u, χ (atInf w u) = (archimedeanCharacter₂ w (ψ.t w) (ψ.n w) u)⁻¹ := by
  have (v : Place K) (h : IsCoprime v.asIdeal ψ.𝔪) : ∃ c : Circle, c = ψ.χ v.asIdeal :=
    ⟨⟨_, mem_sphere_zero_iff_norm.2 (ψ.norm_eq _ v.ne_bot h)⟩, rfl⟩
  choose! c hc using this
  let f (x) := onIdeles c x / ∏ w, archimedeanCharacter₂ w (ψ.t w) (ψ.n w) (inf w x)
  have mul (x y) : f (x * y) = f x * f y := by simp only [f, map_mul, Finset.prod_mul_distrib, mul_div_mul_comm]
  have ray {a : 𝓞 K} {x : Kˣ} (e : x.1 = a) (m : a - 1 ∈ ψ.𝔪) : f (diag x) = 1 := by
    have a0 : a ≠ 0 := RingOfIntegers.coe_ne_zero_iff.1 (e.symm.trans_ne x.ne_zero)
    have n : Ideal.span {a} ≠ ⊥ := by simpa
    have p : IsCoprime (.span {a}) ψ.𝔪 := Ideal.isCoprime_iff_exists.2 ⟨a, Ideal.mem_span_singleton_self a, _, ψ.𝔪.neg_mem m, by ring⟩
    refine div_eq_one.2 (Circle.ext ?_)
    rw [prod_archimedeanCharacter₂, e, ← ψ.eq_arch a0 m, ← Ideal.finprod_heightOneSpectrum_pow_multiplicity n, map_finprod _ (finite_pow _ n),
      onIdeles_diag c e]
    refine (map_finprod Circle.coeHom (finite_pow c n)).trans (finprod_congr fun v => ?_)
    rcases (multiplicity v.asIdeal (.span {a})).eq_zero_or_pos with z | z
    · simp [z]
    · simp [hc v (p.of_isCoprime_of_dvd_left (dvd_of_multiplicity_pos z))]
  obtain ⟨N, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ψ.ne_bot
  have pos (v : Place K) : 0 < ‖algebraMap K (v.adicCompletion K) N‖ := by simpa
  let U : Subgroup (Idele K) := ⨅ v : {v : Place K // v.asIdeal ∣ ψ.𝔪}, (near _ (pos v)).toSubgroup.comap (fin v.1)
  obtain ⟨k, hk⟩ := exists_extend (A := U) (B := IdeleClassGroup (𝓞 K) K) ((QuotientGroup.mk' _).comp U.subtype)
      (.comp (.mk' f mul) U.subtype) (by
    rintro ⟨x, u⟩ e
    obtain ⟨a, rfl⟩ := (QuotientGroup.eq_one_iff (N := (diag (K := K)).range) x).1 e
    obtain ⟨b, y, b0, mb, my, e⟩ := exists_fraction m n (a := a) fun v d => by
      rw [← valued_algebraMap, ← valued_algebraMap, ← Valued.toNormedField.norm_le_iff, map_sub, map_one]
      exact (Subgroup.mem_iInf.1 u ⟨v, d⟩).2.le
    let x : Kˣ := .mk0 b (by simpa)
    have := ray (x := a * x) e my
    rwa [map_mul, mul, ray (x := x) rfl mb, mul_one] at this)
  let χ := k.comp (QuotientGroup.mk' _)
  have eq (x) (m : x ∈ U) : χ x = f x := hk ⟨x, m⟩
  have cont : Continuous f := (onIdeles c).continuous.div'
    (continuous_finsetProd _ fun w _ => (archimedeanCharacter₂ w _ _).continuous.comp (continuous_inf w))
  have op : IsOpen (U : Set (Idele K)) := by
    have : Finite {v : Place K // v.asIdeal ∣ ψ.𝔪} := Ideal.finite_factors ψ.ne_bot
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun v => (near _ (pos v)).isOpen.preimage (continuous_fin v.1)
  refine ⟨⟨χ, continuous_of_continuousAt_one χ (cont.continuousAt.congr_of_eventuallyEq (mem_of_superset (op.mem_nhds U.one_mem) eq))⟩,
    fun a => (congrArg k ((QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩)).trans k.map_one, fun v u p => ?_, fun w u => ?_⟩
  · change (χ _ : ℂ) = _
    rw [eq _ (Subgroup.mem_iInf.2 fun v' => by
      rw [Subgroup.mem_comap, fin_ne fun e : v'.1 = v => coprime_iff.1 p (e ▸ v'.2)]; exact one_mem _)]
    simp only [f, onIdeles_apply]
    rw [finprod_eq_single _ v fun v' n => by simp [fin_ne n, ord]]
    simp [hc v p]
  · refine (eq _ (Subgroup.mem_iInf.2 fun v => by rw [Subgroup.mem_comap, fin_atInf]; exact one_mem _)).trans ?_
    simp only [f, onIdeles_apply]
    rw [Fintype.prod_eq_single w fun w' n => by simp [inf_ne n]]
    simp [ord]

/-- `χ.comp ⟨QuotientGroup.mk' _, continuous_quot_mk⟩`, as used in `HeckeCharacters₂.pull_diag`, `HeckeCharacters₂.Matches`. -/
def pull (χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle) : Idele K →ₜ* Circle := χ.comp ⟨QuotientGroup.mk' _, continuous_quot_mk⟩

theorem pull_diag (χ) (a : Kˣ) : pull χ (diag a) = 1 := (congrArg χ ((QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩)).trans (map_one χ)

theorem ext_uniformizer {χ χ' : Idele K →ₜ* Circle} (a : ∀ a, χ (diag a) = 1) (b : ∀ a, χ' (diag a) = 1) (n : 𝔪 ≠ ⊥)
    (h : ∀ v ϖ, IsCoprime v.asIdeal 𝔪 → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → χ (atFin v ϖ) = χ' (atFin v ϖ)) (x) : χ x = χ' x := by
  refine mul_inv_eq_one.1 (eq_one (χ * χ'⁻¹) (fun x => mul_inv_eq_one.2 ((a x).trans (b x).symm)) (Ideal.finite_factors n).toFinset
    (fun v p u => mul_inv_eq_one (a := χ _) (b := χ' _) |>.2 ?_) x)
  have p := coprime_iff.2 fun d => p ((Ideal.finite_factors n).mem_toFinset.2 d)
  obtain ⟨ϖ, e⟩ := exists_uniformizer v
  simpa [h v ϖ p e] using h v (u * ϖ ^ (1 - ord u)) p (by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, e, valued_eq u, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    congr 1; simp; ring)

theorem sameCharacters : SameCharacters := fun K _ _ => by
  intro Same
  have key (ψ : Hecke K) : ∃ χ, Same χ ψ ∧ (∀ χ', Same χ' ψ → χ' = χ) ∧ ∀ w u, pull χ (atInf w u) = (archimedeanCharacter₂ w (ψ.t w) (ψ.n w) u)⁻¹ := by
    obtain ⟨χ, triv, f, i⟩ := exists_idelic ψ
    let χ' : IdeleClassGroup (𝓞 K) K →ₜ* Circle :=
      ⟨QuotientGroup.lift _ χ.toMonoidHom fun _ ⟨a, e⟩ => e ▸ triv a, χ.continuous.quotient_lift _⟩
    have same : Same χ' ψ := fun v ϖ p e => (f v ϖ p).trans (by simp [ord, e])
    exact ⟨χ', same, fun η s => ContinuousMonoidHom.ext <| QuotientGroup.mk_surjective.forall.2 <|
      ext_uniformizer (pull_diag η) triv ψ.ne_bot fun v ϖ p e => Circle.ext ((s v ϖ p e).trans (same v ϖ p e).symm), i⟩
  refine ⟨fun χ => (exists_hecke _ (pull_diag χ)).imp fun ψ h => ⟨h.1, fun v => (h.2 v).1⟩,
    fun ψ => (key ψ).imp fun χ h => ⟨h.1, h.2.1⟩, fun χ ψ s => ?_⟩
  obtain ⟨_, -, e, i⟩ := key ψ
  obtain rfl := e χ s
  have e (w) (u : w.Completionˣ) (h : ‖u.1‖ = 1) : pull χ (atInf w u) = 1 ↔ extensionEmbedding w u ^ ψ.n w = 1 := by
    rw [i, inv_eq_one, ← Circle.coe_eq_one, waveAt_apply, unitaryComplexCharacter, (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _), h]
    simp
  refine ⟨fun r w u c h => (e w u h).2 (by simp [r w c]), fun h w c => by_contra fun n => ?_⟩
  obtain ⟨u, k⟩ := surjective_extensionEmbedding_of_isComplex c (Circle.exp (π / ψ.n w))
  have one : ‖u‖ = 1 := by rw [← (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _), k, Circle.norm_coe]
  have u0 : u ≠ 0 := norm_ne_zero_iff.1 (one ▸ one_ne_zero)
  have := (e w (.mk0 u u0) one).1 (h w _ c one)
  rw [Units.val_mk0, k, ← Circle.coe_zpow, ← Circle.exp_intCast_mul, mul_div_cancel₀ _ (by simpa), Circle.coe_eq_one] at this
  exact Circle.exp_pi_ne_one this

end GaussianFoundations.HeckeCharacters₂
