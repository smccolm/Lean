-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.Basic

noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Ideal

variable {K : Type} [Field K] [NumberField K] {𝔞 𝔟 𝔪 𝔫 : Ideal (𝓞 K)} {a b : 𝓞 K}

omit [NumberField K] in
theorem coprime_span : IsCoprime (span {a}) 𝔪 ↔ ∃ b, a * b - 1 ∈ 𝔪 := by
  simp only [isCoprime_iff_exists, mem_span_singleton]
  refine ⟨fun ⟨_, ⟨b, rfl⟩, m, h, e⟩ => ⟨b, by simpa [← e]⟩, fun ⟨b, h⟩ => ⟨_, ⟨b, rfl⟩, _, 𝔪.neg_mem h, by ring⟩⟩

omit [NumberField K] in
theorem coprime_of_sub (h : a - 1 ∈ 𝔪) : IsCoprime (span {a}) 𝔪 := coprime_span.2 ⟨1, by simpa⟩

omit [NumberField K] in
theorem mul_sub_one (h : a - 1 ∈ 𝔪) (k : b - 1 ∈ 𝔪) : a * b - 1 ∈ 𝔪 := by simpa using 𝔪.mul_sub_mul_mem h k

theorem finite_ge (h : 𝔪 ≠ ⊥) : {I | 𝔪 ≤ I}.Finite :=
  (finite_setOfPred_absNorm_le 𝔪.absNorm).subset fun _ le =>
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.1 h)) (absNorm_dvd_absNorm_of_le le)

theorem exists_lift (c : IsCoprime (span {a}) 𝔫) (h : 𝔪 ≠ ⊥) (le : 𝔪 ≤ 𝔫) : ∃ n ∈ 𝔫, IsCoprime (span {a + n}) 𝔪 := by
  classical
  let s := {I ∈ (finite_ge h).toFinset | IsCoprime (span {a}) I}
  obtain ⟨b, m⟩ := coprime_span.1 (IsCoprime.prod_right (t := s) fun I k => (Finset.mem_filter.1 k).2)
  have mem {I} (l : 𝔪 ≤ I) (c : IsCoprime (span {a}) I) : a * b - 1 ∈ I :=
    le_of_dvd (Finset.dvd_prod_of_mem _ (by simp [s, l, c])) m
  refine ⟨_, mem le c, coprime_of_no_prime_ge fun P k l p => ?_⟩
  rw [span_singleton_le_iff_mem] at k
  have : a ∉ P := fun i => p.one_notMem ((P.sub_mem_iff_right (P.mul_mem_right b i)).1 ((P.add_mem_iff_right i).1 k))
  obtain ⟨y, i, hi, e⟩ := (p.isMaximal (ne_bot_of_le_ne_bot h l)).exists_inv this
  exact this ((P.add_mem_iff_left (mem l (coprime_span.2 ⟨y, by simpa [← e, mul_comm]⟩))).1 k)

theorem exists_partner (h : 𝔞 ≠ ⊥) (c : IsCoprime 𝔞 𝔫) (k : 𝔪 ≠ ⊥) (le : 𝔪 ≤ 𝔫) :
    ∃ a 𝔟, a ≠ 0 ∧ a - 1 ∈ 𝔫 ∧ IsCoprime 𝔟 𝔪 ∧ 𝔞 * 𝔟 = span {a} := by
  wlog t : 𝔪 ≠ ⊤
  · obtain ⟨P, b, t⟩ := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.1 (RingOfIntegers.not_isField K)
    obtain ⟨a, 𝔟, x, y, z, e⟩ := this h c (inf_ne_bot_of_ne_bot k b.ne') (inf_le_left.trans le) (by simp [t.ne])
    exact ⟨a, 𝔟, x, y, (coprime_inf.1 z).1, e⟩
  obtain ⟨a, e⟩ := IsDedekindDomain.exists_sup_span_eq (le_of_dvd (dvd_mul_right 𝔞 𝔪)) (mul_ne_zero h k)
  obtain ⟨𝔟, f⟩ := dvd_iff_le.2 (le_sup_right.trans_eq e)
  have d : IsCoprime 𝔟 𝔪 := (isCoprime_iff_sup_eq.2 (mul_left_cancel₀ h (by rw [Ideal.mul_sup, ← f, e, mul_top]))).symm
  obtain ⟨b, m⟩ := coprime_span.1 (f ▸ c.mul_left (coprime_mono d le))
  obtain ⟨n, hn, d'⟩ := exists_lift (a := b) (coprime_span.2 ⟨a, mul_comm a b ▸ m⟩) k le
  have g : 𝔞 * (𝔟 * span {b + n}) = span {a * (b + n)} := by rw [← mul_assoc, ← f, span_singleton_mul_span_singleton]
  refine ⟨_, _, fun z => t ?_, by convert 𝔫.add_mem m (𝔫.mul_mem_left a hn) using 1; ring, d.mul_left d', g⟩
  have := d.mul_left d'
  rwa [(mul_eq_bot.1 (g.trans (span_singleton_eq_bot.2 z))).resolve_left h, isCoprime_iff_sup_eq, bot_sup_eq] at this

omit [NumberField K] in
theorem ne_bot_of_mul (e : 𝔞 * 𝔟 = span {a}) (h : a ≠ 0) : 𝔞 ≠ ⊥ ∧ 𝔟 ≠ ⊥ := by
  simpa only [← span_singleton_eq_bot (x := a), ne_eq, ← e, mul_eq_bot, not_or] using h

theorem exists_ratio {𝔠 : Ideal (𝓞 K)} {x} (e : 𝔠 * 𝔞 = span {a}) (f : 𝔠 * 𝔟 = span {b}) (h : a ≠ 0) (m : x ∈ 𝔞) :
    ∃ y, a * y = b * x ∧ span {y} * 𝔞 = span {x} * 𝔟 := by
  have : span {a} * 𝔟 = span {b} * 𝔞 := by rw [← e, ← f]; ring
  obtain ⟨y, -, g⟩ := mem_span_singleton_mul.1 (this ▸ mul_mem_mul (mem_span_singleton_self b) m)
  refine ⟨y, g, mul_left_cancel₀ (ne_bot_of_mul e h).1 ?_⟩
  rw [mul_left_comm, e, mul_left_comm, f]
  simp only [span_singleton_mul_span_singleton, mul_comm y, g, mul_comm x]

variable (ψ : Hecke K)

/-- `ψ.χ (span {a}) / arch ψ.t ψ.n (a : K)`, as used in `Statement.Hecke.fin_eq`, `Statement.Hecke.finitePart_mul₃`. -/
def raw (a : 𝓞 K) : ℂ := ψ.χ (span {a}) / arch ψ.t ψ.n (a : K)

theorem finitePart_mul₃ : ψ.raw (a * b) = ψ.raw a * ψ.raw b := by
  simp only [raw, ← span_singleton_mul_span_singleton, map_mul]; ring

theorem finitePart_eq_one (h : a ≠ 0) : ψ.raw a = 1 ↔ ψ.χ (span {a}) = arch ψ.t ψ.n (a : K) :=
  div_eq_one_iff_eq (arch_ne_zero (by simpa using h))

theorem auxiliaryMap_congr (ha : a ≠ 0) (hb : b ≠ 0) (m : a - b ∈ ψ.𝔪) : ψ.raw a = ψ.raw b := by
  wlog h : IsCoprime (span {b}) ψ.𝔪
  · by_cases k : IsCoprime (span {a}) ψ.𝔪
    · exact (this ψ hb ha (by simpa using ψ.𝔪.neg_mem m) k).symm
    · simp [raw, ψ.eq_zero _ h, ψ.eq_zero _ k]
  obtain ⟨c, hc, k⟩ : ∃ c ≠ 0, b * c - 1 ∈ ψ.𝔪 := by
    obtain ⟨c, k⟩ := coprime_span.1 h
    obtain rfl | hc := eq_or_ne c 0
    exacts [⟨1, one_ne_zero, by simp [ψ.𝔪.eq_top_iff_one.2 (by simpa using k)]⟩, ⟨c, hc, k⟩]
  have k' : a * c - 1 ∈ ψ.𝔪 := by convert ψ.𝔪.add_mem k (ψ.𝔪.mul_mem_left c m) using 1; ring
  have x := (ψ.finitePart_eq_one (mul_ne_zero hb hc)).2 (ψ.eq_arch (mul_ne_zero hb hc) k)
  have y := (ψ.finitePart_eq_one (mul_ne_zero ha hc)).2 (ψ.eq_arch (mul_ne_zero ha hc) k')
  rw [finitePart_mul₃] at x y
  grind

open Classical in
/-- `ψ.raw (if a = 0 then ψ.𝔪.absNorm else a)`, as used in `Statement.Hecke.fin_eq`, `Statement.Hecke.fin_mul`. -/
def fin (a : 𝓞 K) : ℂ := ψ.raw (if a = 0 then ψ.𝔪.absNorm else a)

theorem fin_eq (h : a ≠ 0) : ψ.fin a = ψ.raw a := by simp [fin, h]

theorem fin_congr (m : a - b ∈ ψ.𝔪) : ψ.fin a = ψ.fin b := by
  have := ψ.absNorm_pos.ne'
  have n := ψ.𝔪.absNorm_mem
  apply ψ.auxiliaryMap_congr <;> split_ifs <;> simp_all [Submodule.sub_mem]

theorem fin_mul (a b : 𝓞 K) : ψ.fin (a * b) = ψ.fin a * ψ.fin b := by
  have this (a : 𝓞 K) : ∃ c ≠ 0, a - c ∈ ψ.𝔪 := by
    obtain rfl | h := eq_or_ne a 0
    exacts [⟨ψ.𝔪.absNorm, Nat.cast_ne_zero.2 ψ.absNorm_pos.ne', by simpa using ψ.𝔪.absNorm_mem⟩, ⟨a, h, by simp⟩]
  obtain ⟨⟨c, hc, x⟩, d, hd, y⟩ := And.intro (this a) (this b)
  rw [ψ.fin_congr x, ψ.fin_congr y, ψ.fin_congr (ψ.𝔪.mul_sub_mul_mem x y), ψ.fin_eq hc, ψ.fin_eq hd,
    ψ.fin_eq (mul_ne_zero hc hd), finitePart_mul₃]

@[simp] theorem fin_one : ψ.fin 1 = 1 := by simp [fin, raw]

theorem fin_mul_arch (h : a ≠ 0) : ψ.fin a * arch ψ.t ψ.n (a : K) = ψ.χ (span {a}) := by
  rw [ψ.fin_eq h, raw, div_mul_cancel₀ _ (arch_ne_zero (by simpa using h))]

theorem norm_fin_le (a) : ‖ψ.fin a‖ ≤ 1 := by
  rw [fin, raw, norm_div, norm_arch, div_one]
  exacts [ψ.norm_le _, by split_ifs <;> simp [ψ.ne_bot, absNorm_eq_zero_iff, *]]

theorem norm_fin (h : IsCoprime (span {a}) ψ.𝔪) : ‖ψ.fin a‖ = 1 := by
  obtain ⟨b, m⟩ := coprime_span.1 h
  have := congrArg (‖·‖) (ψ.fin_congr m)
  simp only [fin_mul, fin_one, norm_mul, norm_one] at this
  nlinarith [ψ.norm_fin_le a, ψ.norm_fin_le b, norm_nonneg (ψ.fin a)]

theorem fin_eq_zero (h : ¬IsCoprime (span {a}) ψ.𝔪) : ψ.fin a = 0 := by
  rw [fin, raw, ψ.eq_zero, zero_div]
  split_ifs
  · rw [isCoprime_iff_sup_eq, sup_eq_right.2 ψ.𝔪.span_singleton_absNorm_le]
    exact fun e => h (e ▸ coprime_top _)
  · exact h

theorem exists_extension (le : ψ.𝔪 ≤ 𝔫)
    (H : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (span {a}) ψ.𝔪 → a - 1 ∈ 𝔫 → ψ.χ (span {a}) = arch ψ.t ψ.n (a : K)) :
    ∃ φ : Hecke K, φ.𝔪 = 𝔫 ∧ φ.t = ψ.t ∧ φ.n = ψ.n ∧ ∀ 𝔞, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞 := by
  have ex {𝔞} (h : 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔫) := exists_partner h.1 h.2 ψ.ne_bot le
  have this (𝔞 : Ideal (𝓞 K)) : ∃ z : ℂ, (¬(𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔫) → z = 0) ∧
      ∀ a 𝔟, a ≠ 0 → a - 1 ∈ 𝔫 → IsCoprime 𝔟 ψ.𝔪 → 𝔞 * 𝔟 = span {a} → z = arch ψ.t ψ.n (a : K) / ψ.χ 𝔟 := by
    by_cases h : 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔫
    swap; exact ⟨0, fun _ => rfl, fun a 𝔟 x y _ e => (h ⟨(ne_bot_of_mul e x).1, (e ▸ coprime_of_sub y).of_mul_left_left⟩).elim⟩
    obtain ⟨a, 𝔟, x, y, z, e⟩ := ex h
    refine ⟨arch ψ.t ψ.n (a : K) / ψ.χ 𝔟, fun k => (k h).elim, fun a' 𝔟' x' y' z' e' => ?_⟩
    obtain ⟨c, 𝔠, hc, mc, -, f⟩ := exists_partner (ne_bot_of_mul e x).2 z ψ.ne_bot le_rfl
    obtain ⟨d, g, g'⟩ := exists_ratio e e' x (le_of_dvd (Dvd.intro _ f) (mem_span_singleton_self c))
    have md : d - 1 ∈ 𝔫 := by
      convert 𝔫.sub_mem (mul_sub_one y' (le mc)) (𝔫.mul_mem_left d y) using 1; linear_combination g
    have u := congrArg ψ.χ g'
    have v := congrArg (fun a : 𝓞 K => arch ψ.t ψ.n (a : K)) g
    simp only [map_mul] at u v
    rw [H d (right_ne_zero_of_mul (g ▸ mul_ne_zero x' hc)) (g' ▸ (coprime_of_sub mc).mul_left z').of_mul_left_left md,
      ψ.eq_arch hc mc] at u
    rw [div_eq_div_iff (ψ.ne_zero_iff.2 ⟨(ne_bot_of_mul e x).2, z⟩) (ψ.ne_zero_iff.2 ⟨(ne_bot_of_mul e' x').2, z'⟩)]
    apply mul_left_cancel₀ (arch_ne_zero (t := ψ.t) (n := ψ.n) (a := c) (by simpa using hc))
    linear_combination ψ.χ 𝔟 * v - arch ψ.t ψ.n (a : K) * u
  choose f zero val using this
  have prin (a : 𝓞 K) (h : a ≠ 0) (m : a - 1 ∈ 𝔫) : f (span {a}) = arch ψ.t ψ.n (a : K) := by
    simpa using val _ a ⊤ h m (coprime_top _).symm (mul_top _)
  refine ⟨⟨⟨⟨f, zero _ (by simp)⟩, by simpa using prin 1, fun I J => ?_⟩, 𝔫, ne_bot_of_le_ne_bot ψ.ne_bot le,
    fun 𝔞 h c => ?_, fun 𝔞 h => zero _ (by simp [h]), ψ.t, ψ.n, fun a h m => (prin a h m).trans arch_eq⟩,
    rfl, rfl, rfl, fun 𝔞 c => ?_⟩
  · change f _ = f _ * f _
    by_cases h : (I ≠ ⊥ ∧ IsCoprime I 𝔫) ∧ J ≠ ⊥ ∧ IsCoprime J 𝔫
    · obtain ⟨⟨a, 𝔟, x, y, z, e⟩, a', 𝔟', x', y', z', e'⟩ := And.intro (ex h.1) (ex h.2)
      rw [val _ _ _ x y z e, val _ _ _ x' y' z' e', val _ _ _ (mul_ne_zero x x') (mul_sub_one y y') (z.mul_left z')
        (by rw [mul_mul_mul_comm, e, e', span_singleton_mul_span_singleton])]
      simp only [map_mul]; ring
    · rw [zero _ (by simp only [ne_eq, mul_eq_bot, IsCoprime.mul_left_iff]; tauto),
        mul_eq_zero.2 ((not_and_or.1 h).imp (zero I) (zero J))]
  · obtain ⟨a, 𝔟, x, y, z, e⟩ := ex ⟨h, c⟩
    change ‖f _‖ = _
    rw [val _ _ _ x y z e, norm_div, norm_arch (by simpa using x), ψ.norm_eq _ (ne_bot_of_mul e x).2 z, div_one]
  · obtain rfl | h := eq_or_ne 𝔞 ⊥
    · rw [χ_bot, χ_bot]
    obtain ⟨a, 𝔟, x, y, z, e⟩ := exists_partner h c ψ.ne_bot le_rfl
    refine (val _ _ _ x (le y) z e).trans ?_
    rw [← ψ.eq_arch x y, ← e, map_mul, mul_div_cancel_right₀ _ (ψ.ne_zero_iff.2 ⟨(ne_bot_of_mul e x).2, z⟩)]

theorem exists_primitive : ∃ φ : Hecke K, φ.Primitive ∧ ψ.𝔪 ≤ φ.𝔪 ∧ φ.t = ψ.t ∧ φ.n = ψ.n ∧
    ∀ 𝔞, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞 := by
  obtain ⟨𝔫, ⟨le, H⟩, max⟩ := exists_maximal_of_wellFoundedGT (fun 𝔫 => ψ.𝔪 ≤ 𝔫 ∧ ∀ a : 𝓞 K, a ≠ 0 →
    IsCoprime (span {a}) ψ.𝔪 → a - 1 ∈ 𝔫 → ψ.χ (span {a}) = arch ψ.t ψ.n (a : K)) ⟨ψ.𝔪, le_rfl, fun _ h _ => ψ.eq_arch h⟩
  obtain ⟨φ, rfl, t, n, e⟩ := ψ.exists_extension le H
  refine ⟨φ, fun 𝔫 l k => max ⟨le.trans l, fun a h c m => ?_⟩ l, le, t, n, e⟩
  rw [← e _ c, k a h (coprime_mono c le) m, t, n]

end GaussianFoundations.Statement.Hecke
