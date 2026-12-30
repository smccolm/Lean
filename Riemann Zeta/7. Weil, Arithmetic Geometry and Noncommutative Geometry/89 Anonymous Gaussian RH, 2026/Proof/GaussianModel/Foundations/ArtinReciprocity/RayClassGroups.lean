-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ArtinReciprocity.Signs

namespace GaussianFoundations.Artin
open NumberField Ideal

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {r s : ℕ} {𝔞 𝔟 : Ideal (𝓞 F)} {a b : 𝓞 F}

/-- `𝔞.absNorm.Coprime r`, as used in `Artin.Ray.pow`, `Artin.away_iff`. -/
def Away (r : ℕ) (𝔞 : Ideal (𝓞 F)) : Prop := 𝔞.absNorm.Coprime r

theorem away_iff : Away r 𝔞 ↔ ∃ a ∈ 𝔞, (r : 𝓞 F) ∣ a - 1 := by
  rw [Away, ← Nat.isCoprime_iff_coprime]
  refine ⟨fun h => ?_, fun ⟨a, m, d⟩ => ?_⟩
  · obtain ⟨x, y, e⟩ := h.intCast (R := 𝓞 F)
    exact ⟨_, 𝔞.mul_mem_left x 𝔞.absNorm_mem, -y, by push_cast at e; linear_combination e⟩
  obtain ⟨y, e⟩ := dvd_norm_sub_one d
  exact .of_isCoprime_of_dvd_left ⟨1, -y, by linarith⟩ (absNorm_dvd_norm_of_mem m)

theorem away_iff_isCoprime : Away r 𝔞 ↔ IsCoprime 𝔞 (span {(r : 𝓞 F)}) := by
  simp [away_iff, isCoprime_iff_exists, ← eq_sub_iff_add_eq', mem_span_singleton, dvd_sub_comm]

theorem away_span (h : (r : 𝓞 F) ∣ a - 1) : Away r (span {a}) := away_iff.2 ⟨a, mem_span_singleton_self a, h⟩
theorem away_top : Away r (⊤ : Ideal (𝓞 F)) := by simp [Away]
theorem away_mul : Away r (𝔞 * 𝔟) ↔ Away r 𝔞 ∧ Away r 𝔟 := by simp only [Away, map_mul, Nat.coprime_mul_iff_left]
theorem Away.mul (h : Away r 𝔞) (k : Away r 𝔟) : Away r (𝔞 * 𝔟) := away_mul.2 ⟨h, k⟩
theorem Away.pow (h : Away r 𝔞) (n : ℕ) : Away r (𝔞 ^ n) := by rw [Away, map_pow]; exact h.pow_left n
theorem Away.mono (h : Away r 𝔞) (le : 𝔞 ≤ 𝔟) : Away r 𝔟 := h.of_dvd_left (absNorm_dvd_absNorm_of_le le)
theorem Away.dvd (h : Away s 𝔞) (d : r ∣ s) : Away r 𝔞 := h.of_dvd_right d
theorem Away.ne_bot (h : Away r 𝔞) (hr : 1 < r) : 𝔞 ≠ ⊥ := by rintro rfl; simp [Away, hr.ne'] at h

theorem Away.ne_zero (h : Away r (span {a})) (hr : 1 < r) : (a : F) ≠ 0 := by simpa using h.ne_bot hr

theorem away_relNorm {𝔞 : Ideal (𝓞 E)} : Away r (relNorm (𝓞 F) 𝔞) ↔ Away r 𝔞 := by rw [Away, absNorm_relNorm, Away]

theorem Away.notMem (h : Away r 𝔞) (t : 𝔞 ≠ ⊤) : (r : 𝓞 F) ∉ 𝔞 := fun m => by
  obtain ⟨a, k, d⟩ := away_iff.1 h
  exact t (𝔞.eq_top_iff_one.2 ((𝔞.sub_mem_iff_right k).1 (𝔞.mem_of_dvd d m)))

theorem away_natCast (h : s.Coprime r) : Away r (span {(s : 𝓞 F)}) := by
  rw [Away, absNorm_span_natCast]; exact h.pow_left _

variable {B C : Type*} [CommMonoid B] [CommMonoid C] {ψ : Ideal (𝓞 F) → B}

/-- Conditions for ray class groups with fields `one_lt`, `mul`, `ray`. See `Artin.Ray.top`. -/
structure Ray (r : ℕ) (ψ : Ideal (𝓞 F) → B) : Prop where
  one_lt : 1 < r
  mul {𝔞 𝔟 : Ideal (𝓞 F)} : Away r 𝔞 → Away r 𝔟 → ψ (𝔞 * 𝔟) = ψ 𝔞 * ψ 𝔟
  ray {a : 𝓞 F} : (r : 𝓞 F) ∣ a - 1 → Pos (a : F) → ψ (span {a}) = 1

theorem ray_absNorm (hr : 1 < r) : Ray r fun 𝔞 : Ideal (𝓞 F) => (𝔞.absNorm : ZMod r) where
  one_lt := hr
  mul _ _ := by simp
  ray {a} d p := by
    have : 0 < Algebra.norm ℤ a := by
      simpa [← Algebra.coe_norm_int] using p.norm (F := ℚ) ((away_span d).ne_zero hr) (Rat.castHom ℝ)
    rw [absNorm_span_singleton, Nat.cast_natAbs, abs_of_pos this, ← (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 (dvd_norm_sub_one d),
      Int.cast_one]

namespace Ray
variable (h : Ray r ψ)
include h

theorem top : ψ ⊤ = 1 := by simpa using h.ray (a := 1) (by simp) (by simp [Pos])

theorem pow (k : Away r 𝔞) (n : ℕ) : ψ (𝔞 ^ n) = ψ 𝔞 ^ n := by
  induction n with
  | zero => simpa using h.top
  | succ n ih => rw [pow_succ, h.mul (k.pow n) k, ih, pow_succ]

theorem mono (d : r ∣ s) (z : 0 < s) : Ray s ψ :=
  ⟨h.one_lt.trans_le (Nat.le_of_dvd z d), fun a b => h.mul (a.dvd d) (b.dvd d), fun e => h.ray ((Nat.cast_dvd_cast d).trans e)⟩

theorem comp (f : B →* C) : Ray r fun 𝔞 => f (ψ 𝔞) := ⟨h.one_lt, fun a b => by simp [h.mul a b], fun d p => by simp [h.ray d p]⟩

theorem prod {χ : Ideal (𝓞 F) → C} (k : Ray r χ) : Ray r fun 𝔞 => (ψ 𝔞, χ 𝔞) :=
  ⟨h.one_lt, fun a b => Prod.ext (h.mul a b) (k.mul a b), fun d p => Prod.ext (h.ray d p) (k.ray d p)⟩

variable (E) in
theorem relNorm : Ray r fun 𝔞 : Ideal (𝓞 E) => ψ (relNorm (𝓞 F) 𝔞) where
  one_lt := h.one_lt
  mul a b := by rw [map_mul, h.mul (away_relNorm.2 a) (away_relNorm.2 b)]
  ray {a} d p := by
    rw [relNorm_singleton]
    refine h.ray (dvd_intNorm_sub_one h.one_lt.le d) ?_
    rw [RingOfIntegers.coe_eq_algebraMap, Algebra.algebraMap_intNorm (L := E)]
    exact p.norm ((away_span d).ne_zero h.one_lt)

theorem congr (ha : Away r (span {a})) (d : (r : 𝓞 F) ∣ b - a) (p : Pos (a * b : F)) : ψ (span {a}) = ψ (span {b}) := by
  obtain ⟨_, m, x, hx⟩ := away_iff.1 ha
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 m
  obtain ⟨y, hy⟩ := d
  have k (b : 𝓞 F) (d : (r : 𝓞 F) ∣ b * (a * c ^ 2) - 1) (p : Pos (a * b : F)) : ψ (span {b}) * ψ (span {a * c ^ 2}) = 1 := by
    have w := away_span d
    have c0 : (c : F) ≠ 0 := fun e => w.ne_zero h.one_lt (by simp [e])
    rw [← span_singleton_mul_span_singleton, away_mul] at w
    rw [← h.mul w.1 w.2, span_singleton_mul_span_singleton]
    exact h.ray d fun φ => (mul_pos (p φ) (pos_sq c0 φ)).trans_eq (by simp; ring)
  exact left_inv_eq_right_inv (k a ⟨x * (a * c + 1), by grind⟩ (sq (a : F) ▸ pos_sq (ha.ne_zero h.one_lt)))
    ((mul_comm ..).trans (k b ⟨x * (a * c + 1) + y * a * c ^ 2, by grind⟩ p))

/-- Construction for ray class groups used in `Artin.Ray.isUnit`, `Artin.Ray.finite`. -/
def range : Submonoid B where
  carrier := ψ '' {𝔞 | Away r 𝔞}
  one_mem' := ⟨⊤, away_top, h.top⟩
  mul_mem' := by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, Away.mul a b, h.mul a b⟩

theorem isUnit (x : h.range) : IsUnit x := by
  obtain ⟨_, 𝔞, k, rfl⟩ := x
  obtain ⟨a, m, d⟩ := away_iff.1 k
  obtain ⟨𝔟, e⟩ := dvd_span_singleton.2 (𝔞.pow_mem_of_mem m 2 two_pos)
  have d2 := d.trans (sub_one_dvd_pow_sub_one a 2)
  have w := (away_mul.1 (e ▸ away_span d2)).2
  exact .of_mul_eq_one ⟨_, 𝔟, w, rfl⟩ (Subtype.ext ((h.mul k w).symm.trans (e ▸ h.ray d2 (pos_sq ((away_span d).ne_zero h.one_lt)))))

theorem finite : (h.range : Set B).Finite := by
  have : Finite (𝓞 F ⧸ span {(r : 𝓞 F)}) := finiteQuotientOfFreeOfNeBot _ (by have := h.one_lt; simp; omega)
  have fib {α β : Type} [Finite β] (f : α → β) (g : α → B) (S : Set α) (k : ∀ x ∈ S, (g '' {y | y ∈ S ∧ f y = f x}).Finite) :
      (g '' S).Finite :=
    ((Set.toFinite (f '' S)).biUnion (t := fun c => g '' {y | y ∈ S ∧ f y = c}) (Set.forall_mem_image.2 k)).subset
      fun _ ⟨x, m, e⟩ => Set.mem_biUnion ⟨x, m, rfl⟩ ⟨x, ⟨m, rfl⟩, e⟩
  have fin := fib (fun a : 𝓞 F => (Ideal.Quotient.mk (span {(r : 𝓞 F)}) a, fun φ : F →+* ℝ => SignType.sign (φ a)))
    (fun a => ψ (span {a})) {a | Away r (span {a})} fun a k => (Set.finite_singleton (ψ (span {a}))).subset <| by
      rintro _ ⟨b, ⟨_, e⟩, rfl⟩
      refine (h.congr k (mem_span_singleton.1 (Ideal.Quotient.eq.1 congr($e.1))) fun φ => ?_).symm
      have e : SignType.sign (φ b) = SignType.sign (φ a) := congr($e.2 φ)
      rw [← sign_eq_one_iff, map_mul, sign_mul, e, ← sign_mul, sign_eq_one_iff]
      exact mul_self_pos.2 ((map_ne_zero φ).2 (Away.ne_zero k h.one_lt))
  classical
  let cl (𝔞 : Ideal (𝓞 F)) := if z : 𝔞 = ⊥ then 1 else ClassGroup.mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero z⟩
  refine fib cl ψ _ fun 𝔞 (k : Away r 𝔞) => ?_
  obtain ⟨n, e⟩ : ∃ n, cl 𝔞 ^ (n + 1) = 1 := ⟨Nat.card (ClassGroup (𝓞 F)) - 1, by rw [Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one']⟩
  refine (fin.preimage (((h.isUnit ⟨_, 𝔞, k, rfl⟩).map h.range.subtype).pow n).mul_right_injective.injOn).subset ?_
  rintro _ ⟨𝔟, ⟨l : Away r 𝔟, c⟩, rfl⟩
  rw [pow_succ] at e; nth_rw 2 [← c] at e
  simp only [cl, k.ne_bot h.one_lt, l.ne_bot h.one_lt, dite_false, ← map_pow, ← map_mul] at e
  obtain ⟨a, e : 𝔞 ^ n * 𝔟 = span {a}⟩ := ((ClassGroup.mk0_eq_one_iff _).1 e).principal
  exact ⟨a, show Away _ _ from e ▸ (k.pow n).mul l, by simp [← e, h.mul (k.pow n) l, h.pow k]⟩

end Ray
end GaussianFoundations.Artin
