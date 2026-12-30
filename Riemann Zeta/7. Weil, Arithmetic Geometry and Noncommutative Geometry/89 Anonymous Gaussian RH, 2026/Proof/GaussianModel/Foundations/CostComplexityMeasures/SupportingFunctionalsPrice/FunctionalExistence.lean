-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Filter Nat

variable {M : Type*} [CommMonoid M]

/-- Conditions for functional existence with fields including `refl`, `cut`, `mul`, `pow`. See `Cost.MonotoneAdditiveFunctionalsPrice.affords`. -/
structure Rules (B : M → Set M → Prop) : Prop where
  refl {T 𝓗} : T ∈ 𝓗 → B T 𝓗
  cut {T 𝓗 𝓖} : B T 𝓗 → (∀ R ∈ 𝓗, B R 𝓖) → B T 𝓖
  mul {T 𝓗} (U) : B T 𝓗 → B (U * T) ((U * ·) '' 𝓗)
  pow {T 𝓗} {n : ℕ} : 0 < n → B T 𝓗 → B (T ^ n) ((· ^ n) '' 𝓗)
  one (T) : B 1 {T}
  fin {T 𝓗} : B T 𝓗 → ∃ 𝓕 ⊆ 𝓗, 𝓕.Finite ∧ B T 𝓕

/-- Conditions for functional existence with fields `nonneg`, `mul`, `pow`, `le`. See `Cost.MonotoneAdditiveFunctionalsPrice.Good.one`. -/
structure Good (B : M → Set M → Prop) (f : M → ℝ) : Prop where
  nonneg (T) : 0 ≤ f T
  mul (T U) : f (T * U) ≤ f T + f U
  pow (T) (n : ℕ) : f (T ^ n) = n * f T
  le {T 𝓗 U x} : 0 ≤ x → B T 𝓗 → (∀ R ∈ 𝓗, f (U * R) ≤ x) → f (U * T) ≤ x

/-- Conditions for functional existence with fields `nonneg`, `mul`, `le`. See `Cost.MonotoneAdditiveFunctionalsPrice.affords`. -/
structure IsMonotoneAdditiveFunctionalOfPrice (B : M → Set M → Prop) (p : M → ℝ) : Prop where
  nonneg (T) : 0 ≤ p T
  mul (T U) : p (T * U) = p T + p U
  le {T 𝓗 x} : 0 ≤ x → B T 𝓗 → (∀ R ∈ 𝓗, p R ≤ x) → p T ≤ x

variable {B : M → Set M → Prop} {f : M → ℝ}

/-- `⨅ n : ℕ, f (T * V ^ n) - n * f V`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.Good.marginal`, `Cost.MonotoneAdditiveFunctionalsPrice.Good.marginal_le`. -/
def marginal (f : M → ℝ) (V T : M) : ℝ := ⨅ n : ℕ, f (T * V ^ n) - n * f V

lemma Good.anti (h : Good B f) (V T : M) : Antitone fun n : ℕ => f (T * V ^ n) - n * f V :=
  antitone_nat_of_succ_le fun n => by
    have := h.mul (T * V ^ n) V
    rw [_root_.pow_succ, ← mul_assoc]; push_cast; linarith

lemma Good.term_nonneg (h : Good B f) (r : Rules B) (V T : M) (n : ℕ) :
    0 ≤ f (T * V ^ n) - n * f V := by
  have := h.le (U := V ^ n) (h.nonneg (T * V ^ n)) (r.one T) (by simp [mul_comm])
  rw [mul_one, h.pow] at this; linarith

lemma Good.tendsto (h : Good B f) (r : Rules B) (V T : M) :
    Tendsto (fun n : ℕ => f (T * V ^ n) - n * f V) atTop (nhds (marginal f V T)) :=
  tendsto_atTop_ciInf (h.anti V T) ⟨0, by rintro _ ⟨n, rfl⟩; exact h.term_nonneg r V T n⟩

lemma Good.marginal_le (h : Good B f) (r : Rules B) (V T : M) : marginal f V T ≤ f T := by
  simpa using (h.anti V T).le_of_tendsto (h.tendsto r V T) 0

lemma Good.marginal_self (h : Good B f) (r : Rules B) (V U : M) :
    marginal f V (U * V) = marginal f V U + f V :=
  tendsto_nhds_unique (h.tendsto r V _) <|
    (((h.tendsto r V U).comp (tendsto_add_atTop_nat 1)).add_const (f V)).congr fun n => by
      simp only [Function.comp, _root_.pow_succ', mul_assoc]; push_cast; ring

lemma Good.marginal_along (h : Good B f) (r : Rules B) (V : M) {W : M} {c : ℝ}
    (hW : ∀ U, f (U * W) = f U + c) (U : M) : marginal f V (U * W) = marginal f V U + c :=
  tendsto_nhds_unique (h.tendsto r V _) <| ((h.tendsto r V U).add_const c).congr fun n => by
    rw [mul_right_comm, hW]; ring

lemma Good.one (h : Good B f) : f 1 = 0 := by simpa using h.pow 1 0

lemma Good.marginal (h : Good B f) (r : Rules B) (V : M) : Good B (marginal f V) := by
  have hm (T : M) {m : ℕ} (hm : 0 < m) :=
    (h.tendsto r V T).comp (tendsto_id.atTop_mul_const' hm)
  refine ⟨fun T => le_ciInf (h.term_nonneg r V T), fun T U => ?_, fun T m => ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' (hm (T * U) two_pos) ((h.tendsto r V T).add (h.tendsto r V U))
      fun n => ?_
    have := h.mul (T * V ^ n) (U * V ^ n)
    rw [mul_mul_mul_comm, ← _root_.pow_add] at this
    simp only [Function.comp, id, mul_two]; push_cast; linarith
  · rcases m.eq_zero_or_pos with rfl | h0
    · simp [MonotoneAdditiveFunctionalsPrice.marginal, h.pow]
    refine tendsto_nhds_unique (hm (T ^ m) h0) (((h.tendsto r V T).const_mul (m : ℝ)).congr fun n => ?_)
    simp only [Function.comp, id]
    rw [_root_.pow_mul, ← _root_.mul_pow, h.pow]; push_cast; ring
  · intro T 𝓗 U x hx hB hR
    obtain ⟨𝓕, h1, h2, h3⟩ := r.fin hB
    refine le_of_forall_gt_imp_ge_of_dense fun y hy => le_of_tendsto (h.tendsto r V _) ?_
    filter_upwards [h2.eventually_all.2 fun R hr =>
      (h.tendsto r V (U * R)).eventually_le_const ((hR R (h1 hr)).trans_lt hy)] with n hn
    rw [sub_le_iff_le_add, mul_right_comm]
    refine h.le (add_nonneg (by linarith) (mul_nonneg n.cast_nonneg (h.nonneg V))) h3 fun R hr => ?_
    rw [mul_right_comm]; linarith [hn R hr]

lemma Good.iInf {ι : Type*} [Nonempty ι] {g : ι → M → ℝ} (h : ∀ i, Good B (g i)) (r : Rules B)
    (hd : Directed (· ≥ ·) g) : Good B fun T => ⨅ i, g i T := by
  have hl (i T) : ⨅ i, g i T ≤ g i T := ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact (h i).nonneg T⟩ i
  refine ⟨fun T => le_ciInf fun i => (h i).nonneg T, fun T U => le_ciInf_add_ciInf fun i j => ?_,
    fun T n => by simp [(h _).pow, Real.mul_iInf_of_nonneg], ?_⟩
  · obtain ⟨k, h1, h2⟩ := hd i j
    linarith [hl k (T * U), (h k).mul T U, h1 T, h2 U]
  · intro T 𝓗 U x hx hB hR
    obtain ⟨𝓕, h1, h2, h3⟩ := r.fin hB
    refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    choose i hi using fun R : 𝓕 => exists_lt_of_ciInf_lt ((hR R (h1 R.2)).trans_lt hy)
    have := h2.to_subtype
    obtain ⟨k, hk⟩ := hd.finite_le i
    exact (hl k _).trans ((h k).le (by linarith) h3 fun R hr => (hk ⟨R, hr⟩ _).trans (hi ⟨R, hr⟩).le)

theorem Good.exists_functional_le_and_eq_of_mul (h : Good B f) (r : Rules B) : ∃ p, IsMonotoneAdditiveFunctionalOfPrice B p ∧ p ≤ f ∧
    ∀ W c, (∀ U, f (U * W) = f U + c) → p W = c := by
  let S : Set (M → ℝ) := {q | Good B q ∧ ∀ W c, (∀ U, f (U * W) = f U + c) → ∀ U, q (U * W) = q U + c}
  have key (c : Set (M → ℝ)) (hc : c ⊆ S) (ch : IsChain (· ≥ ·) c) (y) (hy : y ∈ c) :
      ∃ q ∈ S, ∀ z ∈ c, q ≤ z := by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have hb (T) : BddBelow (Set.range fun q : c => q.1 T) :=
      ⟨0, by rintro _ ⟨i, rfl⟩; exact (hc i.2).1.nonneg T⟩
    refine ⟨fun T => ⨅ q : c, q.1 T, ⟨Good.iInf (fun q => (hc q.2).1) r ch.directedOn.directed_val,
      fun W a hW U => ?_⟩, fun z hz T => ciInf_le (hb T) ⟨z, hz⟩⟩
    dsimp only
    rw [ciInf_add (hb U)]
    exact iInf_congr fun q => (hc q.2).2 W a hW U
  obtain ⟨p, hp, ⟨hg, hl⟩, hm⟩ : ∃ p ≤ f, Minimal (· ∈ S) p :=
    zorn_le_nonempty₀ (α := (M → ℝ)ᵒᵈ) S key f ⟨h, fun _ _ h => h⟩
  refine ⟨p, ⟨hg.nonneg, fun T V => ?_, fun hx hB hR => ?_⟩, hp, fun W c hW => ?_⟩
  · have e : MonotoneAdditiveFunctionalsPrice.marginal p V = p := le_antisymm (hg.marginal_le r V)
      (hm ⟨hg.marginal r V, fun W c hW => hg.marginal_along r V (hl W c hW)⟩ (hg.marginal_le r V))
    simpa only [e] using hg.marginal_self r V T
  · simpa using hg.le (U := 1) hx hB (by simpa using hR)
  · simpa [hg.one] using hl W c hW 1

/-- Conditions for functional existence with fields `one`, `mul`, `mono`, `total`. See `Cost.MonotoneAdditiveFunctionalsPrice.affords`. -/
structure Tariff (Ψ : M → ℝ → Prop) : Prop where
  one : Ψ 1 0
  mul {R S x y} : Ψ R x → Ψ S y → Ψ (R * S) (x + y)
  mono {R x y} : Ψ R x → x ≤ y → Ψ R y
  total (R) : ∃ x, Ψ R x

variable {Ψ : M → ℝ → Prop}

lemma Tariff.pow (t : Tariff Ψ) {R x} (h : Ψ R x) (n : ℕ) : Ψ (R ^ n) (n * x) := by
  induction n with
  | zero => simpa using t.one
  | succ n ih => simpa [_root_.pow_succ, _root_.add_mul] using t.mul ih h

/-- `∃ n : ℕ, 0 < n ∧ B (T ^ n) {R | Ψ R (n * x)}`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.affords`, `Cost.MonotoneAdditiveFunctionalsPrice.exists_good`. -/
def Affords (B : M → Set M → Prop) (Ψ : M → ℝ → Prop) (T : M) (x : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ B (T ^ n) {R | Ψ R (n * x)}

lemma Affords.eventually {T x y} (h : Affords B Ψ T x) (r : Rules B) (t : Tariff Ψ) (hy : x ≤ y) :
    ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, 0 < m → B (T ^ (m * j !)) {R | Ψ R (m * j ! * y)} := by
  obtain ⟨n, hn, h⟩ := h
  filter_upwards [eventually_ge_atTop n] with j hj m hm
  obtain ⟨d, hd⟩ := (Nat.dvd_factorial hn hj).mul_left m
  have h0 : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ Nat.mul_pos hm j.factorial_pos)
  rw [← Nat.cast_mul, hd, _root_.pow_mul]
  refine r.cut (r.pow h0 h) ?_
  rintro _ ⟨R, hR, rfl⟩
  refine r.refl (t.mono (t.pow hR d) ?_)
  rw [← mul_assoc, mul_comm (d : ℝ)]; push_cast; gcongr

theorem exists_good (r : Rules B) (t : Tariff Ψ) : ∃ f, Good B f ∧ (∀ R x, 0 ≤ x → Ψ R x → f R ≤ x) ∧
    ∀ T x, f T < x → Affords B Ψ T x := by
  let f (T : M) := sInf {x | 0 ≤ x ∧ Affords B Ψ T x}
  have h0 (T) : 0 ≤ f T := Real.sInf_nonneg fun _ h => h.1
  have h1 {T x} (hx : 0 ≤ x) (h : Affords B Ψ T x) : f T ≤ x := csInf_le ⟨0, fun _ h => h.1⟩ ⟨hx, h⟩
  have h2 {R x} (h : Ψ R x) : Affords B Ψ R x := ⟨1, one_pos, r.refl (by simpa using h)⟩
  have h3 {T y} (h : f T < y) :
      ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, 0 < m → B (T ^ (m * j !)) {R | Ψ R (m * j ! * y)} := by
    obtain ⟨z, hz⟩ := t.total T
    obtain ⟨x, hx, h⟩ := exists_lt_of_csInf_lt (s := {x | 0 ≤ x ∧ Affords B Ψ T x})
      ⟨|z|, abs_nonneg z, h2 (t.mono hz (le_abs_self z))⟩ h
    exact hx.2.eventually r t h.le
  have h4 {T y} (h : f T < y) : ∀ᶠ j : ℕ in atTop, B (T ^ j !) {R | Ψ R (j ! * y)} :=
    (h3 h).mono fun j h => by simpa using h 1 one_pos
  refine ⟨f, ⟨h0, fun T U => ?_, fun T n => ?_, ?_⟩, fun R x hx h => h1 hx (h2 h), fun T x h => ?_⟩
  · refine le_add_of_forall_lt_add' fun x hx y hy => ?_
    obtain ⟨j, a, b⟩ := ((h4 hx).and (h4 hy)).exists
    refine h1 (by linarith [h0 T, h0 U]) ⟨j !, j.factorial_pos, ?_⟩
    rw [_root_.mul_pow]
    refine r.cut (r.mul _ b) ?_
    rintro _ ⟨R, hR, rfl⟩
    dsimp only; rw [mul_comm]
    refine r.cut (r.mul _ a) ?_
    rintro _ ⟨S, hS, rfl⟩
    exact r.refl (t.mono (t.mul hR hS) (by linarith))
  · rcases n.eq_zero_or_pos with rfl | hn
    · simpa using le_antisymm (h1 le_rfl (h2 t.one)) (h0 1)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply le_antisymm
    · rw [← div_le_iff₀' hn']
      refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
      obtain ⟨j, a⟩ := (h3 hy).exists
      rw [div_le_iff₀' hn']
      refine h1 (mul_nonneg hn'.le ((h0 _).trans hy.le)) ⟨j !, j.factorial_pos, ?_⟩
      rw [← _root_.pow_mul, ← mul_assoc, mul_comm (j ! : ℝ)]; exact a n hn
    · refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
      obtain ⟨j, a⟩ := (h4 hy).exists
      rw [← le_div_iff₀' hn']
      refine h1 (div_nonneg ((h0 _).trans hy.le) hn'.le) ⟨n * j !, by positivity, ?_⟩
      rw [_root_.pow_mul, show ((n * j ! : ℕ) : ℝ) * (y / n) = j ! * y by push_cast; field_simp]
      exact a
  · intro T 𝓗 U x hx hB hR
    obtain ⟨𝓕, a, b, c⟩ := r.fin hB
    refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    obtain ⟨j, hj⟩ := (b.eventually_all.2 fun R hr => h4 ((hR R (a hr)).trans_lt hy)).exists
    refine h1 (by linarith) ⟨j !, j.factorial_pos, r.cut (r.pow j.factorial_pos (r.mul U c)) ?_⟩
    rintro _ ⟨_, ⟨R, hr, rfl⟩, rfl⟩
    exact hj R hr
  · obtain ⟨j, a⟩ := (h4 h).exists
    exact ⟨j !, j.factorial_pos, a⟩
where
  le_add_of_forall_lt_add' {a b c : ℝ} (h : ∀ x, b < x → ∀ y, c < y → a ≤ x + y) : a ≤ b + c :=
    le_of_forall_pos_le_add fun ε hε => by
      linarith [h (b + ε / 2) (by linarith) (c + ε / 2) (by linarith)]

theorem affords (r : Rules B) (t : Tariff Ψ) {V T : M} {c x : ℝ}
    (h : ∀ p, IsMonotoneAdditiveFunctionalOfPrice B p → (∀ R y, 0 ≤ y → Ψ R y → p R ≤ y) → c ≤ p V → p T < x) (hc : 0 ≤ c)
    (hV : Ψ V c) : ∃ l : ℕ, Affords B Ψ (T * V ^ l) (x + l * c) := by
  obtain ⟨f, hf, h1, h2⟩ := exists_good r t
  suffices ∃ l : ℕ, f (T * V ^ l) < x + l * c from this.imp fun l => h2 _ _
  rcases (h1 V c hc hV).lt_or_eq with hlt | he
  · obtain ⟨l, hl⟩ := exists_lt_nsmul (sub_pos.2 hlt) (f T - x)
    rw [nsmul_eq_mul] at hl
    exact ⟨l, by linarith [hf.mul T (V ^ l), hf.pow V l]⟩
  have g := hf.marginal r V
  obtain ⟨p, hp, hle, hl⟩ := (g.marginal r T).exists_functional_le_and_eq_of_mul r
  have := h p hp (fun R y hy hR => (hle R).trans ((g.marginal_le r T R).trans
    ((hf.marginal_le r V R).trans (h1 R y hy hR))))
    (by rw [hl V _ (g.marginal_along r T (hf.marginal_self r V)), he])
  rw [hl T _ (g.marginal_self r T)] at this
  obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt this
  exact ⟨l, by rw [he] at hl; linarith⟩

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
