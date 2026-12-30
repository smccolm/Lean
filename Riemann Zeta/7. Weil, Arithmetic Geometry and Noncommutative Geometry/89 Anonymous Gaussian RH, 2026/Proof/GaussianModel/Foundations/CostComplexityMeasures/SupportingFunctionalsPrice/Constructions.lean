-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.ArrayNetworks
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.FunctionalExistence

noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Finset Filter

section Spans
variable {I J : Type} [Fintype I] [Fintype J] {H H' M M' c : ℝ} {𝒩 𝒩' : (I → ℤ) → Prop} {T : I → ℤ}

/-- Predicate for constructions used in `Cost.MonotoneAdditiveFunctionalsPrice.Spans.map`, `Cost.MonotoneAdditiveFunctionalsPrice.Res.spans`. -/
def Spans (H M : ℝ) (𝒩 : (I → ℤ) → Prop) (T : I → ℤ) : Prop :=
  ∃ F : Finset (I → ℤ), F.card ≤ M ∧ (∀ f ∈ F, 𝒩 f) ∧
    ∀ ℓ, mass ℓ ≤ H → (∀ f ∈ F, ℓ ⬝ᵥ f = 0) → ℓ ⬝ᵥ T = 0

lemma Spans.self (h : 𝒩 T) (hM : 1 ≤ M) : Spans H M 𝒩 T := ⟨{T}, by simpa, by simpa, by simp⟩

lemma Spans.mono (h : Spans H M 𝒩 T) (hH : H' ≤ H) (hM : M ≤ M') (hN : ∀ f, 𝒩 f → 𝒩' f) :
    Spans H' M' 𝒩' T :=
  let ⟨F, a, b, c⟩ := h; ⟨F, a.trans hM, fun f h => hN f (b f h), fun ℓ h => c ℓ (h.trans hH)⟩

lemma Spans.trans (h : Spans H M 𝒩 T) (h' : ∀ f, 𝒩 f → Spans H M' 𝒩' f) (hM : 0 ≤ M') :
    Spans H (M * M') 𝒩' T := by
  classical
  obtain ⟨F, a, b, c⟩ := h
  choose! G a' b' c' using h'
  refine ⟨F.biUnion G, ?_, fun f hf => ?_, fun ℓ h k => c ℓ h fun f hf => c' f (b f hf) ℓ h fun g hg =>
    k g (mem_biUnion.2 ⟨f, hf, hg⟩)⟩
  · calc ((F.biUnion G).card : ℝ) ≤ ∑ f ∈ F, ((G f).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ F.card * M' := by simpa using sum_le_sum fun f hf => a' f (b f hf)
      _ ≤ _ := by gcongr
  · obtain ⟨g, hg, hf⟩ := mem_biUnion.1 hf
    exact b' g (b g hg) f hf

lemma Spans.map {𝒩' : (J → ℤ) → Prop} (h : Spans (H * c) M 𝒩 T) (hc : 0 ≤ c) (Φ : (I → ℤ) → J → ℤ)
    (hΦ : ∀ j, ∃ m, mass m ≤ c ∧ ∀ f, Φ f j = ∑ i, m i * f i) (hN : ∀ f, 𝒩 f → 𝒩' (Φ f)) :
    Spans H M 𝒩' (Φ T) := by
  classical
  obtain ⟨F, a, b, d⟩ := h
  choose m hm e using hΦ
  refine ⟨F.image Φ, le_trans (by exact_mod_cast card_image_le) a, forall_mem_image.2 fun f h => hN f (b f h),
    fun ℓ h k => ?_⟩
  have (f : I → ℤ) : ℓ ⬝ᵥ Φ f = (fun i => ∑ j, ℓ j * m j i) ⬝ᵥ f := by
    simp only [dotProduct, e, mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [this]
  exact d _ ((mass_comp hm).trans (by gcongr)) fun f hf => this f ▸ k _ (mem_image_of_mem _ hf)

lemma Spans.mask {𝒩' : (J → ℤ) → Prop} (h : Spans H M 𝒩 T) (m : J → Prop) (u : J → I)
    (hN : ∀ f, 𝒩 f → 𝒩' fun j => ind (m j) * f (u j)) : Spans H M 𝒩' fun j => ind (m j) * T (u j) :=
  Spans.map (c := 1) (by rwa [mul_one]) zero_le_one (fun f j => ind (m j) * f (u j))
    (fun j => ⟨pushforwardWeight (fun _ : Unit => u j) fun _ => ind (m j),
      (mass_pushforwardWeight_le _ _).trans (by simpa [mass] using abs_ind _), by simp⟩) hN

lemma Spans.pull {𝒩' : (J → ℤ) → Prop} (h : Spans H M 𝒩 T) (u : J → I)
    (hN : ∀ f, 𝒩 f → 𝒩' fun j => f (u j)) : Spans H M 𝒩' fun j => T (u j) := by
  simpa [ind] using h.mask (𝒩' := 𝒩') (fun _ => True) u (by simpa [ind] using hN)

end Spans

variable {P Q α β : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype α]
  [Fintype β] {b b' H M : ℝ} {𝓡 𝓖 𝓗 : Set (Stock P)} {s t : Stock P}

/-- `∃ R : Rel P, R.st ∈ 𝓡 ∧ Res b f R.val`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.Res.spans`, `Cost.MonotoneAdditiveFunctionalsPrice.Spans.made`. -/
def IsNetworkOn (b : ℝ) (𝓡 : Set (Stock P)) (f : (P → α) → ℤ) : Prop := ∃ R : Rel P, R.st ∈ 𝓡 ∧ Res b f R.val

omit [Fintype α] in
lemma Res.right {f : (P → α) → ℤ} {R S : Rel P} (h : Res b f R.val) (k : R.st ≤ S.st) : Res b f S.val := by
  simpa using h.trans (res_of_le k) zero_le_one

lemma Res.spans {f : (P → α) → ℤ} {g : (P → β) → ℤ} (h : Res b f g) (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (k : Spans (H * b ^ Fintype.card P) M (IsNetworkOn b' 𝓡) g) : Spans H M (IsNetworkOn (b * b') 𝓡) f := by
  obtain ⟨N, hN, e⟩ := h
  rw [funext e]
  exact k.map (by positivity) (fun g (x : P → α) => contr (fun p => N p (x p)) g)
    (fun x => ⟨_, mass_prod_le fun p => hN p (x p), fun _ => rfl⟩)
    fun g ⟨R, a, c⟩ => ⟨R, a, Res.trans ⟨N, hN, fun _ => rfl⟩ c hb'⟩

/-- `∀ T : Rel P, T.st ≤ t → Spans H M (IsNetworkOn b 𝓡) T.val`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.Made.mul`, `Cost.MonotoneAdditiveFunctionalsPrice.Made.mono`. -/
def Made (b H M : ℝ) (t : Stock P) (𝓡 : Set (Stock P)) : Prop :=
  ∀ T : Rel P, T.st ≤ t → Spans H M (IsNetworkOn b 𝓡) T.val

lemma Spans.made {T : Rel P} (h : Spans H M (IsNetworkOn b 𝓡) T.val) (hb : 0 ≤ b) : Made b H M T.st 𝓡 :=
  fun S k => by simpa using (res_of_le k).spans (H := H) zero_le_one hb (by simpa using h)

omit [Fintype P] [DecidableEq P] in
lemma val_mul (U T : Rel P) :
    (U.mul T).val = fun x => (U.val fun p => (x p).1) * T.val fun p => (x p).2 :=
  funext fun _ => ind_and _ _

lemma Made.mul (h : Made b H M t 𝓡) (hb : 0 ≤ b) (u : Stock P) : Made b H M (u * t) ((u * ·) '' 𝓡) := by
  obtain ⟨T, rfl⟩ := st_surj t
  obtain ⟨U, rfl⟩ := st_surj u
  refine Spans.made (T := U.mul T) ?_ hb
  rw [val_mul]
  exact (h T le_rfl).mask _ _ fun f ⟨R, a, c⟩ => ⟨U.mul R, ⟨_, a, rfl⟩, val_mul U R ▸ c.mul U.val⟩

lemma Made.mono (h : Made b H M t 𝓡) (hb : b ≤ b') (hs : s ≤ t) (hR : ∀ r ∈ 𝓡, ∃ g ∈ 𝓖, r ≤ g) :
    Made b' H M s 𝓖 := fun T k => (h T (k.trans hs)).mono le_rfl le_rfl fun f ⟨R, a, c⟩ => by
  obtain ⟨g, h1, h2⟩ := hR _ a
  obtain ⟨G, rfl⟩ := st_surj g
  exact ⟨G, h1, (c.right h2).mono hb⟩

/-- Predicate for constructions used in `Cost.MonotoneAdditiveFunctionalsPrice.rules`, `Cost.MonotoneAdditiveFunctionalsPrice.Builds.cut`. -/
def Builds (t : Stock P) (𝓗 : Set (Stock P)) : Prop :=
  ∃ 𝓕 ⊆ 𝓗, 𝓕.Finite ∧ ∃ b ≥ (1 : ℝ), ∀ H : ℝ, ∀ M > (1 : ℝ), ∀ᶠ k : ℕ in atTop,
    Made (b ^ k) (H ^ k) (M ^ k) (t ^ k) ((· ^ k) '' 𝓕)

/-- `Builds s {t}`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.From.mul`, `Cost.MonotoneAdditiveFunctionalsPrice.From.pow`. -/
abbrev From (s t : Stock P) : Prop := Builds s {t}

lemma from_of_le (h : s ≤ t) : From s t := by
  refine ⟨_, le_rfl, by simp, 1, le_rfl, fun H M hM => .of_forall fun k T hT => ?_⟩
  obtain ⟨R, e⟩ := st_surj (t ^ k)
  exact .self ⟨R, by simp [e], by simpa using res_of_le (hT.trans (e ▸ pow_le_pow_left' h k))⟩
    (one_le_pow₀ hM.le)

lemma Builds.mono (h : Builds t 𝓗) (k : 𝓗 ⊆ 𝓖) : Builds t 𝓖 := let ⟨F, a, b⟩ := h; ⟨F, a.trans k, b⟩

lemma Builds.cut (h : Builds t 𝓗) (h' : ∀ r ∈ 𝓗, Builds r 𝓖) : Builds t 𝓖 := by
  obtain ⟨F, h1, h2, b, hb, h⟩ := h
  have := h2.to_subtype
  choose G g1 g2 c hc g using fun r : F => h' r (h1 r.2)
  obtain ⟨d, hd⟩ := Finite.exists_le c
  refine ⟨⋃ r, G r, Set.iUnion_subset g1, Set.finite_iUnion g2, b * max d 1,
    one_le_mul_of_one_le_of_one_le hb (le_max_right _ _), fun H M hM => ?_⟩
  have hs : 1 < √M := by rw [Real.lt_sqrt] <;> simp [hM.lt]
  filter_upwards [h H _ hs, eventually_all.2 fun r => g r (H * b ^ Fintype.card P) _ hs] with k h g T hT
  rw [← Real.mul_self_sqrt (by linarith : 0 ≤ M), mul_pow, mul_pow]
  refine (h T hT).trans ?_ (by positivity)
  rintro f ⟨R, ⟨r, hr, e⟩, a⟩
  refine a.spans (by positivity) (by positivity) ?_
  rw [pow_right_comm, ← mul_pow]
  refine (g ⟨r, hr⟩).mono (pow_le_pow_left₀ (by linarith [hc ⟨r, hr⟩]) (le_max_of_le_left (hd _)) k)
    le_rfl (fun x hx => ⟨x, Set.image_mono (Set.subset_iUnion G _) hx, le_rfl⟩) R e.ge

lemma Builds.mul (u : Stock P) (h : Builds t 𝓗) : Builds (u * t) ((u * ·) '' 𝓗) := by
  obtain ⟨F, h1, h2, b, hb, h⟩ := h
  refine ⟨_, Set.image_mono h1, h2.image _, b, hb, fun H M hM => (h H M hM).mono fun k h => ?_⟩
  simpa only [Set.image_image, mul_pow] using h.mul (by positivity) (u ^ k)

lemma Builds.pow {n : ℕ} (hn : 0 < n) (h : Builds t 𝓗) : Builds (t ^ n) ((· ^ n) '' 𝓗) := by
  obtain ⟨F, h1, h2, b, hb, h⟩ := h
  refine ⟨_, Set.image_mono h1, h2.image _, b ^ n, one_le_pow₀ hb, fun H M hM => ?_⟩
  have hs : 1 < M ^ (n : ℝ)⁻¹ := Real.one_lt_rpow hM (by positivity)
  filter_upwards [(tendsto_id.const_mul_atTop' hn).eventually (h (max |H| 1) _ hs)] with k h T hT
  simp only [id, pow_mul, Real.rpow_inv_natCast_pow (by linarith : 0 ≤ M) hn.ne'] at h
  rw [Set.image_image]
  refine (h T hT).mono ((le_abs_self _).trans ?_) le_rfl fun _ h => h
  rw [abs_pow]; gcongr
  exact (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) hn.ne')

theorem rules : Rules (Builds (P := P)) where
  refl h := (from_of_le le_rfl).mono (by simpa)
  cut := .cut
  mul := .mul
  pow := .pow
  one t := from_of_le t.one_le
  fin := fun ⟨F, a, b, c⟩ => ⟨F, a, b, F, le_rfl, b, c⟩

lemma From.trans (h : From s t) (k : Builds t 𝓗) : Builds s 𝓗 := h.cut (by simpa)

lemma From.mul {s' t' : Stock P} (h : From s t) (k : From s' t') : From (s * s') (t * t') :=
  From.trans (t := s * t') (by simpa using Builds.mul s k) (by simpa [mul_comm] using Builds.mul t' h)

lemma From.pow (h : From s t) (n : ℕ) : From (s ^ n) (t ^ n) := by
  induction n with
  | zero => exact from_of_le le_rfl
  | succ n ih => exact ih.mul h

lemma from_of_res {S T : Rel P} (h : Res b S.val T.val) (hb : 1 ≤ b) : From S.st T.st := by
  have (k : ℕ) : ∃ S' T' : Rel P, S'.st = S.st ^ k ∧ T'.st = T.st ^ k ∧ Res (b ^ k) S'.val T'.val := by
    induction k with
    | zero => exact ⟨.one, .one, rfl, rfl, res_of_le le_rfl⟩
    | succ k ih =>
      obtain ⟨S', T', e, e', ih⟩ := ih
      refine ⟨S.mul S', T'.mul T, by rw [← st_mul, e, pow_succ'], by rw [← st_mul, e', pow_succ], ?_⟩
      refine Res.trans (g := (T'.mul S).val) (Res.right (R := S.mul T') ?_ (mul_comm S.st T'.st).le) ?_
        (by linarith) <;> rw [val_mul, val_mul]
      exacts [ih.mul _, h.mul _]
  refine ⟨_, le_rfl, by simp, b, hb, fun H M hM => .of_forall fun k => ?_⟩
  obtain ⟨S', T', e, e', h⟩ := this k
  exact e ▸ Spans.made (.self ⟨T', by simp [e'], h⟩ (one_le_pow₀ hM.le)) (by positivity)

lemma from_guess {S T : Rel P} {Y : Type} [Fintype Y] [Nonempty Y] (a : P) (u : P → S.L → T.L)
    (v : S.L → Y → T.L) (c : S.L → Y → Prop) (y : (P → S.L) → Y)
    (h : ∀ x z, (c (x a) z ∧ T.r fun p => if p = a then v (x a) z else u p (x p)) ↔ z = y x ∧ S.r x) :
    From S.st T.st := by
  classical
  refine from_of_res (b := Fintype.card Y) ?_ (Nat.one_le_cast.2 Fintype.card_pos)
  convert res_single a u v c T.val with x
  simp only [Rel.val, ← ind_and, h]
  simp [ind_eq, ite_and]

lemma Builds.round {T : Rel P} {S : Rel Q} {𝓖 : Set (Stock Q)} (h : Builds T.st 𝓗)
    (E : (Q → S.L) → P → T.L) (hE : ∀ x, S.r x ↔ T.r (E x))
    (k : ∀ r ∈ 𝓗, ∃ (g : P → Q) (u : P → S.L → T.L), push g r ∈ 𝓖 ∧ ∀ x p, E x p = u p (x (g p))) :
    Builds S.st 𝓖 := by
  obtain ⟨F, h1, h2, b, hb, h⟩ := h
  have := h2.to_subtype
  choose g u hg hu using fun r : F => k r (h1 r.2)
  refine ⟨_, Set.range_subset_iff.2 hg, Set.finite_range _, b ^ Fintype.card P, one_le_pow₀ hb,
    fun H M hM => (h H M hM).mono fun n h => ?_⟩
  rw [st_pow] at h ⊢
  refine Spans.made ?_ (by positivity)
  have e : (Rel.pi fun _ : Fin n => S).val =
      fun x => (Rel.pi fun _ : Fin n => T).val fun p i => E (fun q => x q i) p := by
    ext x; simp [Rel.val, hE]
  rw [e]
  refine (h _ le_rfl).pull _ ?_
  rintro f ⟨R, ⟨r, hr, e⟩, a⟩
  refine ⟨R.push (g ⟨r, hr⟩), ⟨_, ⟨⟨r, hr⟩, rfl⟩, by simp [← push_st, ← e]⟩, ?_⟩
  simp only [hu ⟨r, hr⟩]
  rw [pow_right_comm]
  exact a.push (one_le_pow₀ hb) (g ⟨r, hr⟩) fun p (z : Fin n → S.L) i => u ⟨r, hr⟩ p (z i)

lemma Builds.push (h : Builds t 𝓗) (g : P → Q) : Builds (push g t) (push g '' 𝓗) := by
  obtain ⟨T, rfl⟩ := st_surj t
  exact h.round (S := T.push g) (fun x p => x (g p) p) (fun _ => Iff.rfl)
    fun r hr => ⟨g, fun p z => z p, ⟨r, hr, rfl⟩, fun _ _ => rfl⟩

lemma wire_from_wire_mul_wire (a b c : P) : From (bitWire a c) (bitWire a b * bitWire b c) := by
  by_cases h : a = b
  · exact from_of_le (by simp [h])
  by_cases k : c = b
  · exact from_of_le (by simp [k])
  exact from_guess (S := .equalityWire a c Bool) (T := (Rel.equalityWire a b Bool).mul (.equalityWire b c Bool)) b
    (fun _ x => (x, x)) (fun _ y => (y, y)) (fun _ _ => True) (fun x => x a) fun x z => by
      simp only [h, k, ite_true, ite_false]; grind

lemma from_star (t : Stock P) (a : P) : ∃ n : ℕ, From t (∏ p, bitWire p a ^ n) := by
  obtain ⟨T, rfl⟩ := st_surj t
  refine ⟨Fintype.card T.L, From.trans (t := ∏ p, link p a T.L) ?_
    (from_of_le (by gcongr; exact link_le_bitWire_pow _ _ _ Nat.lt_two_pow_self.le))⟩
  simp only [link, st_prod]
  refine from_guess (Y := P → T.L) a (fun _ x _ => x) (fun _ y => y) (fun x y => y a = x ∧ T.r y) id
    fun x z => ⟨fun ⟨⟨h, h'⟩, k⟩ => ?_, ?_⟩
  · obtain rfl : z = x := funext fun p => by
      by_cases e : p = a
      · rwa [e]
      · simpa [e] using (k p).symm
    exact ⟨rfl, h'⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨rfl, h⟩, fun p => by by_cases e : p = a <;> simp [e]⟩

/-- `IsMonotoneAdditiveFunctionalOfPrice Builds p`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.IsMonotoneAdditiveFunctionalOfPrice.one`, `Cost.MonotoneAdditiveFunctionalsPrice.IsMonotoneAdditiveFunctionalOfPrice.pow`. -/
abbrev IsMonotoneAdditiveOnArrays (p : Stock P → ℝ) : Prop := IsMonotoneAdditiveFunctionalOfPrice Builds p

namespace IsMonotoneAdditiveFunctionalOfPrice
variable {p : Stock P → ℝ} (hp : IsMonotoneAdditiveOnArrays p)
include hp

lemma one : p 1 = 0 := by simpa using hp.mul 1 1

lemma pow (t : Stock P) (n : ℕ) : p (t ^ n) = n * p t := by
  induction n with
  | zero => simp [hp.one]
  | succ n ih => simp [pow_succ, hp.mul, ih, add_mul]

lemma of_from (h : From s t) : p s ≤ p t := hp.le (hp.nonneg t) h (by simp)

lemma mono (h : s ≤ t) : p s ≤ p t := hp.of_from (from_of_le h)

lemma triangle (a b c : P) : p (bitWire a c) ≤ p (bitWire a b) + p (bitWire b c) :=
  hp.mul _ _ ▸ hp.of_from (wire_from_wire_mul_wire a b c)

lemma push (g : Q → P) : IsMonotoneAdditiveOnArrays fun t => p (push g t) :=
  ⟨fun _ => hp.nonneg _, by simp [hp.mul], fun hx h k => hp.le hx (h.push g) (by simpa using k)⟩

lemma link (a b : P) (X : Type) [Fintype X] [Nonempty X] :
    p (link a b X) = Real.logb 2 (Fintype.card X) * p (bitWire a b) := by
  have key (k : ℕ) : k * |p (MonotoneAdditiveFunctionalsPrice.link a b X) - Real.logb 2 (Fintype.card X) * p (bitWire a b)| ≤
      p (bitWire a b) := by
    have h1 := hp.mono (bitWire_pow_le_link a b (Fin k → X) (Nat.pow_log_le_self 2 Fintype.card_ne_zero))
    have h2 := hp.mono (link_le_bitWire_pow a b (Fin k → X) (Nat.lt_pow_succ_log_self one_lt_two _).le)
    have h3 := Real.natLog_le_logb (Fintype.card (Fin k → X)) 2
    have h4 := Nat.lt_floor_add_one (Real.logb (2 : ℕ) (Fintype.card (Fin k → X)))
    rw [Real.natFloor_logb_natCast] at h4
    rw [← link_pow, hp.pow, hp.pow] at h1 h2
    generalize Nat.log 2 (Fintype.card (Fin k → X)) = n at *
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat,
      Nat.cast_succ] at h2 h3 h4
    have := hp.nonneg (bitWire a b)
    rw [← abs_of_nonneg (k.cast_nonneg (α := ℝ)), ← abs_mul, abs_le]
    constructor <;> nlinarith
  by_contra h
  obtain ⟨k, hk⟩ := exists_lt_nsmul (abs_pos.2 (sub_ne_zero.2 h)) (p (bitWire a b))
  exact (key k).not_gt (by simpa using hk)

end IsMonotoneAdditiveFunctionalOfPrice

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
