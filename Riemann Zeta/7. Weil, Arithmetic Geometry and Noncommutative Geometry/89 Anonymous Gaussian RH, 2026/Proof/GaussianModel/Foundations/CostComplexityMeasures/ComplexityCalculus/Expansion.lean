-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.Ladders.Basic
import GaussianModel.Foundations.CostComplexityMeasures.ApproximateSpans.TensorProduct

noncomputable section
namespace GaussianFoundations.Cost
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker

/-- `AddMonoidAlgebra K ℝ`, as used in `Cost.HasBoundedExpansion.sum`, `Cost.HasBoundedExpansion.sel`. -/
abbrev Pol (K : Type) [Field K] := AddMonoidAlgebra K ℝ

variable {K α β α' β' J R : Type} [Field K] [CommRing R] {v : AbsoluteValue K ℝ}
  {κ r r' H H' d d' c : ℝ}

/-- `x ≠ 0 → κ * log (v x) ≤ r`, as used in `Cost.HasLogSizeLe.mul`, `Cost.HasLogSizeLe.sum`. -/
def HasLogSizeLe (v : AbsoluteValue K ℝ) (κ r : ℝ) (x : K) : Prop := x ≠ 0 → κ * log (v x) ≤ r

namespace HasLogSizeLe
variable {x y : K}

@[simp] lemma zero : HasLogSizeLe v κ r 0 := fun h => (h rfl).elim

lemma mono (h : HasLogSizeLe v κ r x) (hr : r ≤ r') : HasLogSizeLe v κ r' x := fun h0 => (h h0).trans hr

lemma mul (h : HasLogSizeLe v κ r x) (h' : HasLogSizeLe v κ r' y) : HasLogSizeLe v κ (r + r') (x * y) := fun h0 => by
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h0
  rw [map_mul, Real.log_mul (v.ne_zero a) (v.ne_zero b)]; linarith [h a, h' b]

lemma sum {s : Finset J} {f : J → K} (h : ∀ u ∈ s, HasLogSizeLe v κ r (f u)) (hκ : 0 ≤ κ) (hc : s.card ≤ exp c) :
    HasLogSizeLe v κ (r + κ * c) (∑ u ∈ s, f u) := fun h0 => by
  obtain ⟨w, hw, w0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨u, hu, hm⟩ := s.exists_max_image (fun u => v (f u)) ⟨w, hw⟩
  have u0 : 0 < v (f u) := (v.pos w0).trans_le (hm w hw)
  have h1 : v (∑ u ∈ s, f u) ≤ exp c * v (f u) :=
    (v.sum_le _ _).trans ((Finset.sum_le_sum hm).trans (by simp; gcongr))
  have h2 := Real.log_le_log (v.pos h0) h1
  rw [Real.log_mul (by positivity) u0.ne', Real.log_exp] at h2
  nlinarith [h u hu (v.pos_iff.1 u0)]

lemma int {z : ℤ} (hκ : 0 ≤ κ) (h : |(z : ℝ)| ≤ exp c) : HasLogSizeLe v κ (κ * c) (z : K) := by
  have := sum (v := v) (r := 0) (c := c) (s := .range z.natAbs) (f := fun _ => 1)
    (by simp [HasLogSizeLe]) hκ (by simpa)
  rcases Int.natAbs_eq z with e | e <;> rw [e] <;> generalize z.natAbs = n at this <;>
    simpa [HasLogSizeLe] using this

end HasLogSizeLe

open Classical in
/-- Construction for expansion used in `Cost.Near.sel`, `Cost.HasBoundedExpansion.sel`. -/
def sel (P : J → α' → β' → Prop) (f : J → α' → β' → α) (g : J → α' → β' → β) [Fintype J]
    (T : Matrix α β R) : Matrix α' β' R :=
  .of fun a b => ∑ u, if P u a b then T (f u a b) (g u a b) else 0

variable [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

lemma Near.mono {F : Finset (Matrix α β ℤ)} {T : Matrix α β R} (h : Near H F T) (hH : H' ≤ H) :
    Near H' F T := fun ℓ hℓ => h ℓ (hℓ.mono hH)

protected lemma Near.sel [Fintype J] {F : Finset (Matrix α β ℤ)} {G : Finset (Matrix α' β' ℤ)}
    {T : Matrix α β R} (h : Near (H * c) F T) (hH : 0 ≤ H) (hc : card (α' × β' × J) ≤ c)
    (P : J → α' → β' → Prop) (f : J → α' → β' → α) (g : J → α' → β' → β)
    (hG : ∀ S ∈ F, sel P f g S ∈ G) : Near H G (sel P f g T) := by
  classical
  intro ℓ hℓ hF
  let ℓ' : Matrix α β ℤ := fun x y => ∑ w : α' × β' × J,
    if (f w.2.2 w.1 w.2.1, g w.2.2 w.1 w.2.1) = (x, y) then
      if P w.2.2 w.1 w.2.1 then ℓ w.1 w.2.1 else 0 else 0
  have key {R : Type} [CommRing R] (S : Matrix α β R) : pair ℓ' S = pair ℓ (sel P f g S) := by
    rw [pair, ← Fintype.sum_prod_type']
    simp only [ℓ', Int.cast_sum, Finset.sum_mul, Prod.mk.eta]
    rw [Finset.sum_comm]
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    simp [pair, sel, Fintype.sum_prod_type, Finset.mul_sum]
  rw [← key]
  refine h ℓ' (fun x y => abs_sum_le_card (fun w => ?_) hH hc) fun S hS => by rw [key, hF _ (hG S hS)]
  split_ifs <;> first | exact hℓ _ _ | simpa

/-- Predicate for expansion used in `Cost.HasBoundedExpansion.sum`, `Cost.HasBoundedExpansion.sel`. -/
def HasBoundedExpansion (v : AbsoluteValue K ℝ) (κ H d : ℝ) (𝒩 : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) :
    Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℝ) (S : I → Matrix α β K), card I ≤ exp d ∧
    (∀ a b, T a b = ∑ i, single (e i) (S i a b)) ∧ ∀ i, ∃ r F, (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧
      Near (exp H) F (S i) ∧ F.card ≤ exp d ∧ ∀ f ∈ F, 𝒩 (e i - r) f

namespace HasBoundedExpansion
variable {𝒩 𝒩₁ : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop} {T : Matrix α β (Pol K)}

lemma mono (h : HasBoundedExpansion v κ H d 𝒩 T) (hH : H' ≤ H) (hd : d ≤ d') (hN : ∀ y f, 𝒩 y f → 𝒩₁ y f) :
    HasBoundedExpansion v κ H' d' 𝒩₁ T := by
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, e, S, hI.trans (by gcongr), hT, fun i => ?_⟩
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i
  exact ⟨r, F, h1, h2.mono (by gcongr), h3.trans (by gcongr), fun f hf => hN _ _ (h4 f hf)⟩

lemma of_near {Z : Matrix α β ℤ} {F : Finset (Matrix α β ℤ)} (h : Near (exp H) F Z)
    (hZ : Bdd (exp c) Z) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hF : F.card ≤ exp d)
    (hN : ∀ f ∈ F, 𝒩 (-(κ * c)) f) : HasBoundedExpansion v κ H d 𝒩 (Z.map (Int.cast : ℤ → Pol K)) := by
  refine ⟨Unit, inferInstance, 0, fun _ => Z.map Int.cast, by simpa, fun a b => ?_, fun _ =>
    ⟨κ * c, F, fun a b => .int hκ (hZ a b), fun ℓ h1 h2 => ?_, hF, by simpa⟩⟩
  · simp [AddMonoidAlgebra.intCast_def]
  · simpa [pair] using congrArg (Int.cast : ℤ → K) (h ℓ h1 h2)

lemma smul (h : HasBoundedExpansion v κ H d 𝒩 T) {x : K} (hx : HasLogSizeLe v κ r x) (a : ℝ)
    (hN : ∀ y f, 𝒩 y f → 𝒩₁ (y + (a - r)) f) : HasBoundedExpansion v κ H d 𝒩₁ ((single a x : Pol K) • T) := by
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, fun i => a + e i, fun i => x • S i, hI, fun _ _ => ?_, fun i => ?_⟩
  · simp [hT, Finset.mul_sum]
  obtain ⟨r', F, h1, h2, h3, h4⟩ := h i
  refine ⟨r + r', F, fun _ _ => hx.mul (h1 _ _), fun ℓ a b => ?_, h3, fun f hf => ?_⟩
  · simpa only [pair, Finset.mul_sum, mul_zero, mul_left_comm, Matrix.smul_apply, smul_eq_mul]
      using congrArg (x * ·) (h2 ℓ a b)
  · convert hN _ _ (h4 f hf) using 1; ring

lemma sum {s : Finset J} {T : J → Matrix α β (Pol K)} (h : ∀ u ∈ s, HasBoundedExpansion v κ H d 𝒩 (T u))
    (hs : s.card ≤ exp d) (hd : 0 ≤ d) : HasBoundedExpansion v κ H (d + d) 𝒩 (∑ u ∈ s, T u) := by
  choose I _ e S hI hT h using fun u : s => h u u.2
  refine ⟨Σ u, I u, inferInstance, fun i => e i.1 i.2, fun i => S i.1 i.2, ?_, fun a b => ?_,
    fun i => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.exp_add]
    exact (Finset.sum_le_sum fun u _ => hI u).trans (by simp; gcongr)
  · rw [Matrix.sum_apply, ← s.sum_coe_sort, Fintype.sum_sigma]; simp only [hT]
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i.1 i.2
  exact ⟨r, F, h1, h2, h3.trans (by simpa), h4⟩

protected lemma sel [Fintype J] (h : HasBoundedExpansion v κ (H + c) d 𝒩 T) (hκ : 0 ≤ κ)
    (hc : card (α' × β' × J) ≤ exp c) (hJ : card J ≤ exp r) (P : J → α' → β' → Prop)
    (f : J → α' → β' → α) (g : J → α' → β' → β) (hN : ∀ y S, 𝒩 y S → 𝒩' (y - κ * r) (sel P f g S)) :
    HasBoundedExpansion v κ H d 𝒩' (sel P f g T) := by
  classical
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, e, fun i => sel P f g (S i), hI, fun a b => ?_, fun i => ?_⟩
  · simp only [sel, Matrix.of_apply, ← AddMonoidAlgebra.singleAddHom_apply, map_sum]
    rw [Finset.sum_comm]; congr! 1; split_ifs <;> simp [hT]
  obtain ⟨r', F, h1, h2, h3, h4⟩ := h i
  rw [Real.exp_add] at h2
  refine ⟨r' + κ * r, F.image (sel P f g), fun a b => HasLogSizeLe.sum (fun u _ => ?_) hκ hJ,
    h2.sel (by positivity) hc _ _ _ fun _ => Finset.mem_image_of_mem _,
    le_trans (by exact_mod_cast Finset.card_image_le) h3, Finset.forall_mem_image.2 fun f hf => ?_⟩
  · split_ifs; exacts [h1 _ _, .zero]
  · rw [← sub_sub]; exact hN _ _ (h4 f hf)

lemma kronecker : ∃ C : ℝ, ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H d : ℝ} {𝒩 𝒩'}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)}, HasBoundedExpansion v κ (C * H) d 𝒩 T →
    HasBoundedExpansion v κ (C * H) d 𝒩' T' → 1 ≤ H → d ≤ H → card (α × β) ≤ exp H → card (α' × β') ≤ exp H →
    (∀ y f, 𝒩 y f → Bdd (exp H) f) → (∀ y f, 𝒩' y f → Bdd (exp H) f) →
    HasBoundedExpansion v κ H (d + d) (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') := by
  classical
  obtain ⟨C, hC⟩ := near_kronecker
  refine ⟨C, ?_⟩
  rintro α β α' β' K _ _ _ _ _ _ v κ H d 𝒩 𝒩' T T' ⟨I, _, e, S, hI, hT, h⟩
    ⟨I', _, e', S', hI', hT', h'⟩ hH hd c c' b b'
  refine ⟨I × I', inferInstance, fun i => e i.1 + e' i.2, fun i => S i.1 ⊗ₖ S' i.2, ?_,
    fun a b => ?_, fun i => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]; gcongr
  · simp [hT, hT', Finset.sum_mul_sum, Fintype.sum_prod_type]
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i.1
  obtain ⟨r', F', g1, g2, g3, g4⟩ := h' i.2
  rw [Real.exp_nat_mul] at h2 g2
  refine ⟨r + r', .image₂ (· ⊗ₖ ·) F F', fun _ _ => (h1 _ _).mul (g1 _ _),
    hC (by linarith [Real.add_one_le_exp H]) c c' (h3.trans (by gcongr)) (g3.trans (by gcongr))
      (fun f hf => b _ _ (h4 f hf)) (fun f hf => b' _ _ (g4 f hf))
      (fun _ h _ h' => Finset.mem_image₂_of_mem h h') h2 g2, ?_,
    Finset.forall_mem_image₂.2 fun f hf f' hf' => ⟨_, _, _, _, h4 f hf, g4 f' hf', by ring, rfl⟩⟩
  refine (Nat.cast_le.2 (Finset.card_image₂_le ..)).trans ?_
  rw [Nat.cast_mul, Real.exp_add]; gcongr

end HasBoundedExpansion

lemma exists_cover (E : Type) [Fintype E] [Nonempty E] {n : ℕ} (h : card E ≤ n) (τ : ℝ) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 2 * n ∧ Nonempty (Fin n ↪ E × Fin q) ∧
      τ * (log (card E) + log q) ≤ τ * log n + |τ| * log 2 := by
  have hE : 0 < card E := Fintype.card_pos
  have hn : 0 < n := by omega
  have h1 : n ≤ card E * (n / card E + 1) := (Nat.lt_mul_div_succ n hE).le
  have h2 : card E * (n / card E + 1) ≤ 2 * n := by nlinarith [Nat.mul_div_le n (card E)]
  generalize n / card E + 1 = q at h1 h2
  have hq : 0 < q := Nat.pos_of_mul_pos_left (hn.trans_le h1)
  refine ⟨q, hq, by norm_cast; nlinarith, Function.Embedding.nonempty_of_card_le (by simpa), ?_⟩
  have l1 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
  have l2 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
  simp (disch := positivity) only [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul] at l1 l2
  nlinarith [le_abs_self τ, abs_nonneg τ]

lemma HasBoundedExpansion.enlarge {A B A' B' E E' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [Fintype E] [Fintype E'] [Nonempty E] [Nonempty E'] [DecidableEq E] [DecidableEq E']
    {τ ρ ρ' b x : ℝ} {n : ℕ} {T : Arr A B A' B' (Pol K)}
    (h : HasBoundedExpansion v κ (H + c) d (fun y => Net τ ρ ρ' b (x + y)) (tens T (1 : Arr E E' E E' (Pol K))))
    (hκ : 0 ≤ κ) (hE : card E ≤ n) (hE' : card E' ≤ n)
    (hc : card (((A' × Fin n) × B' × Fin n) × ((A × Fin n) × B × Fin n) × Unit) ≤ exp c) :
    HasBoundedExpansion v κ H d (fun y => Net τ ρ ρ' (b * (2 * n * (2 * n)))
      (x + τ * (2 * log n - log (card E) - log (card E')) + 2 * |τ| * log 2 + y)) (spare n T) := by
  obtain ⟨q, hq, q2, ⟨e⟩, l⟩ := exists_cover E hE τ
  obtain ⟨q', hq', q2', ⟨e'⟩, l'⟩ := exists_cover E' hE' τ
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero q' := ⟨hq'.ne'⟩
  convert h.sel (J := Unit) (r := 0) hκ hc (by simp)
    (fun _ i j => (e i.1.2).2 = (e j.1.2).2 ∧ (e' i.2.2).2 = (e' j.2.2).2)
    (fun _ i _ => ((i.1.1, (e i.1.2).1), i.2.1, (e' i.2.2).1))
    (fun _ _ i => ((i.1.1, (e i.1.2).1), i.2.1, (e' i.2.2).1)) fun y S hS => ?_ using 1
  · refine Matrix.ext fun i j => ?_
    simp only [spare, tens, sel, Matrix.of_apply, Matrix.one_apply,
      ← e.injective.eq_iff (a := i.1.2), ← e'.injective.eq_iff (a := i.2.2), Prod.ext_iff,
      Finset.univ_unique, Finset.sum_singleton]
    split_ifs <;> first | rfl | exact mul_zero _ | tauto
  · have b1 := hS.one_le
    have := (hS.tens (Net.one (A := Fin q) (B := Fin q'))).sum_pull (J := Unit) ⊤ ⊤
      (fun _ (a : A × Fin n) => ((a.1, (e a.2).1), (e a.2).2))
      (fun _ (a : B × Fin n) => ((a.1, (e' a.2).1), (e' a.2).2))
      (fun _ (a : A' × Fin n) => ((a.1, (e a.2).1), (e a.2).2))
      (fun _ (a : B' × Fin n) => ((a.1, (e' a.2).1), (e' a.2).2))
    convert this.mono ?_ ?_ using 1
    · ext i j; simp [sel, pull, tens, Matrix.one_apply]
    · simp; gcongr
    · simp; linarith

end GaussianFoundations.Cost
