-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.ArrayFamilies

noncomputable section
namespace GaussianFoundations.Cost.Built
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

variable {K Ω I : Type} [Field K] [CharZero K] {Q : Base} {S : Scale Q Ω} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' : ℝ} {x y : Ω → ℝ} {A B A' B' C D C' D' J : Ω → Type}
  [∀ ω, Fintype (A ω)] [∀ ω, Fintype (B ω)] [∀ ω, Fintype (A' ω)] [∀ ω, Fintype (B' ω)]
  [∀ ω, Fintype (C ω)] [∀ ω, Fintype (D ω)] [∀ ω, Fintype (C' ω)] [∀ ω, Fintype (D' ω)]
  [∀ ω, Fintype (J ω)] {T T₁ : ∀ ω, Arr (A ω) (B ω) (A' ω) (B' ω) (Pol K)}
  {T' : ∀ ω, Arr (C ω) (D ω) (C' ω) (D' ω) (Pol K)}

omit [CharZero K] in
lemma weaken (h : Built S v τ ρ ρ' x T) (hx : ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F, x ω ≤ y ω + δ * S.k ω)
    (hT : ∀ᶠ ω in S.F, T ω = T₁ ω) (h1 : ρ₁' ≤ ρ') : Built S v τ ρ ρ₁' y T₁ :=
  Eventually.mono h fun _ h => h.mono (fun δ hδ => (hx δ hδ).mono fun _ _ => by linarith)
    (hT.mono fun _ h => by rw [h]) h1

omit [CharZero K] in
lemma le (h : Built S v τ ρ ρ' x T) (hx : ∀ᶠ ω in S.F, x ω ≤ y ω) (hT : ∀ ω, T ω = T₁ ω) :
    Built S v τ ρ ρ' y T₁ :=
  h.weaken (fun δ hδ => hx.mono fun ω h => le_add_of_le_of_nonneg h (by positivity)) (.of_forall hT)
    le_rfl

omit [CharZero K] in
lemma smul (h : Built S v τ ρ ρ' x T) (a r : Ω → ℝ) (c : Ω → K)
    (hc : ∀ᶠ ω in S.F, HasLogSizeLe v (Q.κ (S.n ω)) (r ω) (c ω)) :
    Built S v τ ρ ρ' (fun ω => x ω - a ω + r ω) fun ω => (single (a ω) (c ω) : Pol K) • T ω := by
  filter_upwards [h] with E ⟨b, hb, h⟩
  refine ⟨b, hb, fun C δ hδ => ?_⟩
  filter_upwards [h C δ hδ, hc] with ω h hc
  convert h.smul hc (a ω) fun y f hf => ?_ using 1
  · exact Matrix.ext fun _ _ => by simp [spare, tens, mul_assoc]
  · exact hf.mono le_rfl (by linarith)

omit [CharZero K] in
lemma sum (s : Ω → Finset I) {V : ∀ p : Ω × I, Arr (A p.1) (B p.1) (A' p.1) (B' p.1) (Pol K)}
    (h : Built (S.over s) v τ ρ ρ' (fun p => x p.1) V) (hs : IsSubexponential S fun ω => (s ω).card)
    (hT : ∀ ω i j, T ω i j = ∑ u ∈ s ω, V (ω, u) i j) : Built S v τ ρ ρ' x T := by
  filter_upwards [h] with E ⟨b, hb, h⟩
  obtain ⟨c, hc⟩ := hb.ev.exists
  refine ⟨_, .exp c, fun C δ hδ => ?_⟩
  filter_upwards [S.ev_over.1 (h C _ (half_pos hδ)), S.ev_over.1 hc, hs _ (half_pos hδ)] with ω h hc hs
  have e : spare (S.sp E ω) (T ω) = ∑ u ∈ s ω, spare (S.sp E ω) (V (ω, u)) :=
    Matrix.ext fun _ _ => by simp [spare, tens, hT, Matrix.sum_apply, Finset.sum_mul]
  rw [e]
  refine (HasBoundedExpansion.sum (fun u hu => ?_) hs (by positivity)).mono le_rfl (by linarith) fun _ _ h => h
  exact (h u hu).mono le_rfl le_rfl fun y f hf =>
    hf.mono (hc u hu) (add_le_add (add_le_add le_rfl (half_mul_le hδ _)) le_rfl)

omit [CharZero K] in
lemma of_net {Z : ∀ ω, Arr (A ω) (B ω) (A' ω) (B' ω) ℤ} {b : Ω → ℝ} (hb : Poly S b)
    (h : ∀ᶠ ω in S.F, Net τ ρ ρ' (b ω) (x ω) (Z ω)) :
    Built S v τ ρ ρ' x fun ω => (Z ω).map Int.cast := by
  refine .of_forall fun E => ?_
  have hp := hb.mul ((S.poly_auxiliarySize E).mul (S.poly_auxiliarySize E))
  obtain ⟨c, hc⟩ := (hp.pow 7).ev.exists
  refine ⟨_, hp, fun C δ hδ => ?_⟩
  filter_upwards [h, hc, S.slight c hδ] with ω h hc hs
  have := h.tens (Net.one (A := Fin (S.sp E ω)) (B := Fin (S.sp E ω)))
  simp only [Fintype.card_fin] at this
  rw [spare_map]
  refine .of_near (F := {spare _ (Z ω)}) (fun ℓ _ h => h _ (by simp)) (this.bdd.mono hc) (Q.nonneg _)
    (by positivity) (by simp; positivity) fun f hf => ?_
  rw [Finset.mem_singleton.1 hf]
  exact this.mono le_rfl (by linarith)

variable [Moderate S A] [Moderate S B] [Moderate S A'] [Moderate S B'] [Moderate S C] [Moderate S D]
  [Moderate S C'] [Moderate S D'] [Moderate S J]

variable (C D) in
omit [CharZero K] in
lemma one [∀ ω, DecidableEq (C ω)] [∀ ω, DecidableEq (D ω)]
    (h : ∀ᶠ ω in S.F, Nonempty (C ω) ∧ Nonempty (D ω)) :
    Built S v τ ρ ρ' (fun ω => τ * (log (card (C ω)) + log (card (D ω))))
      fun ω => (1 : Arr (C ω) (D ω) (C ω) (D ω) (Pol K)) :=
  (of_net ((S.poly C).mul (S.poly D)) (h.mono fun _ ⟨_, _⟩ => Net.one)).le (by simp) (by simp)

omit [Moderate S A] [Moderate S B] [Moderate S A'] [Moderate S B'] in
omit [CharZero K] in
lemma sum_pull (h : Built S v τ ρ ρ' x T) (hJ : ∀ᶠ ω in S.F, Nonempty (J ω))
    (hT : ∀ᶠ ω in S.F, ∃ (P : J ω → _) (P' : J ω → _) (f : J ω → _) (g : J ω → _) (f' : J ω → _)
      (g' : J ω → _), T' ω = ∑ u, pull (P u) (P' u) (f u) (g u) (f' u) (g' u) (T ω)) :
    Built S v τ ρ ρ' (fun ω => x ω + (τ + ρ + ρ') * log (card (J ω))) T' := by
  filter_upwards [h] with E h
  refine (h.sum_pull hJ (hT.mono ?_)).le fun _ => by linarith
  rintro ω ⟨P, P', f, g, f', g', e⟩
  exact ⟨fun u a => P u a.1, fun u a => P' u a.1, fun u => .map (f u) id, fun u => .map (g u) id,
    fun u => .map (f' u) id, fun u => .map (g' u) id,
    Matrix.ext fun _ _ => by simp [e, spare, tens, pull, Matrix.sum_apply, Finset.sum_mul]; rfl⟩

omit [Moderate S A] [Moderate S B] [Moderate S A'] [Moderate S B'] in
omit [CharZero K] in
protected lemma pull (h : Built S v τ ρ ρ' x T)
    (hT : ∀ᶠ ω in S.F, x ω ≤ y ω ∧ ∃ P P' f g f' g', T' ω = pull P P' f g f' g' (T ω)) :
    Built S v τ ρ ρ' y T' := by
  refine (h.sum_pull (J := fun _ => Unit) (.of_forall fun _ => ⟨()⟩) (hT.mono ?_)).le
    (hT.mono fun _ h => by simpa using h.1) fun _ => rfl
  rintro ω ⟨-, P, P', f, g, f', g', h⟩
  exact ⟨fun _ => P, fun _ => P', fun _ => f, fun _ => g, fun _ => f', fun _ => g', by simpa⟩

protected lemma tens (h : Built S v τ ρ ρ' x T) (h' : Built S v τ ρ ρ' y T') :
    Built S v τ ρ ρ' (fun ω => x ω + y ω) fun ω => tens (T ω) (T' ω) := by
  obtain ⟨E, h, h'⟩ := (Eventually.and h h').exists
  refine Made.built (C := fun ω => Fin (S.sp E ω) × Fin (S.sp E ω))
    (D := fun ω => Fin (S.sp E ω) × Fin (S.sp E ω)) ((h.tens h').pull fun ω => ?_)
    (.of_forall fun ω => ⟨inferInstance, inferInstance, ?_⟩)
  · refine ⟨⊤, ⊤, Equiv.prodProdProdComm _ _ _ _, Equiv.prodProdProdComm _ _ _ _,
      Equiv.prodProdProdComm _ _ _ _, Equiv.prodProdProdComm _ _ _ _, Matrix.ext fun _ _ => ?_⟩
    simp [spare, tens, pull, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> first | rfl | tauto
  · simp [Real.log_mul, NeZero.ne]; linarith

lemma mul {T' : ∀ ω, Arr (C ω) (D ω) (A ω) (B ω) (Pol K)} (h : Built S v τ₁ ρ₁ ρ₁' x T)
    (h' : Built S v τ₂ ρ₂ ρ₂' y T') (hj : Joins τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ') (hτ : τ = τ₁ + τ₂) :
    Built S v τ ρ ρ' (fun ω => x ω + y ω) fun ω => T ω * T' ω := by
  filter_upwards [h, h'] with E h h'
  have := h.mul h' hj
  simp only [spare, tens_mul, mul_one] at this
  exact this.le fun _ => by rw [hτ]; linarith

omit [CharZero K] in
lemma cancel [∀ ω, DecidableEq (C ω)] [∀ ω, DecidableEq (D ω)]
    (h : Built S v τ ρ ρ' (fun ω => x ω + τ * (log (card (C ω)) + log (card (D ω))))
      fun ω => tens (T ω) (1 : Arr (C ω) (D ω) (C ω) (D ω) (Pol K)))
    (hx : ∀ᶠ ω in S.F, Nonempty (C ω) ∧ Nonempty (D ω)) : Built S v τ ρ ρ' x T := by
  obtain ⟨E, h⟩ := Eventually.exists h
  refine Made.built (C := fun ω => C ω × Fin (S.sp E ω)) (D := fun ω => D ω × Fin (S.sp E ω))
    (h.pull fun ω => ?_) (hx.mono fun ω ⟨_, _⟩ => ⟨inferInstance, inferInstance, ?_⟩)
  · refine ⟨⊤, ⊤, (Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm,
      (Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm, Matrix.ext fun _ _ => ?_⟩
    simp [spare, tens, pull, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> first | rfl | tauto
  · simp [Real.log_mul, NeZero.ne]; linarith

end GaussianFoundations.Cost.Built
