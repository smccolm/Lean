-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.Expansion
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.ModerateNumbers

noncomputable section
namespace GaussianFoundations.Cost
open Filter Kronecker
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

lemma tens_mul {A B A' B' A'' B'' C D C' D' C'' D'' R : Type} [CommRing R] [Fintype A'] [Fintype B']
    [Fintype C'] [Fintype D'] (T : Arr A' B' A'' B'' R) (T' : Arr A B A' B' R)
    (S : Arr C' D' C'' D'' R) (S' : Arr C D C' D' R) :
    tens T S * tens T' S' = tens (T * T') (S * S') := by
  ext i j
  simp only [tens, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodProdProdComm _ _ _ _) _ _ fun _ => by simp; ring

lemma spare_map {A B A' B' R : Type} [CommRing R] (n : ℕ) (Z : Arr A B A' B' ℤ) :
    spare n (Z.map (Int.cast : ℤ → R)) = (spare n Z).map Int.cast := by
  ext i j; simp [spare, tens, Matrix.one_apply]

variable {K Ω : Type} [Field K] [CharZero K] {Q : Base} {S : Scale Q Ω} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' : ℝ} {x y z : Ω → ℝ} {A B A' B' C D C' D' J : Ω → Type}
  [∀ ω, Fintype (A ω)] [∀ ω, Fintype (B ω)] [∀ ω, Fintype (A' ω)] [∀ ω, Fintype (B' ω)]
  [∀ ω, Fintype (C ω)] [∀ ω, Fintype (D ω)] [∀ ω, Fintype (C' ω)] [∀ ω, Fintype (D' ω)]
  [∀ ω, Fintype (J ω)] {T T₁ : ∀ ω, Arr (A ω) (B ω) (A' ω) (B' ω) (Pol K)}
  {T' : ∀ ω, Arr (C ω) (D ω) (C' ω) (D' ω) (Pol K)}

variable (S v τ ρ ρ' x T) in
/-- Predicate for array families used in `Cost.Made.le`, `Cost.Made.mul`. -/
def Made : Prop := ∃ b, Poly S b ∧ ∀ C : ℝ, ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F,
  HasBoundedExpansion v (Q.κ (S.n ω)) (C * S.sz ω) (δ * S.k ω) (fun y => Net τ ρ ρ' (b ω) (x ω + δ * S.k ω + y)) (T ω)

variable (S v τ ρ ρ' x T) in
/-- Predicate for array families used in `Cost.Made.built`, `Cost.Built.le`. -/
def Built : Prop := ∀ᶠ C in atTop,
  Made S v τ ρ ρ' (fun ω => x ω + 2 * τ * log (S.sp C ω)) fun ω => spare (S.sp C ω) (T ω)

lemma half_mul_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : δ / 2 * k ≤ δ * k := by gcongr; linarith

namespace Made

omit [CharZero K] in
lemma mono (h : Made S v τ ρ ρ' x T) (hx : ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F, x ω ≤ y ω + δ * S.k ω)
    (hT : ∀ᶠ ω in S.F, T ω = T₁ ω) (h1 : ρ₁' ≤ ρ') : Made S v τ ρ ρ₁' y T₁ := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b, hb, fun C δ hδ => ?_⟩
  filter_upwards [h C _ (half_pos hδ), hx _ (half_pos hδ), hT] with ω h hx hT
  exact hT ▸ h.mono le_rfl (half_mul_le hδ _) fun _ _ h =>
    (h.scale zero_le_one (by simp) (by simp) (by simpa)).mono le_rfl (by linarith)

omit [CharZero K] in
lemma le (h : Made S v τ ρ ρ' x T) (hx : ∀ ω, x ω ≤ y ω) : Made S v τ ρ ρ' y T :=
  h.mono (fun δ hδ => .of_forall fun ω => le_add_of_le_of_nonneg (hx ω) (by positivity)) (by simp)
    le_rfl

variable [Moderate S C] [Moderate S D] [Moderate S C'] [Moderate S D']

omit [CharZero K] in
lemma sum_pull [Moderate S J] (h : Made S v τ ρ ρ' x T) (hJ : ∀ᶠ ω in S.F, Nonempty (J ω))
    (hT : ∀ᶠ ω in S.F, ∃ (P : J ω → _) (P' : J ω → _) (f : J ω → _) (g : J ω → _) (f' : J ω → _)
      (g' : J ω → _), T' ω = ∑ u, pull (P u) (P' u) (f u) (g u) (f' u) (g' u) (T ω)) :
    Made S v τ ρ ρ' (fun ω => x ω + (τ + ρ + ρ') * log (card (J ω))) T' := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨c, c1, c2⟩ := ((S.poly fun ω => (C' ω × D' ω) × (C ω × D ω) × J ω).ev.and
    (S.poly J).ev).exists
  refine ⟨_, ((S.poly J).pow 3).mul hb, fun C δ hδ => ?_⟩
  filter_upwards [h (C + c) _ (half_pos hδ), c1, c2, hJ, hT, S.slight c (half_pos hδ)]
  rintro ω h c1 c2 hJ ⟨P, P', f, g, f', g', hT⟩ hs
  have key {R : Type} [CommRing R] (Z : Arr _ _ _ _ R) :
      ∑ u, pull (P u) (P' u) (f u) (g u) (f' u) (g' u) Z = sel (fun u i j => P' u i.1 ∧ P u j.1)
        (fun u i _ => (f' u i.1, g' u i.2)) (fun u _ j => (f u j.1, g u j.2)) Z := by
    ext i j; simp only [Matrix.sum_apply, pull, sel, Matrix.of_apply]; congr!
  rw [add_mul] at h
  rw [hT, key]
  refine (h.mono le_rfl (half_mul_le hδ _) fun _ _ h => h).sel (Q.nonneg _) c1 c2 _ _ _ fun y Z hZ => ?_
  rw [← key]
  exact (hZ.sum_pull ..).mono le_rfl (by linarith)

omit [CharZero K] in
protected lemma pull (h : Made S v τ ρ ρ' x T)
    (hT : ∀ ω, ∃ P P' f g f' g', T' ω = pull P P' f g f' g' (T ω)) : Made S v τ ρ ρ' x T' := by
  refine (h.sum_pull (J := fun _ => Unit) (.of_forall fun _ => ⟨()⟩) (.of_forall fun ω => ?_)).le (by simp)
  obtain ⟨P, P', f, g, f', g', h⟩ := hT ω
  exact ⟨fun _ => P, fun _ => P', fun _ => f, fun _ => g, fun _ => f', fun _ => g', by simpa⟩

variable [Moderate S A] [Moderate S B] [Moderate S A'] [Moderate S B']

lemma bilinear {E F E' F' : Ω → Type} [∀ ω, Fintype (E ω)] [∀ ω, Fintype (F ω)]
    [∀ ω, Fintype (E' ω)] [∀ ω, Fintype (F' ω)] [Moderate S E] [Moderate S F] [Moderate S E']
    [Moderate S F'] [Moderate S J] {V : ∀ ω, Arr (E ω) (F ω) (E' ω) (F' ω) (Pol K)}
    (h : Made S v τ₁ ρ₁ ρ₁' x T) (h' : Made S v τ₂ ρ₂ ρ₂' y T') (m : ℕ)
    (hV : ∀ ω, ∃ (P : J ω → _) (f g : _), V ω = sel P f g (T ω ⊗ₖ T' ω) ∧ ∀ (b x y : ℝ) Z Z',
      card (A ω) ≤ b → card (B ω) ≤ b → Net τ₁ ρ₁ ρ₁' b x Z → Net τ₂ ρ₂ ρ₂' b y Z' →
      Net τ ρ ρ' (b ^ m) (x + y) (sel P f g (Z ⊗ₖ Z'))) :
    Made S v τ ρ ρ' (fun ω => x ω + y ω) V := by
  obtain ⟨C₀, hC⟩ := HasBoundedExpansion.kronecker
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨b', hb', h'⟩ := h'
  obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ := ((S.poly fun ω => (E' ω × F' ω) × (E ω × F ω) × J ω).ev.and <|
    (S.poly J).ev.and <| (S.poly A).ev.and <| (S.poly B).ev.and <| hb.ev.and hb'.ev).exists
  refine ⟨_, (Poly.exp c).pow m, fun C₁ δ hδ => ?_⟩
  obtain ⟨H, H1, H2, H3, H4, H5, H6, H7⟩ := ((eventually_ge_atTop (C₁ + c)).and <|
    (eventually_ge_atTop δ).and <| (Poly.const (S := S) (exp 1)).ev.and <|
    (S.poly fun ω => (A' ω × B' ω) × A ω × B ω).ev.and <|
    (S.poly fun ω => (C' ω × D' ω) × C ω × D ω).ev.and <| (hb.pow 7).ev.and (hb'.pow 7).ev).exists
  have hδ' : 0 < δ / 3 := by positivity
  filter_upwards [h (C₀ * H) _ hδ', h' (C₀ * H) _ hδ', c1, c2, c3, c4, c5, c6, H3, H4, H5, H6, H7,
    S.slight c hδ'] with ω h h' c1 c2 c3 c4 c5 c6 H3 H4 H5 H6 H7 hs
  obtain ⟨P, f, g, hV, hN⟩ := hV ω
  rw [mul_assoc] at h h'
  have k0 : 0 ≤ δ * S.k ω := by positivity
  have := hC h h' (Real.exp_le_exp.1 H3) (mul_le_mul (by linarith) (S.le_sz ω) (by simp) (by linarith))
    H4 H5 (fun _ _ h => h.bdd.mono H6) fun _ _ h => h.bdd.mono H7
  rw [hV]
  refine (this.mono (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right H1 (S.sz_nonneg ω))
    (by linarith) fun _ _ h => h).sel (Q.nonneg _) c1 c2 _ _ _ ?_
  rintro _ _ ⟨y, y', Z, Z', hZ, hZ', rfl, rfl⟩
  exact (hN _ _ _ _ _ c3 c4 (hZ.mono c5 le_rfl) (hZ'.mono c6 le_rfl)).mono le_rfl (by linarith)

protected lemma tens (h : Made S v τ ρ ρ' x T) (h' : Made S v τ ρ ρ' y T') :
    Made S v τ ρ ρ' (fun ω => x ω + y ω) fun ω => tens (T ω) (T' ω) := by
  refine h.bilinear (J := fun _ => Unit) h' 2 fun ω => ⟨⊤,
    fun _ i _ => ((i.1.1, i.2.1), i.1.2, i.2.2), fun _ _ i => ((i.1.1, i.2.1), i.1.2, i.2.2),
    by simp [sel, tens], fun b x y Z Z' _ _ h h' => ?_⟩
  simpa [sel, tens, sq] using h.tens h'

omit [∀ ω, Fintype (C' ω)] [∀ ω, Fintype (D' ω)] [Moderate S C'] [Moderate S D']

lemma mul {T' : ∀ ω, Arr (C ω) (D ω) (A ω) (B ω) (Pol K)} (h : Made S v τ₁ ρ₁ ρ₁' x T)
    (h' : Made S v τ₂ ρ₂ ρ₂' y T') (hj : Joins τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ') :
    Made S v τ ρ ρ' (fun ω => x ω + y ω) fun ω => T ω * T' ω := by
  refine h.bilinear (J := fun ω => A ω × B ω) h' 5 fun ω => ⟨⊤, fun u i _ => (i, u),
    fun u _ j => (u, j), Matrix.ext fun _ _ => by simp [sel, Matrix.mul_apply],
    fun b x y Z Z' hA hB h h' => ?_⟩
  convert h.mul h' hj hA hB
  ext i j; simp [sel, Matrix.mul_apply]

omit [CharZero K] in
lemma built [∀ ω, DecidableEq (C ω)] [∀ ω, DecidableEq (D ω)]
    (h : Made S v τ ρ ρ' y fun ω => tens (T ω) (1 : Arr (C ω) (D ω) (C ω) (D ω) (Pol K)))
    (hx : ∀ᶠ ω in S.F, Nonempty (C ω) ∧ Nonempty (D ω) ∧
      y ω ≤ x ω + τ * (log (card (C ω)) + log (card (D ω)))) : Built S v τ ρ ρ' x T := by
  obtain ⟨b, hb, h⟩ := h
  filter_upwards [(S.poly C).ev, (S.poly D).ev] with E hC hD
  obtain ⟨c, hc⟩ := (S.poly fun ω => ((A' ω × Fin (S.sp E ω)) × B' ω × Fin (S.sp E ω)) ×
    ((A ω × Fin (S.sp E ω)) × B ω × Fin (S.sp E ω)) × Unit).ev.exists
  have p2 := (Poly.const 2).mul (S.poly_auxiliarySize E)
  refine ⟨_, hb.mul (p2.mul p2), fun H δ hδ => ?_⟩
  filter_upwards [h (H + c) _ (half_pos hδ), hC, hD, hc, hx,
    S.large (fun _ => 2 * |τ| * log 2) (half_pos hδ)] with ω h hC hD hc ⟨_, _, hx⟩ hk
  rw [add_mul] at h
  exact (h.enlarge (Q.nonneg _) (Scale.le_sp_of_le_exp hC) (Scale.le_sp_of_le_exp hD) hc).mono le_rfl (half_mul_le hδ _)
    fun _ _ h => h.mono le_rfl (by linarith)

end Made
end GaussianFoundations.Cost
