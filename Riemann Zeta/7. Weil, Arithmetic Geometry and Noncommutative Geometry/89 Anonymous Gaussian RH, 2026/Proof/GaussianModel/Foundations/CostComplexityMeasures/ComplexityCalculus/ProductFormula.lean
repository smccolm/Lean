-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.LargeNumbers
import GaussianModel.Foundations.CostComplexityMeasures.Defs

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' : ℝ} {x : ℕ → ℝ} {A B A' B' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
  [Low Q A] [Low Q B] [Low Q A'] [Low Q B'] {T T₁ : ∀ n, Arr (A n) (B n) (A' n) (B' n) (Pol K)}
  {P : Type} [Fintype P] {V : P → AbsoluteValue K ℝ} {O : Subring K}

omit [CharZero K] in
lemma zero_apply {a : K} (h : a ≠ 0) : zero K a = 1 := by simp [zero, h]

omit [CharZero K] in
lemma sz_zero {κ r : ℝ} (h : 0 ≤ r) (a : K) : HasLogSizeLe (zero K) κ r a := fun h0 => by simpa [zero_apply h0]

omit [CharZero K] in
lemma HasBoundedExpansion.product {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    {T : Arr A B A' B' (Pol K)} {κ H d b c X : ℝ} {x : P → ℝ} (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasBoundedExpansion (V p) κ H d (fun y => Net τ ρ ρ' b (x p + y)) T) (hκ : 0 ≤ κ)
    (hc : card ((A' × B') × A × B) ≤ exp c) (hX : ∑ p, (x p - X + κ * (H + c + d)) < 0) (e : ℝ)
    (hT : ∀ i j, (T i j).coeff e ∈ O) : ∃ F, Near (exp H) F (T.map (·.coeff e)) ∧
      F.card ≤ card P * (exp d * exp d) ∧ ∀ f ∈ F, Net τ ρ ρ' b (X + e) f := by
  classical
  choose I _ E S hI hS r F h1 h2 h3 h4 using h
  refine ⟨(Finset.univ.biUnion fun p => Finset.univ.biUnion (F p)).filter (Net τ ρ ρ' b (X + e)),
    fun ℓ hℓ hF => ?_, ?_, fun f hf => (Finset.mem_filter.1 hf).2⟩
  swap
  · refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)))).trans ?_
    push_cast
    refine (Finset.sum_le_sum (g := fun _ => exp d * exp d) fun p _ => ?_).trans (by simp)
    exact (Finset.sum_le_sum fun i _ => h3 p i).trans (by simp; gcongr; exact hI p)
  by_contra h0
  have small (p) : HasLogSizeLe (V p) κ (x p - X + κ * (H + c + d)) (pair ℓ (T.map (·.coeff e))) := by
    have : pair ℓ (T.map (·.coeff e)) = ∑ i, if E p i = e then pair ℓ (S p i) else 0 := by
      simp only [pair, Matrix.map_apply, hS p, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        Finset.mul_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [Finset.sum_comm (t := (.univ : Finset (I p)))]
      simp
    rw [this]
    refine (HasLogSizeLe.sum (r := κ * H + (x p - X) + κ * c) (fun i _ => ?_) hκ (hI p)).mono (by linarith)
    split_ifs with he
    swap; · simp
    by_cases hr : r p i ≤ x p - X
    · rw [pair, ← Fintype.sum_prod_type']
      exact .sum (fun _ _ => (HasLogSizeLe.int hκ (hℓ _ _)).mul ((h1 _ _ _ _).mono hr)) hκ hc
    · rw [h2 p i ℓ hℓ fun f hf => hF f (Finset.mem_filter.2
        ⟨by simpa using ⟨p, i, hf⟩, (h4 p i f hf).mono le_rfl (by linarith)⟩)]
      simp
  have := Real.log_nonneg (hO (pair ℓ (T.map (·.coeff e))) (sum_mem fun _ _ => sum_mem fun _ _ =>
    mul_mem (intCast_mem _ _) (hT _ _)) h0)
  rw [Real.log_prod fun p _ => (V p).ne_zero h0] at this
  have h5 := Finset.sum_le_sum (s := .univ) fun p _ => small p h0
  rw [← Finset.mul_sum] at h5
  linarith [mul_nonneg hκ this]

section
variable {Ω : Type} {S : Scale Q Ω} {A B A' B' : Ω → Type} [∀ ω, Fintype (A ω)] [∀ ω, Fintype (B ω)]
  [∀ ω, Fintype (A' ω)] [∀ ω, Fintype (B' ω)] {T : ∀ ω, Arr (A ω) (B ω) (A' ω) (B' ω) (Pol K)}
  {x r : Ω → ℝ}

variable (S τ ρ ρ' x T) in
/-- Predicate for product formula used in `Cost.Each.built`, `Cost.Built.each`. -/
def Each : Prop := ∀ᶠ E in atTop, ∃ c, ∀ C : ℝ, ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F, ∀ e, ∃ F,
  Near (exp (C * S.sz ω)) F ((spare (S.sp E ω) (T ω)).map (·.coeff e)) ∧ F.card ≤ exp (δ * S.k ω) ∧
    ∀ f ∈ F, Net τ ρ ρ' (exp (c * S.sz ω)) (x ω + 2 * τ * log (S.sp E ω) + δ * S.k ω + e) f

lemma spare_ind {A B A' B' R : Type} [CommRing R] {T : Arr A B A' B' R} {n : ℕ} (p : R → Prop)
    (h0 : p 0) (h : ∀ i j, p (T i j)) (i j) : p (spare n T i j) := by
  simp only [spare, tens, Matrix.of_apply, Matrix.one_apply]; split_ifs <;> simp [h0, h]

omit [CharZero K] in
lemma Each.built (h : Each τ ρ ρ' S T x) {s : Ω → Finset ℝ} (hs : IsSubexponential S fun ω => (s ω).card)
    (hT : ∀ ω i j, (T ω i j).coeff.support ⊆ s ω)
    (hr : ∀ᶠ ω in S.F, ∀ i j e, HasLogSizeLe v (Q.κ (S.n ω)) (r ω) ((T ω i j).coeff e)) :
    Built S v τ ρ ρ' (fun ω => x ω + r ω) T := by
  filter_upwards [h] with E ⟨c, h⟩
  refine ⟨_, .exp c, fun C δ hδ => ?_⟩
  filter_upwards [h C δ hδ, hs δ hδ, hr] with ω h hs hr
  refine ⟨s ω, inferInstance, (↑), fun e => (spare (S.sp E ω) (T ω)).map (·.coeff e), by simpa,
    spare_ind (fun a : Pol K => a = ∑ e : s ω, single e.1 (a.coeff e)) (by simp)
      fun i j => (sum_single_coeff (hT ω i j)).symm.trans (Finset.sum_coe_sort _ _).symm, fun e => ?_⟩
  obtain ⟨F, h1, h2, h3⟩ := h e
  exact ⟨r ω, F, spare_ind (fun a : Pol K => HasLogSizeLe v _ _ (a.coeff e)) (by simp) fun _ _ => hr _ _ _,
    h1, h2, fun f hf => (h3 f hf).mono le_rfl (by linarith)⟩

variable [Moderate S A] [Moderate S B] [Moderate S A'] [Moderate S B']

omit [CharZero K] in
lemma Built.each [Nonempty P] {y : P → Ω → ℝ} (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, Built S (V p) τ ρ ρ' (y p) T) (hx : ∀ ω, ∑ p, y p ω ≤ card P * x ω)
    (hT : ∀ᶠ ω in S.F, ∀ i j e, (T ω i j).coeff e ∈ O) : Each τ ρ ρ' S T x := by
  filter_upwards [eventually_all.2 h] with E h
  choose b hb h using h
  obtain ⟨c, c1, c2⟩ := ((eventually_all.2 fun p => (hb p).ev).and (S.poly fun ω =>
    ((A' ω × Fin (S.sp E ω)) × B' ω × Fin (S.sp E ω)) × (A ω × Fin (S.sp E ω)) × B ω ×
      Fin (S.sp E ω)).ev).exists
  refine ⟨c, fun C δ hδ => ?_⟩
  have h4 : 0 < δ / 4 := by positivity
  filter_upwards [eventually_all.2 fun p => h p C _ h4, eventually_all.2 c1, c2, hT,
    S.slight (C + c + δ / 4) h4, S.large (fun _ => card P) h4] with ω h c1 c2 hT hs hk e
  have hP : (0 : ℝ) < card P := by positivity
  have hκ := Q.nonneg (S.n ω)
  obtain ⟨F, h1, h2, h3⟩ := HasBoundedExpansion.product (X := x ω + 2 * τ * log (S.sp E ω) + δ * S.k ω) hO
    (fun p => (h p).mono le_rfl le_rfl fun _ _ h => h.mono (c1 p) le_rfl) hκ c2 (by
      have : Q.κ (S.n ω) * (δ / 4 * S.k ω) ≤ Q.κ (S.n ω) * (δ / 4 * S.sz ω) := by
        gcongr; exact S.le_sz ω
      have := mul_pos hP (show 0 < 3 * (δ / 4 * S.k ω) -
        Q.κ (S.n ω) * (C * S.sz ω + c * S.sz ω + δ / 4 * S.k ω) by linarith)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ]
      linarith [hx ω]) e (spare_ind (fun a : Pol K => a.coeff e ∈ O) (by simp) fun _ _ => hT _ _ _)
  refine ⟨F, h1, h2.trans ?_, h3⟩
  calc _ ≤ exp (δ / 4 * S.k ω) * (exp (δ / 4 * S.k ω) * exp (δ / 4 * S.k ω)) := by
        gcongr; linarith [Real.add_one_le_exp (δ / 4 * S.k ω)]
    _ ≤ _ := by simp only [← Real.exp_add, Real.exp_le_exp]; linarith

omit [CharZero K] in
lemma Built.each_zero (h : Built S (zero K) τ ρ ρ' x T) : Each τ ρ ρ' S T x :=
  Built.each (P := Unit) (O := ⊤) (fun a _ h => by simp [zero_apply h]) (fun _ => h) (by simp) (by simp)

end

/-- Construction for product formula used in `Cost.HasComplexityLe.product`. -/
def Pol.over (O : Subring K) : Subring (Pol K) where
  carrier := {a | ∀ e, a.coeff e ∈ O}
  zero_mem' := by simp
  one_mem' e := by by_cases h : e = 0 <;> simp [AddMonoidAlgebra.one_def, h]
  add_mem' h h' e := by simpa using add_mem (h e) (h' e)
  neg_mem' h e := by simpa using h e
  mul_mem' h h' e := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left]; exact sum_mem fun _ _ => mul_mem (h _) (h' _)

theorem HasComplexityLe.product [Nonempty P] {y : P → ℕ → ℝ} {E : Finset ℝ} (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasComplexityLe Q (V p) τ ρ ρ' (y p) T) (hx : ∀ n, ∑ p, y p n ≤ card P * x n)
    (hT : ∀ᶠ n in Q.U, ∀ i j, T n i j ∈ Pol.over O) (hE : ∀ n i j, (T n i j).coeff.support ⊆ E)
    {Q' : Base} (hU : Q'.U = Q.U) (hΛ : Q'.Λ = Q.Λ) : HasComplexityLe Q' (Cost.zero K) τ ρ ρ' x T := by
  obtain ⟨U, Λ, κ, _, _, _⟩ := Q'
  subst hU hΛ
  intro Ω S' j hj'
  let S : Scale Q Ω := ⟨S'.F, S'.n, S'.k, S'.ev⟩
  have hj : Linear S j := ⟨hj'.out⟩
  have := Built.each (x := fun ω => x (S.n ω) * j ω) hO (fun p => h p S j hj)
    (fun ω => by rw [← Finset.sum_mul, ← mul_assoc]; gcongr; exact hx _)
    ((S.base hT).mono fun ω h i k =>
      show ∏ t, T _ (i.1 t, i.2 t) (k.1 t, k.2 t) ∈ Pol.over O from Subring.prod_mem _ fun _ _ => h _ _)
  exact (Each.built (S := S') (r := 0) this (hj'.few_card_sums_of_linear E) (fun _ _ _ => support_prod fun _ => hE _ _ _)
    (.of_forall fun _ _ _ _ => sz_zero le_rfl _)).le (.of_forall fun _ => (add_zero _).le) fun _ => rfl

theorem HasComplexityLe.compare {L : Type} [Fintype L] {E : Finset ℝ} {δ : ℝ} (hδ : 0 < δ) (b : L → ℝ)
    (d : ∀ n, A' n → L) (h : HasComplexityLe Q (Cost.zero K) τ ρ ρ' x T)
    (hT : ∀ n i j, T₁ n i j = single (b (d n i.1)) 1 * T n i j)
    (hE : ∀ n i j, (T n i j).coeff.support ⊆ E)
    (hb : ∀ δ > 0, ∀ᶠ n in Q.U, ∀ i j, HasCoefficientBound v (Q.κ n) 0 (b (d n i.1) + δ) (T n i j)) :
    HasComplexityLe Q v τ ρ ρ' (fun n => x n + δ) T₁ := by
  intro Ω S j hj
  let s ω := Finset.univ.image fun a : Fin (j ω) → L => ∑ t, b (a t)
  have l := hj.over s
  have m (A : ℕ → Type) [Low Q A] := Moderate.pi (S.over s) (fun p => j p.1) A
  have := m A; have := m B; have := m A'; have := m B'
  have h1 := ((h _ _ l).pull (T' := fun p => pull ⊤ (fun a => ∑ t, b (d _ (a t)) = p.2) id id id id
    (power (j p.1) (T (S.n p.1)))) (.of_forall fun p => ⟨le_rfl, _, _, _, _, _, _, rfl⟩)).each_zero
  have h2 := h1.built (v := v) (r := fun p => p.2 + δ * j p.1) (l.few_card_sums_of_linear E) (fun p i k => by
    simp only [pull, Matrix.of_apply]; split_ifs; exacts [support_prod fun _ => hE _ _ _, by simp]) <| by
    obtain ⟨η, hη, h⟩ := Linear.hasCoefficientBound_prod (S := S.over s) (j := fun p => j p.1) E v hδ
    filter_upwards [h, (S.over s).base (hb η hη)] with p h h' i k e
    simp only [pull, Matrix.of_apply]; split_ifs with hi
    · exact (h 0 (fun t => b (d _ (i.1 t))) _ (fun t => h' (i.1 t, _) _) (fun _ => hE _ _ _) e).mono
        (by simp [hi.1])
    · simp
  refine .sum s ((h2.smul (·.2) 0 1 (by simp [HasLogSizeLe])).le (.of_forall fun p => by simp; linarith)
    fun _ => rfl) (.of_le hj (fun _ => card L) fun _ => card_sums_le _ _) fun ω a c => ?_
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∑ t, b (d _ (a.1 t)))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, hu.symm]).symm
  simp [power, pull, hT, Finset.prod_mul_distrib]

end GaussianFoundations.Cost
