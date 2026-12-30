-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cost
open Filter Topology
open Fintype (card)
open Real (log exp)

/-- Structure for moderate numbers with fields including `U`, `Λ`, `κ`, `one_le`. See `Cost.Low.pi`. -/
structure Base where
  /-- Field of `Base` used by `Cost.Base.slight`, `Cost.Scale.base`. -/
  U : Filter ℕ
  /-- Field of `Base` used by `Cost.Base.slight`, `Cost.HasComplexityLe.shot`. -/
  Λ : ℕ → ℝ
  /-- Field of `Base` used by `Cost.Base.slight`, `Cost.Scale.slight`. -/
  κ : ℕ → ℝ
  one_le (n) : 1 ≤ Λ n
  nonneg (n) : 0 ≤ κ n
  tendsto : Tendsto (fun n => κ n * Λ n) U (𝓝 0)

lemma Base.slight (Q : Base) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in Q.U, Q.κ n * (C * Q.Λ n) ≤ δ := by
  have := Q.tendsto.const_mul C
  filter_upwards [this.eventually_le_const (by simpa using hδ)] with n h
  linarith

/-- Structure for moderate numbers with fields `F`, `n`, `k`, `ev`. See `Cost.Poly.ev`. -/
structure Scale (Q : Base) (Ω : Type) where
  /-- Field of `Scale` used by `Cost.Scale.base`, `Cost.Scale.large`. -/
  F : Filter Ω
  /-- Field of `Scale` used by `Cost.Scale.base`, `Cost.Scale.large`. -/
  n : Ω → ℕ
  /-- Field of `Scale` used by `Cost.Scale.le_sz`, `Cost.Scale.large`. -/
  k : Ω → ℕ
  ev {p : ℕ → ℕ → Prop} : (∀ᶠ n in Q.U, ∀ᶠ k in atTop, p n k) → ∀ᶠ ω in F, p (n ω) (k ω)

/-- In the treatment of moderate numbers, `std` denotes `⟨Q.U.curry atTop, Prod.fst, Prod.snd, id⟩`. -/
def Base.std (Q : Base) : Scale Q (ℕ × ℕ) := ⟨Q.U.curry atTop, Prod.fst, Prod.snd, id⟩

variable {Q : Base} {Ω J : Type} (S : Scale Q Ω)

/-- Construction for moderate numbers used in `Cost.Scale.ev_over`, `Cost.Linear.over`. -/
abbrev Scale.over (s : Ω → Finset J) : Scale Q (Ω × J) :=
  ⟨S.F.comap Prod.fst ⊓ 𝓟 {p | p.2 ∈ s p.1}, fun p => S.n p.1, fun p => S.k p.1,
    fun h => ((S.ev h).comap _).filter_mono inf_le_left⟩

lemma Scale.ev_over {s : Ω → Finset J} {p : Ω × J → Prop} :
    (∀ᶠ w in (S.over s).F, p w) ↔ ∀ᶠ ω in S.F, ∀ u ∈ s ω, p (ω, u) := by
  simp only [eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun ω => ⟨fun h u => h (ω, u) rfl, by rintro h a rfl; exact h a.2⟩)

/-- `Q.Λ (S.n ω) * S.k ω`, as used in `Cost.Scale.le_sz`, `Cost.Scale.sz_nonneg`. -/
def Scale.sz (ω : Ω) : ℝ := Q.Λ (S.n ω) * S.k ω

lemma Scale.le_sz (ω : Ω) : S.k ω ≤ S.sz ω := le_mul_of_one_le_left (by simp) (Q.one_le _)

lemma Scale.sz_nonneg (ω : Ω) : 0 ≤ S.sz ω := le_trans (by simp) (S.le_sz ω)

lemma Scale.base {p : ℕ → Prop} (h : ∀ᶠ n in Q.U, p n) : ∀ᶠ ω in S.F, p (S.n ω) :=
  S.ev (p := fun n _ => p n) (h.mono fun _ h => .of_forall fun _ => h)

lemma Scale.large (c : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ω in S.F, c (S.n ω) ≤ δ * S.k ω :=
  S.ev (p := fun n k => c n ≤ δ * k) (.of_forall fun _ =>
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop _)

lemma Scale.slight (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ω in S.F, Q.κ (S.n ω) * (C * S.sz ω) ≤ δ * S.k ω := by
  filter_upwards [S.base (Q.slight C hδ)] with ω h
  simpa only [Scale.sz, mul_assoc] using mul_le_mul_of_nonneg_right h (S.k ω).cast_nonneg

/-- `∃ C, ∀ᶠ ω in S.F, |f ω| ≤ exp (C * S.sz ω)`, as used in `Cost.Poly.ev`, `Cost.Poly.exp`. -/
def Poly (f : Ω → ℝ) : Prop := ∃ C, ∀ᶠ ω in S.F, |f ω| ≤ exp (C * S.sz ω)

/-- `∀ δ > (0 : ℝ), ∀ᶠ ω in S.F, f ω ≤ exp (δ * S.k ω)`, as used in `Cost.IsSubexponential.of_le`, `Cost.Built.sum`. -/
def IsSubexponential (f : Ω → ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F, f ω ≤ exp (δ * S.k ω)

/-- Conditions for moderate numbers with fields `out`. See `Cost.Linear.over`. -/
class Linear (j : Ω → ℕ) : Prop where
  out : ∃ c : ℕ, ∀ᶠ ω in S.F, j ω ≤ c * S.k ω

instance : Linear S S.k := ⟨1, by simp⟩

/-- Conditions for moderate numbers with fields `out`. See `Cost.Scale.poly`. -/
class Moderate (A : Ω → Type) : Prop where
  out : Poly S fun ω => Nat.card (A ω)

/-- Conditions for moderate numbers with fields `out`. See `Cost.Low.pi`. -/
class Low (Q : Base) (A : ℕ → Type) : Prop where
  out : ∃ C, ∀ᶠ n in Q.U, Nat.card (A n) ≤ exp (C * Q.Λ n)

variable {S}

lemma Linear.of_le {j j' : Ω → ℕ} (h : Linear S j) (m : ℕ) (h' : ∀ᶠ ω in S.F, j' ω ≤ m * j ω) :
    Linear S j' :=
  let ⟨c, h⟩ := h.out
  ⟨m * c, by filter_upwards [h, h'] with ω a b; rw [mul_assoc]; exact b.trans (by gcongr)⟩

lemma Linear.over {j : Ω → ℕ} (h : Linear S j) (s : Ω → Finset J) :
    Linear (S.over s) fun p => j p.1 :=
  let ⟨c, h⟩ := h.out
  ⟨c, S.ev_over.2 (h.mono fun _ h _ _ => h)⟩

namespace Poly
variable {f g : Ω → ℝ}

lemma const (c : ℝ) : Poly S fun _ => c := ⟨1, by
  filter_upwards [S.large (fun _ => |c|) one_pos] with ω h
  linarith [S.le_sz ω, Real.add_one_le_exp (1 * S.sz ω)]⟩

protected lemma exp (C : ℝ) : Poly S fun ω => exp (C * S.sz ω) := ⟨C, by simp⟩

lemma mul (h : Poly S f) (h' : Poly S g) : Poly S fun ω => f ω * g ω := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [h, h'] with ω a b
  rw [abs_mul, add_mul, Real.exp_add]; gcongr

lemma pow (h : Poly S f) (n : ℕ) : Poly S fun ω => f ω ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => exact ih.mul h

lemma mono (h : Poly S f) (h' : ∀ᶠ ω in S.F, |g ω| ≤ f ω) : Poly S g :=
  let ⟨C, h⟩ := h
  ⟨C, by filter_upwards [h, h'] with ω a b using b.trans ((le_abs_self _).trans a)⟩

lemma ev (h : Poly S f) : ∀ᶠ C in atTop, ∀ᶠ ω in S.F, f ω ≤ exp (C * S.sz ω) := by
  obtain ⟨C, h⟩ := h
  filter_upwards [eventually_ge_atTop C] with C' hC
  filter_upwards [h] with ω a
  have := S.sz_nonneg ω
  exact (le_abs_self _).trans (a.trans (by gcongr))

end Poly

variable (S) in
lemma Scale.poly (A : Ω → Type) [∀ ω, Fintype (A ω)] [h : Moderate S A] :
    Poly S fun ω => card (A ω) := by simpa using h.out

instance (A : Type) : Moderate S fun _ => A := ⟨.const _⟩

instance Moderate.prod (A B : Ω → Type) [h : Moderate S A] [h' : Moderate S B] :
    Moderate S fun ω => A ω × B ω := ⟨by simpa using h.out.mul h'.out⟩

instance (A : Type) : Low Q fun _ => A := ⟨Nat.card A, .of_forall fun n => by
  nlinarith [Real.add_one_le_exp (Nat.card A * Q.Λ n), Q.one_le n, (Nat.card A).cast_nonneg (α := ℝ)]⟩

instance Low.prod (A B : ℕ → Type) [h : Low Q A] [h' : Low Q B] : Low Q fun n => A n × B n := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [h, h'] with n a b
  rw [Nat.card_prod, Nat.cast_mul, add_mul, Real.exp_add]; gcongr

instance Low.pi (A : ℕ → Type) [h : Low Q A] (m : ℕ) : Low Q fun n => Fin m → A n := by
  obtain ⟨C, h⟩ := h
  refine ⟨m * C, h.mono fun n a => ?_⟩
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, mul_assoc, Real.exp_nat_mul]; gcongr

variable (S) in
instance Moderate.pi (j : Ω → ℕ) (A : ℕ → Type) [h : Low Q A] [h' : Linear S j] :
    Moderate S fun ω => Fin (j ω) → A (S.n ω) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨c, h'⟩ := h'
  refine ⟨c * |C|, ?_⟩
  filter_upwards [S.base h, h'] with ω a b
  have := Q.one_le (S.n ω)
  rw [Nat.abs_cast, Nat.card_fun, Nat.card_fin, Nat.cast_pow]
  calc _ ≤ exp (|C| * Q.Λ (S.n ω)) ^ j ω := by gcongr; exact a.trans (by gcongr; exact le_abs_self _)
    _ ≤ exp (|C| * Q.Λ (S.n ω)) ^ (c * S.k ω) := pow_le_pow_right₀ (Real.one_le_exp (by positivity)) b
    _ = _ := by rw [← Real.exp_nat_mul, Scale.sz]; push_cast; ring_nf

variable (S) in
/-- `⌊exp (C * S.sz ω)⌋₊ + 1`, as used in `Cost.Scale.le_sp_of_le_exp`, `Cost.Scale.poly_auxiliarySize`. -/
def Scale.sp (C : ℝ) (ω : Ω) : ℕ := ⌊exp (C * S.sz ω)⌋₊ + 1

instance (C : ℝ) (ω : Ω) : NeZero (S.sp C ω) := ⟨Nat.succ_ne_zero _⟩

lemma Scale.le_sp_of_le_exp {C : ℝ} {ω : Ω} {m : ℕ} (h : m ≤ exp (C * S.sz ω)) : m ≤ S.sp C ω :=
  (Nat.le_floor h).trans (Nat.le_succ _)

variable (S) in
lemma Scale.poly_auxiliarySize (C : ℝ) : Poly S fun ω => S.sp C ω := by
  refine ((Poly.const 2).mul (.exp |C|)).mono (.of_forall fun ω => ?_)
  have := S.sz_nonneg ω
  have h1 : exp (C * S.sz ω) ≤ exp (|C| * S.sz ω) := by gcongr; exact le_abs_self _
  have h2 : 1 ≤ exp (|C| * S.sz ω) := Real.one_le_exp (by positivity)
  rw [Nat.abs_cast, Scale.sp]; push_cast
  linarith [Nat.floor_le (Real.exp_nonneg (C * S.sz ω))]

instance (C : ℝ) : Moderate S fun ω => Fin (S.sp C ω) := ⟨by simpa using S.poly_auxiliarySize C⟩

lemma IsSubexponential.of_le {j f : Ω → ℕ} (h : Linear S j) (m : ℕ → ℕ) (hf : ∀ ω, f ω ≤ (j ω + 1) ^ m (S.n ω)) :
    IsSubexponential S f := by
  intro δ hδ
  obtain ⟨c, h⟩ := h
  have key (n) : ∀ᶠ k : ℕ in atTop, (((c * k + 1) ^ m n : ℕ) : ℝ) ≤ exp (δ * k) := by
    have := tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_pow_exp_pos_mul_atTop (2 * m n) hδ).bound one_pos)
    filter_upwards [this, eventually_gt_atTop c] with k a b
    refine le_trans ?_ (by simpa using a : (k : ℝ) ^ (2 * m n) ≤ _)
    norm_cast; rw [pow_mul]; gcongr; nlinarith
  filter_upwards [h, S.ev (.of_forall key)] with ω a b
  exact le_trans (Nat.cast_le.2 ((hf ω).trans (by gcongr))) b

@[to_additive card_sums_le]
lemma card_prods_le {M : Type} [CommMonoid M] [DecidableEq M] [Fintype J] (f : J → M) (k : ℕ) :
    (Finset.univ.image fun w : Fin k → J => ∏ t, f (w t)).card ≤ (k + 1) ^ card J := by
  classical
  refine le_trans (Finset.card_le_card (t := Finset.univ.image fun c : J → Fin (k + 1) =>
    ∏ u, f u ^ (c u : ℕ)) ?_) (Finset.card_image_le.trans (by simp))
  refine Finset.image_subset_iff.2 fun w _ => Finset.mem_image.2 ⟨fun u =>
    ⟨(Finset.univ.filter (w · = u)).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩, by simp, ?_⟩
  rw [← Finset.prod_fiberwise' _ w f]
  simp only [Finset.prod_const]

end GaussianFoundations.Cost
