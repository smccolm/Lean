-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.GatesAndShifts
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.FunnelDirectSums
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.RegisterSizes

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Topology
open Matrix (fromBlocks blockDiagonal)

/-- `sInf (exp '' {x | P x})`, as used in `Cost.least_le`, `Cost.le_least`. -/
def least (P : ℝ → Prop) : ℝ := sInf (exp '' {x | P x})

section
variable {P P' : ℝ → Prop} {x c : ℝ}

lemma least_nonneg : 0 ≤ least P := Real.sInf_nonneg (by simp [Real.exp_nonneg])

lemma least_le (h : ∀ δ > 0, P (x + δ)) : least P ≤ exp x := by
  refine ge_of_tendsto (x := 𝓝[>] x) (Real.continuous_exp.continuousWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact csInf_le ⟨0, by simp [lowerBounds, Real.exp_nonneg]⟩ ⟨y, by simpa using h _ (sub_pos.2 hy), rfl⟩

lemma le_least (h0 : ∃ x, P x) (h : ∀ x, P x → c ≤ exp x) : c ≤ least P :=
  le_csInf (Set.Nonempty.image _ h0) (by simpa)

lemma least_mono (h0 : ∃ x, P x) (h : ∀ x, P x → ∀ δ > 0, P' (x + δ)) : least P' ≤ least P :=
  le_least h0 fun x hx => least_le (h x hx)

end

variable {K A s ι κ μ ν : Type} [Field K] [CharZero K] [Ring A] {Φ : Coeffs K A} [Fintype s]
  [DecidableEq s] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {v : AbsoluteValue K ℝ}
  {ε δ x y ρ : ℝ} {b j : ℕ} {m : Matrix ι κ (Lam A s)}

omit [CharZero K] in
lemma MLe.congr {Q : Base} {X : ℕ → Type} {Y : Type} [∀ n, Fintype (X n)] [Fintype Y] {τ ρ' : ℝ}
    {m m' : ∀ n, Matrix ι κ (Op K (X n) Y)} (h : ∀ᶠ n in Q.U, m n = m' n) :
    MLe Q v τ ρ ρ' x m ↔ MLe Q v τ ρ ρ' x m' := by
  constructor <;>
    exact fun a => HasComplexityLe.weaken a (fun δ hδ => by simp [hδ.le]) (h.mono fun _ h => by rw [h]) le_rfl

namespace Coeffs

omit [CharZero K] in
lemma bounded_zero (Φ : Coeffs K A) : Φ.Bounded (zero K) := fun a => ⟨0, fun b hb => .of_forall
  fun n i j => le_trans (by by_cases h : Φ.val a n i j = 0 <;> simp [h, zero_apply])
    (Real.one_le_exp (by positivity))⟩

lemma le_any (h : ∀ i k g, Φ.Tiny v ε (1 * g.2.toAdd + y) ((m i k).coeff g)) (hδ : 0 < δ) :
    MLe (Φ.base ε) v 0 0 0 (y + δ) fun n => m.map (Φ.rep b n) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact HasComplexityLe.zero fun _ => Matrix.ext fun i => isEmptyElim i.1.1
  obtain ⟨E, hE⟩ := Φ.exists_support m
  exact (HasComplexityLe.any E y hδ (T := fun n => flat (m.map (Φ.rep b n))) (fun _ _ _ => hE _ _ _ _ _ _) fun δ hδ =>
    (eventually_hasCoefficientBound_entry h hδ).mono fun _ h _ _ => h _ _ _ _ _).le (by simp) fun _ => rfl

lemma le_local (h : ∀ i k, m i k ∈ Φ.intLoc s v ε) (hε : 0 < ε) (hδ : 0 < δ) :
    MLe (Φ.base ε) v 0 ρ ρ (ρ * log (Nat.card (Gam s)) + δ) fun n => m.map (Φ.rep b n) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact HasComplexityLe.zero fun _ => Matrix.ext fun i => isEmptyElim i.1.1
  have := Fintype.ofFinite (Gam s)
  obtain ⟨E, hE⟩ := Φ.exists_support m
  refine (HasComplexityLe.trivial (T := fun n => flat (m.map (Φ.rep b n))) (fun _ => Gam s)
    (fun n γ i k => Φ.entry (m i.1 k.1) n (fun γ' => γ = γ' ∧ ∀ t, i.2.2 t = (γ.1 (k.2.2 t, ⊥)).1)
      i.2.1 k.2.1) (fun _ γ i k => ∀ t, i t = (γ.1 (⊥, k t)).2) E 0 hδ (fun n i k => ?_)
    (fun _ _ _ _ => hE _ _ _ _ _ _) fun δ hδ => (eventually_hasCoefficientBound_entry (m := m) (θ := 1) (y := fun _ => 0)
      (fun i k => by simpa using tiny_of_int hε (intLoc_le (h i k))) hδ).mono
      fun _ h _ _ _ => h _ _ _ _ _).le (by simp) fun _ => rfl
  simp only [flat, rep, entry, Matrix.of_apply, Matrix.map_apply, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨a, c, e⟩ := local_of_intLoc (h _ _) g (Finsupp.mem_support_iff.1 hg)
  rw [Finset.sum_eq_single_of_mem g.1 (by simp) fun γ _ h => by simp [h], ← ite_and]
  congr 1; simp [Takes, e, loc, forall_and, and_comm]

omit [CharZero K] in
lemma rep_shift (Φ : Coeffs K A) (b : ℕ) (m : Matrix ι κ (Lam A s)) (e : ι → ℝ) : ∀ᶠ n in Φ.U, ∀ i k,
    Φ.rep b n (shift A s (e i) * m i k) = (single (e i) 1 : Pol K) • Φ.rep b n (m i k) := by
  refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
  filter_upwards [Φ.rep_mul b (shift A s (e i)) (m i k), Φ.rep_term (s := s) b] with n h h'
  rw [h, shift, h'.2]; simp

end Coeffs

namespace Sizes
variable (z : Sizes)

/-- `4 ^ (i - j) * z.q i`, as used in `Cost.Sizes.Within`. -/
def bits (i j : ℕ) : ℕ := 4 ^ (i - j) * z.q i

lemma talk (c : ℝ) (hδ : 0 < δ) : ∀ᶠ i in atTop, z.ρ i * c < δ :=
  (z.tendsto.mul_const c).eventually_lt_const (by simpa)

variable (Φ j v ε m x) in
/-- Predicate for limiting complexity used in `Cost.Sizes.Within.mono`, `Cost.Sizes.within_shift`. -/
def Within : Prop :=
  ∀ᶠ i in atTop, MLe (Φ.base ε) v 1 (z.ρ i) 0 x fun n => m.map (Φ.rep (z.bits i j) n)

variable (Φ s j v ε) in
/-- Construction for limiting complexity used in `Cost.Sizes.cost_auxFunctional_shift`, `Cost.Sizes.product`. -/
def cost : MatFun (Lam A s) := fun _ _ _ _ m => least fun x => z.Within Φ v ε x j m

variable {z}

omit [CharZero K] in
lemma Within.mono (h : z.Within Φ v ε x j m) (hx : x ≤ y) : z.Within Φ v ε y j m :=
  Eventually.mono h fun _ h => h.le hx fun _ => rfl

lemma exists_within (hv : Φ.Bounded v) (hε : 0 < ε) : ∃ x, z.Within Φ v ε x j m := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, ∀ i k, ∀ g ∈ (m i k).coeff.support,
      Φ.Tiny v ε (1 * g.2.toAdd + y) ((m i k).coeff g) := by
    refine (eventually_all.2 fun i => eventually_all.2 fun k =>
      (Finset.eventually_all _).2 fun g _ => ?_).exists (f := atTop)
    obtain ⟨r, h⟩ := hv ((m i k).coeff g)
    exact (eventually_ge_atTop (ε * r - g.2.toAdd)).mono fun y hy => (h.tiny hε).mono (by linarith)
  refine ⟨y + 1 + log (card (Option κ)), .of_forall fun i => ?_⟩
  refine ((Φ.le_any (m := m) (y := y) (fun i k g => ?_) one_pos).mul (m' := fun _ => 1) ?_
    (joins_left _) (by simp)).le le_rfl (by simp)
  · by_cases h : (m i k).coeff g = 0
    exacts [h ▸ .zero, hy i k g (by simpa)]
  refine HasComplexityLe.le ((HasComplexityLe.one (fun n => Option κ × Φ.Ix n × Reg s (z.bits i j)) fun _ => Reg s (z.bits i j)).pull
    fun n => ⟨⊤, ⊤, .map some id, id, .map some id, id, Matrix.ext fun a c => ?_⟩) (fun n => ?_) fun _ => rfl
  · by_cases h : a.1.1 = c.1.1 <;> simp [pull, flat, Matrix.one_apply, Prod.ext_iff, h]
  · rw [Fintype.card_prod (Option κ), Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    linarith

omit [CharZero K] in
lemma within_shift (e : ℝ) (h : z.Within Φ v ε x j m) : z.Within Φ v ε (x - e) j (shift A s e • m) :=
  Eventually.mono h fun i h => (HasComplexityLe.smul h e v.map_one).weaken (fun δ hδ => .of_forall fun _ => by linarith)
    ((Φ.rep_shift (z.bits i j) m fun _ => e).mono fun n h => Matrix.ext fun _ _ => by simp [flat, h]) le_rfl

lemma cost_auxFunctional_shift (hv : Φ.Bounded v) (hε : 0 < ε) (e : ℝ) (m : Matrix ι κ (Lam A s)) :
    exp e * z.cost s Φ v ε j (shift A s e • m) ≤ z.cost s Φ v ε j m :=
  le_least (exists_within hv hε) fun x h => by
    rw [← le_div_iff₀' (by positivity), ← Real.exp_sub]
    exact least_le fun δ hδ => (within_shift e h).mono (by linarith)

lemma complexity_fromBlocks_le_add (hv : Φ.Bounded v) (hε : 0 < ε) (m : Matrix ι κ (Lam A s)) (m' : Matrix μ ν (Lam A s)) :
    z.cost s Φ v ε j (fromBlocks m 0 0 m') ≤ z.cost s Φ v ε j m + z.cost s Φ v ε j m' := by
  rw [← sub_le_iff_le_add]
  refine le_least (exists_within hv hε) fun x h => sub_le_comm.1 <|
    le_least (exists_within hv hε) fun y h' => ?_
  rw [sub_le_iff_le_add', ← Real.exp_log (x := exp x + exp y) (by positivity)]
  refine least_le fun δ hδ => ?_
  filter_upwards [h, h', z.talk (log 2) hδ] with i h h' t
  refine ((h.part (Sum.getLeft? (β := μ)) (Sum.getLeft? (β := ν))).add (h'.part Sum.getRight? Sum.getRight?)
    one_pos (by linarith [z.ρ_pos i])).le (by simpa using t.le) fun n => Matrix.ext ?_
  rintro (a | a) (c | c) <;> simp

lemma one_add_complexity_le_fromBlocks_one (hv : Φ.Bounded v) (hε : 0 < ε) (h0 : 0 < z.cost s Φ v ε j m) :
    1 + z.cost s Φ v ε j m ≤ z.cost s Φ v ε j (fromBlocks (1 : Matrix Unit Unit (Lam A s)) 0 0 m) := by
  generalize ec : z.cost s Φ v ε j m = c at h0
  have low {w} (h : ∀ δ > 0, z.Within Φ v ε (w + δ) j m) : log c ≤ w :=
    (Real.log_le_iff_le_exp h0).2 (ec ▸ least_le h)
  rcases isEmpty_or_nonempty ι with _ | _
  · linarith [low (w := log c - 1) fun _ _ => .of_forall fun _ =>
      HasComplexityLe.zero fun _ => Matrix.ext fun i => isEmptyElim i.1.1]
  obtain ⟨y, hy⟩ := z.exists_within (j := j) (m := m) hv hε
  refine le_least (exists_within hv hε) fun x h => ?_
  have key (k r : ℕ) (hr : 0 < r) (hk : r ≤ k) : c ^ r * k.choose r ≤ exp x ^ k := by
    have c0 := Nat.choose_pos hk
    have := low (w := (k * x - log (k.choose r)) / r) fun δ hδ => by
      filter_upwards [h, hy, z.talk (δ := r * δ) (log (k.choose r)) (by positivity)] with i h hy t
      refine MLe.unit ((MLe.congr ((Φ.rep_term (s := s) (z.bits i j)).mono fun n h => ?_)).1 h) hy hr hk ?_
      · refine Matrix.ext ?_; rintro (a | a) (c | c) <;> simp [h.1]
      · rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith
    rw [le_div_iff₀ (by positivity)] at this
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp; linarith
  by_contra! hx
  have t := (tendsto_self_mul_const_pow_of_lt_one (r := exp x / (c + 1)) (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))).add (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := 1 / (c + 1)) (by positivity) ((div_lt_one (by positivity)).2 (by linarith)))
  obtain ⟨k, hk⟩ := (t.eventually_lt_const (u := 1) (by simp)).exists
  rw [div_pow, div_pow, ← mul_div_assoc, ← add_div, div_lt_one (by positivity), add_pow,
    Finset.sum_range_succ'] at hk
  have := Finset.sum_le_sum (s := .range k) fun r hr => key k (r + 1) (by simp) (Finset.mem_range.1 hr)
  simp at hk this; linarith

theorem isComplexityMeasure_limit (hv : Φ.Bounded v) (hε : 0 < ε) :
    IsComplexityMeasure (Φ.int s v ε) (Φ.intLoc s v ε) (z.cost s Φ v ε j) where
  nonneg _ := least_nonneg
  one := (least_le (x := 0) fun δ hδ => .of_forall fun i =>
    (MLe.congr ((Φ.rep_term (s := s) (z.bits i j)).mono fun n h => Matrix.ext (by simp [h.1]))).1
      (((OLe.one _ (Φ.base ε) v 1 _ 0 _).single () ()).le (by linarith) fun _ => rfl)).trans (by simp)
  left f m hf := least_mono (exists_within hv hε) fun x h δ hδ => Eventually.mono h fun i h =>
    (MLe.congr (Φ.rep_matrix _ f m)).1 <| ((Φ.le_any (m := f) (y := 0)
      (fun i k => by simpa using Φ.tiny_of_int hε (hf i k)) hδ).mul h (joins_left _) (by simp)).le
      (by linarith) fun _ => rfl
  right m a ha := least_mono (exists_within hv hε) fun x h δ hδ => by
    filter_upwards [h, z.talk (log (Nat.card (Gam s))) (half_pos hδ)] with i h t
    exact (MLe.congr (Φ.rep_matrix _ m a)).1 <| (h.mul (Φ.le_local ha hε (half_pos hδ)) (joins_right _)
      (by simp)).le (by linarith) fun _ => rfl
  tri a x b := least_mono (exists_within hv hε) fun x h δ hδ => by
    filter_upwards [h.mono (le_add_of_nonneg_right hδ.le)] with i h
    simp only [Matrix.fromBlocks_map, Matrix.map_zero, Coeffs.rep_zero] at h ⊢
    exact h.tri
  add := complexity_fromBlocks_le_add hv hε
  unit _ := one_add_complexity_le_fromBlocks_one hv hε
  smul e m := by
    have a := z.cost_auxFunctional_shift (j := j) hv hε e m
    have b := z.cost_auxFunctional_shift (j := j) hv hε (-e) (shift A s e • m)
    rw [smul_smul, show shift A s (-e) * shift A s e = 1 by simp [shift, term]; rfl, one_smul] at b
    exact le_antisymm (by rwa [Real.exp_neg, le_inv_mul_iff₀ (by positivity)]) b
  copies r hr a c := congrArg least <| funext fun x => propext <| eventually_congr <| .of_forall fun i => by
    simp only [Matrix.fromBlocks_map, Matrix.map_zero, Coeffs.rep_zero, Matrix.blockDiagonal_map]
    refine .trans (MLe.congr ((Φ.rep_shift (z.bits i j) a fun _ => log r).mono fun n h => ?_)) (MLe.copies hr)
    congr 2; exact funext fun _ => Matrix.ext h

theorem product {P : Type} [Fintype P] {V : P → AbsoluteValue K ℝ} (h : Φ.Covers V) (hε : 0 < ε) :
    card P * z.cost s Φ (zero K) 1 j m ≤ ∑ p, z.cost s Φ (V p) ε j m := by
  have := h.nonempty
  obtain ⟨O, hO, hΦ⟩ := h.integral
  obtain ⟨E, hE⟩ := Φ.exists_support m
  refine le_of_forall_pos_le_add fun η hη => ?_
  have (p : P) : ∃ x, z.Within Φ (V p) ε x j m ∧ exp x < z.cost s Φ (V p) ε j m + η / card P := by
    by_contra! hn
    exact (le_least (exists_within (h.bounded p) hε) hn).not_gt (lt_add_of_pos_right _ (by positivity))
  choose x h1 h2 using this
  have key : z.cost s Φ (zero K) 1 j m ≤ exp (∑ p, (card P : ℝ)⁻¹ • x p) := by
    refine least_le fun δ hδ => Within.mono ?_ (le_add_of_nonneg_right hδ.le)
    filter_upwards [eventually_all.2 h1] with i h1
    refine HasComplexityLe.product hO h1 (fun n => ?_) ?_ (fun _ _ _ => hE _ _ _ _ _ _) rfl rfl
    · rw [Finset.sum_add_distrib, mul_add (card P : ℝ)]; simp [← Finset.mul_sum, -Finset.sum_const]
      simp [mul_add]
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun c =>
      (m a c).coeff.support.eventually_all.2 fun g _ => Φ.ev (hΦ ((m a c).coeff g))] with n h a c e
    simp only [flat, Coeffs.rep, Matrix.of_apply, Matrix.map_apply, Coeffs.coeff_entry]
    exact sum_mem fun g hg => by split_ifs; exacts [h _ _ g hg _ _, zero_mem _]
  have := key.trans (convexOn_exp.map_sum_le (by simp) (by simp) (by simp))
  rw [← Finset.smul_sum, smul_eq_mul, le_inv_mul_iff₀ (by positivity)] at this
  refine this.trans ((Finset.sum_le_sum fun p _ => (h2 p).le).trans ?_)
  simp [Finset.sum_add_distrib, mul_div_cancel₀]

theorem compare (hε : 0 < ε) (b : ι → ℝ)
    (h : ∀ i k, m i k ∈ AddSubgroup.closure {x | ∃ a γ e, Φ.Small v a (b i) ∧ x = term a γ e}) :
    z.cost s Φ v ε j m ≤ z.cost s Φ (zero K) 1 j (.of fun i k => shift A s (-(ε * b i)) * m i k) := by
  refine least_mono (exists_within Φ.bounded_zero one_pos) fun x hx δ hδ => Eventually.mono hx fun i hx => ?_
  obtain ⟨E, hE⟩ := Φ.exists_support (.of fun i k => shift A s (-(ε * b i)) * m i k)
  have t (i k) : ∀ g, Φ.Tiny v ε (ε * b i) ((m i k).coeff g) := by
    refine AddSubgroup.closure_induction ?_ (fun _ => .zero) (fun _ _ _ _ h h' g => (h g).add (h' g))
      (fun _ _ h g => (h g).neg) (h i k)
    rintro _ ⟨a, γ, e, h, rfl⟩ g
    by_cases e : g = (γ, .ofAdd e) <;> simp [term, e, h.tiny hε, Coeffs.Tiny.zero]
  have h1 := HasComplexityLe.product (P := Unit) (O := ⊤) (Q' := Φ.base ε) (V := fun _ => zero K)
    (fun a _ h => by simp [zero_apply h]) (fun _ => hx) (fun n => (by simp : ∀ y : ℝ,
      ∑ _ : Unit, y ≤ card Unit * y) _) (.of_forall fun _ _ _ _ => trivial)
    (fun _ _ _ => hE _ _ _ _ _ _) rfl rfl
  refine (h1.compare (v := v) (T₁ := fun n => .of fun a c => single (ε * b a.1.1) 1 *
    flat ((Matrix.of fun i k => shift A s (-(ε * b i)) * m i k).map (Φ.rep (z.bits i j) n)) a c)
    hδ (ε * b ·) (fun _ => Prod.fst)
    (fun _ _ _ => rfl) (fun _ _ _ => hE _ _ _ _ _ _) fun δ hδ =>
    (Φ.eventually_hasCoefficientBound_entry (m := .of fun i k => shift A s (-(ε * b i)) * m i k) (θ := 0) (y := (ε * b ·))
      (fun i k g => by simpa [shift, term] using t i k _) hδ).mono fun _ h _ _ => h _ _ _ _ _).weaken
    (fun δ hδ => .of_forall fun _ => by linarith)
    ((Φ.rep_shift (z.bits i j) m fun i => -(ε * b i)).mono fun n h => Matrix.ext fun _ _ => ?_) le_rfl
  simp [flat, h, ← mul_assoc, ← AddMonoidAlgebra.one_def]

end Sizes
end GaussianFoundations.Cost
