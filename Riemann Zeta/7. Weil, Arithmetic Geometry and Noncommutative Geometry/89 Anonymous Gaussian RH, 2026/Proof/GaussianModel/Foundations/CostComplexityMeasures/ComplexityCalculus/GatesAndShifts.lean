-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.RegisterMatrices
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.ProductFormula

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Topology
open scoped Classical

variable {K A s : Type} [Field K] [CharZero K] [Ring A] (Φ : Coeffs K A) [Fintype s] [DecidableEq s]

namespace Coeffs

/-- Construction for gates and shifts used in `Cost.Coeffs.rate_le`, `Cost.Coeffs.eventually_hasCoefficientBound_entry`. -/
def base (ε : ℝ) : Base where
  U := Φ.U
  Λ n := 1 + log (Φ.N n)
  κ n := |ε| / Φ.N n
  one_le _ := by simp; positivity
  nonneg _ := by positivity
  tendsto := by
    convert (((tendsto_inv_atTop_zero.add (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1
      one_ne_zero)).const_mul |ε|).comp tendsto_natCast_atTop_atTop).comp Φ.tendsto using 2 <;> simp
    ring

omit [CharZero K] in
lemma exists_idx : ∃ f : ℕ → ℕ, (∀ n, Nonempty (Φ.I (f n))) ∧ ∀ᶠ n in Φ.U, f n = n := by
  obtain ⟨L, h⟩ := Φ.card
  have h := h.mono fun n h => Fintype.card_pos_iff.1 h.1
  obtain ⟨n₀, h0⟩ := h.exists
  exact ⟨fun n => if Nonempty (Φ.I n) then n else n₀, fun n => by dsimp only; split_ifs <;> assumption,
    h.mono fun n h => by simp [h]⟩

/-- `Φ.exists_idx.choose`, as used in `Cost.Coeffs.N_idx`, `Cost.Coeffs.ev`. -/
def idx : ℕ → ℕ := Φ.exists_idx.choose

/-- `Φ.I (Φ.idx n)`, as used in `Cost.Coeffs.rep_eq`, `Cost.Coeffs.rep_add`. -/
abbrev Ix (n : ℕ) := Φ.I (Φ.idx n)

instance (n : ℕ) : Nonempty (Φ.Ix n) := Φ.exists_idx.choose_spec.1 n

omit [CharZero K] in
lemma ev {p : ℕ → Prop} (h : ∀ᶠ n in Φ.U, p n) : ∀ᶠ n in Φ.U, p (Φ.idx n) := by
  filter_upwards [h, Φ.exists_idx.choose_spec.2] with n a b; rwa [idx, b]

omit [CharZero K] in
lemma N_idx : ∀ᶠ n in Φ.U, Φ.N (Φ.idx n) = Φ.N n :=
  Φ.exists_idx.choose_spec.2.mono fun _ => congrArg Φ.N

instance (ε : ℝ) : Low (Φ.base ε) Φ.Ix := by
  obtain ⟨L, h⟩ := Φ.card
  refine ⟨L, ?_⟩
  filter_upwards [Φ.ev h, Φ.N_idx] with n a b
  refine (Nat.cast_le.2 (Nat.card_eq_fintype_card.trans_le a.2)).trans ?_
  rw [b, Nat.cast_pow, Real.exp_nat_mul]; gcongr
  exact (Real.le_exp_log _).trans (by simp [base])

omit [CharZero K] in
lemma val_zero : ∀ᶠ n in Φ.U, Φ.val 0 n = 0 := by simpa using Φ.val_add 0 0

variable (v : AbsoluteValue K ℝ) (ε : ℝ)

/-- Predicate for gates and shifts used in `Cost.Coeffs.Tiny.one`, `Cost.Coeffs.Tiny.add`. -/
def Tiny (r : ℝ) (a : A) : Prop :=
  ∀ δ > 0, ∀ᶠ n in Φ.U, ∀ i j, HasLogSizeLe v ((Φ.base ε).κ n) (r + δ) (Φ.val a (Φ.idx n) i j)

variable {Φ v ε} {r r' θ y : ℝ} {a b : A}

omit [CharZero K] in
lemma Small.tiny (h : Φ.Small v a r) (hε : 0 < ε) : Φ.Tiny v ε (ε * r) a := fun δ hδ => by
  filter_upwards [Φ.ev (h (r + δ / ε) (by simp; positivity)), Φ.N_idx,
    Φ.tendsto.eventually_gt_atTop 0] with n h e n0 i j h0
  have := (Real.log_le_iff_le_exp (v.pos h0)).2 (e ▸ h i j)
  refine (mul_le_mul_of_nonneg_left this (Base.nonneg _ _)).trans (le_of_eq ?_)
  simp only [base, abs_of_pos hε]; field_simp

variable (Φ ε) in
omit [CharZero K] in
lemma rate_le (c : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in Φ.U, (Φ.base ε).κ n * c ≤ δ :=
  ((Φ.base ε).slight c hδ).mono fun _ => le_trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by simp) (Base.one_le _ _)) (Base.nonneg _ _))

namespace Tiny

omit [CharZero K] in
lemma mono (h : Φ.Tiny v ε r a) (hr : r ≤ r') : Φ.Tiny v ε r' a :=
  fun δ hδ => (h δ hδ).mono fun _ h i j => (h i j).mono (by simpa)

omit [CharZero K] in
protected lemma zero : Φ.Tiny v ε r 0 := fun _ _ => (Φ.ev Φ.val_zero).mono fun _ h => by simp [h]

protected lemma one : Φ.Tiny v ε 0 1 := fun _ hδ => (Φ.ev Φ.val_one).mono fun _ h i j => by
  by_cases e : i = j <;> simp [h, e, HasLogSizeLe, hδ.le]

omit [CharZero K] in
lemma add (h : Φ.Tiny v ε r a) (h' : Φ.Tiny v ε r b) : Φ.Tiny v ε r (a + b) := fun δ hδ => by
  filter_upwards [h _ (half_pos hδ), h' _ (half_pos hδ), Φ.ev (Φ.val_add a b),
    Φ.rate_le ε 2 (half_pos hδ)] with n h h' e k i j
  simpa [e] using (HasLogSizeLe.sum (s := .univ) (f := ![Φ.val a _ i j, Φ.val b _ i j]) (c := (2 : ℕ))
    (r := r + δ / 2) (v := v) (by simp [h, h']) ((Φ.base ε).nonneg n)
    (by simp; linarith [Real.add_one_le_exp 2])).mono (r' := r + δ) (by linarith)

omit [CharZero K] in
lemma neg (h : Φ.Tiny v ε r a) : Φ.Tiny v ε r (-a) := fun δ hδ => by
  filter_upwards [h δ hδ, Φ.ev (Φ.val_add (-a) a), Φ.ev Φ.val_zero] with n h e z i j
  rw [neg_add_cancel, z] at e
  simpa [eq_neg_of_add_eq_zero_left e.symm, HasLogSizeLe] using h i j

omit [CharZero K] in
lemma mul (h : Φ.Tiny v ε r a) (h' : Φ.Tiny v ε r' b) : Φ.Tiny v ε (r + r') (a * b) := fun δ hδ => by
  obtain ⟨C, hC⟩ := Low.out (Q := Φ.base ε) (A := Φ.Ix)
  have h3 : 0 < δ / 3 := by positivity
  filter_upwards [h _ h3, h' _ h3, Φ.ev (Φ.val_mul a b), hC, (Φ.base ε).slight C h3] with n h h' e c k i j
  rw [e, Matrix.mul_apply]
  rw [Nat.card_eq_fintype_card] at c
  exact (HasLogSizeLe.sum (fun _ _ => (h _ _).mul (h' _ _)) (Base.nonneg _ _) c).mono (by linarith)

end Tiny

lemma tiny_of_int (hε : 0 < ε) {x : Lam A s} (h : x ∈ Φ.int s v ε) :
    ∀ g, Φ.Tiny v ε g.2.toAdd (x.coeff g) := by
  have (a : A) (g g' : Gam s × Multiplicative ℝ) (h : Φ.Tiny v ε g.2.toAdd a) :
      Φ.Tiny v ε g'.2.toAdd ((MonoidAlgebra.single g a).coeff g') := by
    by_cases e : g' = g <;> simp [e, h, Tiny.zero]
  induction h using Subring.closure_induction with
  | mem x h =>
    obtain ⟨a, γ, e, h, rfl⟩ := h
    exact fun g => this _ _ _ ((h.tiny hε).mono (by field_simp; rfl))
  | zero => exact fun _ => .zero
  | one => exact fun g => this _ _ _ .one
  | add x y _ _ h h' => exact fun g => (h g).add (h' g)
  | neg x _ h => exact fun g => (h g).neg
  | mul x y _ _ h h' =>
    intro g
    rw [MonoidAlgebra.coeff_mul_apply_left]
    exact Finset.sum_induction _ _ (fun _ _ => Tiny.add) .zero fun u _ => ((h u).mul (h' _)).mono (by simp)

omit [CharZero K] [Fintype s] in
lemma intLoc_le : Φ.intLoc s v ε ≤ Φ.int s v ε :=
  Subring.closure_mono fun _ ⟨a, _, _, e, h⟩ => ⟨a, _, e, h⟩

omit [CharZero K] [Fintype s] in
lemma local_of_intLoc {x : Lam A s} (h : x ∈ Φ.intLoc s v ε) :
    ∀ g, x.coeff g ≠ 0 → ∃ a b, g.1 = loc a b := by
  induction h using Subring.closure_induction with
  | mem x h =>
    obtain ⟨a, b, c, e, -, rfl⟩ := h
    exact fun g h => ⟨b, c, by rw [(Finsupp.single_apply_ne_zero.1 h).1]⟩
  | zero => simp
  | one => exact fun g h => ⟨1, 1, by rw [(Finsupp.single_apply_ne_zero.1 h).1]; rfl⟩
  | add x y _ _ h h' => exact fun g h0 => by_cases (fun e : x.coeff g = 0 => h' g (by simpa [e] using h0)) (h g)
  | neg x _ h => exact fun g h0 => h g (by simpa using h0)
  | mul x y _ _ h h' =>
    intro g h0
    rw [MonoidAlgebra.coeff_mul_apply_left] at h0
    obtain ⟨u, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    obtain ⟨a, b, e⟩ := h u (left_ne_zero_of_mul h0)
    obtain ⟨a', b', e'⟩ := h' _ (right_ne_zero_of_mul h0)
    exact ⟨a * a', b * b', by rw [inv_mul_eq_iff_eq_mul.1 e', e]; rfl⟩

variable (Φ) in
/-- Construction for gates and shifts used in `Cost.Coeffs.coeff_entry`, `Cost.Coeffs.eventually_hasCoefficientBound_entry`. -/
def entry (x : Lam A s) (n : ℕ) (P : Gam s → Prop) (i j : Φ.Ix n) : Pol K :=
  ∑ g ∈ x.coeff.support, if P g.1 then single g.2.toAdd (Φ.val (x.coeff g) _ i j) else 0

omit [Fintype s] in
omit [CharZero K] in
lemma coeff_entry (x : Lam A s) (n P i j e) : (Φ.entry x n P i j).coeff e =
    ∑ g ∈ x.coeff.support, if P g.1 ∧ g.2.toAdd = e then Φ.val (x.coeff g) _ i j else 0 := by
  simp only [entry, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  congr! 1 with g; by_cases h : P g.1 <;> simp [h, Finsupp.single_apply]

variable (Φ) in
omit [Fintype s] in
omit [CharZero K] in
lemma exists_support {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) :
    ∃ E : Finset ℝ, ∀ a b n P i j, (Φ.entry (m a b) n P i j).coeff.support ⊆ E := by
  refine ⟨Finset.univ.biUnion fun p : ι × κ => (m p.1 p.2).coeff.support.image (·.2.toAdd),
    fun a b n P i j e he => ?_⟩
  rw [Finsupp.mem_support_iff, coeff_entry] at he
  obtain ⟨g, hg, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact Finset.mem_biUnion.2 ⟨(a, b), by simp, Finset.mem_image.2 ⟨g, hg, (ite_ne_right_iff.1 h).1.2⟩⟩

omit [Fintype s] in
omit [CharZero K] in
lemma eventually_hasCoefficientBound_entry {ι κ : Type} [Fintype ι] [Fintype κ] {m : Matrix ι κ (Lam A s)} {y : ι → ℝ}
    (h : ∀ a b g, Φ.Tiny v ε (θ * g.2.toAdd + y a) ((m a b).coeff g)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Φ.U, ∀ a b P i j, HasCoefficientBound v ((Φ.base ε).κ n) θ (y a + δ) (Φ.entry (m a b) n P i j) := by
  refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
  filter_upwards [(m a b).coeff.support.eventually_all.2 fun g _ => h a b g _ (half_pos hδ),
    Φ.rate_le ε (m a b).coeff.support.card (half_pos hδ)] with n h k P i j e
  rw [coeff_entry]
  refine (HasLogSizeLe.sum (r := θ * e + y a + δ / 2) (c := (m a b).coeff.support.card) (fun g hg => ?_)
    (Base.nonneg _ _) (le_trans (by simp) (Real.add_one_le_exp _))).mono (by linarith)
  split_ifs with h1; exacts [h1.2 ▸ h g hg i j, .zero]

end Coeffs

/-- `Fin m → s → Bool`, as used in `Cost.Coeffs.rep_eq`, `Cost.Coeffs.rep_add`. -/
abbrev Reg (s : Type) (m : ℕ) := Fin m → s → Bool

/-- `∀ t, (i.1 t, i.2 t) = γ.1 (j.1 t, j.2 t)`, as used in `Cost.Coeffs.rep_eq`, `Cost.Coeffs.rep_single`. -/
def Takes {m : ℕ} (i j : Reg s m × Reg s m) (γ : Gam s) : Prop := ∀ t, (i.1 t, i.2 t) = γ.1 (j.1 t, j.2 t)

namespace Coeffs
variable (m : ℕ)

/-- Construction for gates and shifts used in `Cost.Coeffs.rep_eq`, `Cost.Coeffs.rep_add`. -/
def rep (n : ℕ) (x : Lam A s) : Op K (Φ.Ix n × Reg s m) (Reg s m) :=
  .of fun i j => Φ.entry x n (Takes (i.1.2, i.2) (j.1.2, j.2)) i.1.1 j.1.1

omit [Fintype s] in
omit [CharZero K] in
@[simp] lemma rep_zero (n : ℕ) : Φ.rep m n (0 : Lam A s) = 0 := Matrix.ext (by simp [rep, entry])

omit [Fintype s] in
omit [CharZero K] in
lemma rep_eq : ∀ᶠ n in Φ.U, ∀ (x : Lam A s) F, x.coeff.support ⊆ F → ∀ i j, Φ.rep m n x i j = ∑ g ∈ F,
    if Takes (i.1.2, i.2) (j.1.2, j.2) g.1 then single g.2.toAdd (Φ.val (x.coeff g) _ i.1.1 j.1.1) else 0 :=
  (Φ.ev Φ.val_zero).mono fun n h x F hF i j =>
    Finset.sum_subset hF fun g _ hg => by simp [Finsupp.notMem_support_iff.1 hg, h]

omit [Fintype s] in
omit [CharZero K] in
lemma rep_single : ∀ᶠ n in Φ.U, ∀ (g : Gam s × _) a i j, Φ.rep m n (.single g a) i j =
    if Takes (i.1.2, i.2) (j.1.2, j.2) g.1 then single g.2.toAdd (Φ.val a _ i.1.1 j.1.1) else 0 :=
  (Φ.rep_eq m).mono fun n h g a i j => by rw [h (.single g a) {g} Finsupp.support_single_subset]; simp

omit [Fintype s] in
omit [CharZero K] in
lemma rep_add (x y : Lam A s) : ∀ᶠ n in Φ.U, Φ.rep m n (x + y) = Φ.rep m n x + Φ.rep m n y := by
  filter_upwards [Φ.rep_eq (s := s) m, (x.coeff.support ∪ y.coeff.support).eventually_all.2
    fun g _ => Φ.ev (Φ.val_add (x.coeff g) (y.coeff g))] with n h h'
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, h (x + y) _ Finsupp.support_add, h x _ Finset.subset_union_left,
    h y _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g hg => by simp [h' g hg, ite_add_ite]

omit [CharZero K] in
lemma rep_mul (x y : Lam A s) : ∀ᶠ n in Φ.U, Φ.rep m n (x * y) = Φ.rep m n x * Φ.rep m n y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' h h' =>
    filter_upwards [h, h', Φ.rep_add m x x', Φ.rep_add m (x * y) (x' * y)] with n a b c d
    simp only [add_mul, a, b, c, d]
  | single g a =>
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y y' h h' =>
    filter_upwards [h, h', Φ.rep_add m y y', Φ.rep_add m (.single g a * y) (.single g a * y')] with n a b c d
    simp only [mul_add, a, b, c, d]
  | single g' b =>
  filter_upwards [Φ.rep_single (s := s) m, Φ.ev (Φ.val_mul a b)] with n h e
  refine Matrix.ext fun i j => ?_
  have t (u w : Reg s m) : Takes (u, w) (j.1.2, j.2) g'.1 ↔
      w = (fun t => (g'.1.1 (j.1.2 t, j.2 t)).2) ∧ u = fun t => (g'.1.1 (j.1.2 t, j.2 t)).1 := by
    rw [funext_iff, funext_iff, and_comm]; simp [Takes, Prod.ext_iff, forall_and]
  simp only [MonoidAlgebra.single_mul_single, Matrix.mul_apply, h, e, t, Fintype.sum_prod_type, ite_and,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Takes]
  simp only [← AddMonoidAlgebra.singleAddHom_apply, map_sum]

omit [CharZero K] in
lemma rep_matrix {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (x : Matrix ι κ (Lam A s))
    (y : Matrix κ μ (Lam A s)) :
    ∀ᶠ n in Φ.U, x.map (Φ.rep m n) * y.map (Φ.rep m n) = (x * y).map (Φ.rep m n) := by
  have (i : ι) (j : μ) (F : Finset κ) : ∀ᶠ n in Φ.U,
      ∑ k ∈ F, Φ.rep m n (x i k) * Φ.rep m n (y k j) = Φ.rep m n (∑ k ∈ F, x i k * y k j) := by
    induction F using Finset.cons_induction with
    | empty => simp
    | cons k F hk ih =>
      filter_upwards [ih, Φ.rep_mul m (x i k) (y k j),
        Φ.rep_add m (x i k * y k j) (∑ k ∈ F, x i k * y k j)] with n a b c
      simp only [Finset.sum_cons, a, b, c]
  exact (eventually_all.2 fun i => eventually_all.2 fun j => this i j .univ).mono fun _ => Matrix.ext

/-- Construction for gates and shifts used in `Cost.Coeffs.gate_one`, `Cost.Coeffs.rep_term`. -/
def gate (n : ℕ) (γ : Gam s) : Op K (Φ.Ix n × Reg s m) (Reg s m) :=
  .of fun i j => if Takes (i.1.2, i.2) (j.1.2, j.2) γ ∧ i.1.1 = j.1.1 then 1 else 0

omit [CharZero K] in
@[simp] lemma gate_one (n : ℕ) : Φ.gate m n (1 : Gam s) = 1 := Matrix.ext fun i j => by
  simp only [gate, Matrix.of_apply, Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  simp [Takes, Prod.ext_iff, forall_and, ← funext_iff]; tauto

omit [CharZero K] in
lemma rep_term : ∀ᶠ n in Φ.U, Φ.rep m n (1 : Lam A s) = 1 ∧
    ∀ (γ : Gam s) e, Φ.rep m n (term 1 γ e) = (single e 1 : Pol K) • Φ.gate m n γ := by
  filter_upwards [Φ.rep_single (s := s) m, Φ.ev Φ.val_one] with n h e
  refine (and_iff_right_of_imp fun h => (h 1 0).trans (by simp [← AddMonoidAlgebra.one_def])).2
    fun γ _ => Matrix.ext fun i j => ?_
  by_cases h1 : i.1.1 = j.1.1 <;> simp [term, h, e, gate, h1]

end Coeffs
end GaussianFoundations.Cost
