-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.ZeroOneArrays

noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Finset

open Classical in
/-- `if p then 1 else 0`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.ind_eq`, `Cost.MonotoneAdditiveFunctionalsPrice.ind_and`. -/
def ind (p : Prop) : ℤ := if p then 1 else 0

lemma ind_eq (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by unfold ind; congr

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases p <;> by_cases q <;> simp [ind, *]

lemma abs_ind (p : Prop) : |(ind p : ℝ)| ≤ 1 := by by_cases p <;> simp [ind, *]

lemma ind_forall {ι : Type} [Fintype ι] (p : ι → Prop) : ind (∀ i, p i) = ∏ i, ind (p i) := by
  classical simp [ind_eq, Finset.prod_boole]

section Weights
variable {α β : Type} [Fintype α] [Fintype β]

/-- `∑ a, |(m a : ℝ)|`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.mass_le`, `Cost.MonotoneAdditiveFunctionalsPrice.mass_ind`. -/
def mass (m : α → ℤ) : ℝ := ∑ a, |(m a : ℝ)|

lemma mass_nonneg (m : α → ℤ) : 0 ≤ mass m := sum_nonneg fun _ _ => abs_nonneg _

lemma abs_le_mass (m : α → ℤ) (a : α) : |(m a : ℝ)| ≤ mass m :=
  single_le_sum (f := fun a => |(m a : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ a)

lemma mass_le {m : α → ℤ} {b : ℝ} (h : ∀ a, |(m a : ℝ)| ≤ b) : mass m ≤ Fintype.card α * b := by
  simpa [mass] using sum_le_sum (s := univ) fun a _ => h a

lemma mass_comp {m : α → ℤ} {M : α → β → ℤ} {b : ℝ} (h : ∀ a, mass (M a) ≤ b) :
    mass (fun c => ∑ a, m a * M a c) ≤ mass m * b := by
  unfold mass at *
  push_cast
  refine (sum_le_sum fun c _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm, sum_mul]
  exact sum_le_sum fun a _ => by simp only [abs_mul, ← mul_sum]; gcongr; exact h a

lemma mass_ind (a : α) : mass (fun b => ind (a = b)) = 1 := by
  classical simp [mass, ind_eq, apply_ite]

/-- `∑ a, m a * ind (f a = b)`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.contr_pushforwardWeight`, `Cost.MonotoneAdditiveFunctionalsPrice.mass_pushforwardWeight_le`. -/
def pushforwardWeight (f : α → β) (m : α → ℤ) (b : β) : ℤ := ∑ a, m a * ind (f a = b)

lemma mass_pushforwardWeight_le (f : α → β) (m : α → ℤ) : mass (pushforwardWeight f m) ≤ mass m :=
  (mass_comp fun a => (mass_ind (f a)).le).trans (mul_one _).le

@[simp] lemma sum_pushforwardWeight_mul (f : α → β) (m : α → ℤ) (g : β → ℤ) :
    ∑ b, pushforwardWeight f m b * g b = ∑ a, m a * g (f a) := by
  classical
  simp only [pushforwardWeight, sum_mul]; rw [sum_comm]; simp [ind_eq]

variable {P : Type} [Fintype P] [DecidableEq P]

/-- `∑ y : P → α, (∏ p, m p (y p)) * G y`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.contr_ind`, `Cost.MonotoneAdditiveFunctionalsPrice.contr_mul`. -/
def contr (m : P → α → ℤ) (G : (P → α) → ℤ) : ℤ := ∑ y : P → α, (∏ p, m p (y p)) * G y

lemma contr_comp (m : P → α → ℤ) (M : P → α → β → ℤ) (G : (P → β) → ℤ) :
    contr (fun p c => ∑ a, m p a * M p a c) G = contr m fun y => contr (fun p => M p (y p)) G := by
  simp only [contr, Fintype.prod_sum, prod_mul_distrib, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

lemma contr_ind (x : P → α) (G : (P → α) → ℤ) : contr (fun p a => ind (x p = a)) G = G x := by
  classical
  simp only [contr, ← ind_forall, ← funext_iff]; simp [ind_eq]

lemma contr_pushforwardWeight (f : P → α → β) (m : P → α → ℤ) (G : (P → β) → ℤ) :
    contr (fun p => pushforwardWeight (f p) (m p)) G = contr m fun y => G fun p => f p (y p) := by
  unfold pushforwardWeight
  simp only [contr_comp m (fun p a c => ind (f p a = c)), contr_ind]

lemma contr_mul (m : P → α → ℤ) (n : P → β → ℤ) (G : (P → α) → ℤ) (H : (P → β) → ℤ) :
    contr (fun p (c : α × β) => m p c.1 * n p c.2)
      (fun y => (G fun p => (y p).1) * H fun p => (y p).2) = contr m G * contr n H := by
  simp only [contr, sum_mul_sum, ← Fintype.sum_prod_type', prod_mul_distrib]
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun y => by simp; ring

lemma mass_prod (m : P → α → ℤ) : mass (fun y : P → α => ∏ p, m p (y p)) = ∏ p, mass (m p) := by
  simp [mass, Fintype.prod_sum, abs_prod]

lemma mass_prod_le {m : P → α → ℤ} {b : ℝ} (h : ∀ p, mass (m p) ≤ b) :
    mass (fun y : P → α => ∏ p, m p (y p)) ≤ b ^ Fintype.card P := by
  rw [mass_prod, ← card_univ, ← prod_const]
  gcongr with p
  exacts [fun _ _ => mass_nonneg _, h p]

end Weights

variable {P Q α β γ : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype α]
  [Fintype β] [Fintype γ] {b b' : ℝ}

/-- `ind (T.r x)`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.res_of_le`, `Cost.MonotoneAdditiveFunctionalsPrice.val_mul`. -/
def Rel.val (T : Rel P) (x : P → T.L) : ℤ := ind (T.r x)

/-- Predicate for array networks used in `Cost.MonotoneAdditiveFunctionalsPrice.Res.mul`, `Cost.MonotoneAdditiveFunctionalsPrice.Res.mono`. -/
def Res (b : ℝ) (f : (P → α) → ℤ) (g : (P → β) → ℤ) : Prop :=
  ∃ M : P → α → β → ℤ, (∀ p a, mass (M p a) ≤ b) ∧ ∀ x, f x = contr (fun p => M p (x p)) g

variable {f : (P → α) → ℤ} {g : (P → β) → ℤ} {h : (P → γ) → ℤ}

omit [Fintype α] in
lemma Res.mono (H : Res b f g) (hb : b ≤ b') : Res b' f g :=
  let ⟨M, h, e⟩ := H; ⟨M, fun p a => (h p a).trans hb, e⟩

omit [Fintype α] in
lemma Res.trans (H : Res b f g) (H' : Res b' g h) (hb : 0 ≤ b') : Res (b * b') f h := by
  obtain ⟨M, hM, e⟩ := H
  obtain ⟨N, hN, e'⟩ := H'
  refine ⟨fun p a c => ∑ d, M p a d * N p d c, fun p a => (mass_comp (hN p)).trans ?_, fun x => ?_⟩
  · gcongr; exact hM p a
  · rw [contr_comp (fun p => M p (x p)), e, funext e']

omit [Fintype α] in
lemma res_pull (u : P → α → β) (g : (P → β) → ℤ) : Res 1 (fun x => g fun p => u p (x p)) g :=
  ⟨fun p a c => ind (u p a = c), fun _ _ => (mass_ind _).le, fun _ => (contr_ind _ _).symm⟩

lemma res_of_le {T R : Rel P} (H : T.st ≤ R.st) : Res 1 T.val R.val := by
  obtain ⟨m, u, H⟩ := H
  refine ⟨fun p a => pushforwardWeight (fun _ : Unit => u p a) fun _ => ind (m p a),
    fun p a => (mass_pushforwardWeight_le _ _).trans (by simpa [mass] using abs_ind _), fun x => ?_⟩
  rw [contr_pushforwardWeight]
  simp [contr, Rel.val, H, ind_and, ind_forall]

omit [Fintype α] in
lemma Res.mul (H : Res b f g) (u : (P → γ) → ℤ) :
    Res b (fun x : P → γ × α => (u fun p => (x p).1) * f fun p => (x p).2)
      (fun x : P → γ × β => (u fun p => (x p).1) * g fun p => (x p).2) := by
  obtain ⟨M, hM, e⟩ := H
  refine ⟨fun p a => pushforwardWeight (fun c => (a.1, c)) (M p a.2), fun p a => (mass_pushforwardWeight_le _ _).trans (hM _ _),
    fun x => ?_⟩
  rw [contr_pushforwardWeight]
  simp only [e, contr, mul_sum, mul_left_comm]

omit [Fintype α] [Fintype γ] in
lemma Res.push [Nonempty β] (H : Res b f g) (hb : 1 ≤ b) (π : P → Q) (u : P → γ → α) :
    Res (b ^ Fintype.card P) (fun x : Q → γ => f fun p => u p (x (π p)))
      (fun x : Q → P → β => g fun p => x (π p) p) := by
  obtain ⟨M, hM, e⟩ := H
  obtain ⟨d⟩ := ‹Nonempty β›
  let N (q : Q) (a : γ) (p : P) : β → ℤ := if π p = q then M p (u p a) else fun c => ind (d = c)
  refine ⟨fun q a y => ∏ p, N q a p (y p), fun q a => mass_prod_le fun p => ?_, fun x => ?_⟩
  · simp only [N]; split_ifs
    exacts [hM _ _, (mass_ind d).trans_le hb]
  dsimp only
  rw [e]
  refine Fintype.sum_of_injective (fun y q p => if π p = q then y p else d)
    (fun y z h => funext fun p => by simpa using congrFun₂ h (π p) p) _ _ (fun y hy => ?_) fun y => ?_
  · obtain ⟨q, p, h, k⟩ : ∃ q p, π p ≠ q ∧ d ≠ y q p := by
      by_contra! h
      refine hy ⟨fun p => y (π p) p, funext₂ fun q p => ?_⟩
      by_cases k : π p = q <;> simp [k]
      exact h q p k
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ q) (prod_eq_zero (mem_univ p)
      (by simp [N, h, ind, k]))) _
  · simp only [ite_true]
    rw [prod_comm]
    congr 1
    refine prod_congr rfl fun p _ => ?_
    rw [Fintype.prod_eq_single (π p) fun q h => by simp [N, h.symm, ind]]
    simp [N]

omit [Fintype α] in
lemma res_single {Y : Type} [Fintype Y] [Nonempty Y] (a : P) (u : P → α → β) (v : α → Y → β)
    (c : α → Y → Prop) (g : (P → β) → ℤ) : Res (Fintype.card Y)
      (fun x : P → α => ∑ y, ind (c (x a) y) * g fun p => if p = a then v (x a) y else u p (x p)) g := by
  obtain ⟨d⟩ := ‹Nonempty Y›
  refine ⟨fun p z => pushforwardWeight (fun y => if p = a then v z y else u p z)
    fun y => ind (if p = a then c z y else y = d),
    fun p z => (mass_pushforwardWeight_le _ _).trans ((mass_le fun _ => abs_ind _).trans (by simp)), fun x => ?_⟩
  rw [contr_pushforwardWeight]
  refine Fintype.sum_of_injective (fun y p => if p = a then y else d)
    (fun y z h => by simpa using congrFun h a) _ _ (fun y hy => ?_) fun y => ?_
  · obtain ⟨p, h, k⟩ : ∃ p, p ≠ a ∧ y p ≠ d := by
      by_contra! h
      exact hy ⟨y a, funext fun p => by by_cases k : p = a <;> simp [k, h]⟩
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ p) (by simp [h, ind, k])) _
  · rw [Fintype.prod_eq_single a fun q h => by simp [h, ind]]
    simp only [ite_true]
    congr 2; ext p
    by_cases k : p = a <;> simp [k]

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
