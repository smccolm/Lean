-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.MatrixAction

noncomputable section
namespace GaussianFoundations.Theta.Jet
open Polynomial Finset NumberField
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {σ τ : Type} {n k l : σ → ℕ} {f g : σ → K} {p q : σ → K[X]}

/-- `∃ C : ℕ, ∀ s, k s ≤ C * (n s)!`, as used in `Theta.Jet.Tame.pow`, `Theta.Jet.Tame.sum`. -/
def Short (n k : σ → ℕ) : Prop := ∃ C : ℕ, ∀ s, k s ≤ C * (n s)!

namespace Short

theorem comp (h : Short n k) (e : τ → σ) : Short (fun t => n (e t)) fun t => k (e t) := h.imp fun _ h _ => h _
theorem mono (h : Short n k) (e : ∀ s, l s ≤ k s) : Short n l := h.imp fun _ h s => (e s).trans (h s)
theorem blocks (m : ℕ) : Short n fun s => m * (n s)! := ⟨m, fun _ => le_rfl⟩
theorem block : Short n fun s => (n s)! := ⟨1, by simp⟩
theorem const (m : ℕ) : Short n fun _ => m := ⟨m, fun _ => Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)⟩
theorem add : Short n k → Short n l → Short n fun s => k s + l s :=
  fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, fun s => by linarith [h s, h' s]⟩
theorem succ (h : Short n k) : Short n fun s => k s + 1 := h.add (const 1)
theorem sub (h : Short n k) : Short n fun s => k s - l s := h.mono fun _ => Nat.sub_le ..

end Short

/-- Predicate for admissible used in `Theta.Jet.Tame.pow`, `Theta.Jet.Tame.mul`. -/
def Tame (n : σ → ℕ) (f : σ → K) : Prop := ∃ D : Spot K →₀ ℝ, ∀ v s, Spot.abs v (f s) ≤ Real.exp (D v * (n s)!)

theorem finite_one_lt_abs (c : K) : {v : Spot K | 1 < v.abs c}.Finite := by
  refine (((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 K) c).image some).insert none).subset ?_
  rintro (_ | p) h
  · simp
  refine .inr ⟨p, ?_, rfl⟩
  have : 1 < HeightOneSpectrum.adicAbv K p c := h
  rw [HeightOneSpectrum.adicAbv_def] at this
  exact not_le.1 fun e => this.not_ge (mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal p)).2 e)

namespace Tame

theorem comp (h : Tame n f) (e : τ → σ) : Tame (fun t => n (e t)) fun t => f (e t) := h.imp fun _ h _ _ => h _ _
theorem congr (h : Tame n f) (e : ∀ s, g s = f s) : Tame n g := funext e ▸ h

theorem pow (c : K) (h : Short n k) : Tame n fun s => c ^ k s := by
  obtain ⟨C, h⟩ := h
  refine ⟨.ofSupportFinite (fun v => C * max (Spot.abs v c - 1) 0) ((finite_one_lt_abs c).subset fun v h => by simp_all), fun v s => ?_⟩
  have e (j : ℕ) : v.abs (c ^ j) ≤ Real.exp (max (v.abs c - 1) 0) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      refine (v.abs_mul_le ..).trans (mul_le_mul ih ?_ (v.abs_nonneg _) (by positivity))
      linarith [Real.add_one_le_exp (max (v.abs c - 1) 0), le_max_left (v.abs c - 1) 0]
  refine (e _).trans ?_
  rw [← Real.exp_nat_mul, Finsupp.ofSupportFinite_coe, mul_right_comm]; gcongr; exact mod_cast h s

theorem const (c : K) : Tame n fun _ => c := (pow c (.const 1)).congr (by simp)

theorem mul : Tame n f → Tame n g → Tame n fun s => f s * g s := fun ⟨D, h⟩ ⟨E, h'⟩ => ⟨D + E, fun v s => by
  rw [Finsupp.add_apply, add_mul, Real.exp_add]
  exact (v.abs_mul_le ..).trans (mul_le_mul (h ..) (h' ..) (v.abs_nonneg _) (Real.exp_nonneg _))⟩

theorem ite {P : σ → Prop} [DecidablePred P] : Tame n f → Tame n g → Tame n fun s => if P s then f s else g s :=
  fun ⟨D, h⟩ ⟨E, h'⟩ => ⟨D ⊔ E, fun v s => by
    dsimp only; split; exacts [(h v s).trans (by gcongr; simp), (h' v s).trans (by gcongr; simp)]⟩

theorem long_sum {f : σ → ℕ → K} (hl : Short n l) (hk : ∀ s, k s ≤ 2 ^ l s)
    (h : Tame (fun x : Σ s, Fin (k s) => n x.1) fun x => f x.1 x.2) : Tame n fun s => ∑ j ∈ range (k s), f s j := by
  obtain ⟨⟨C, hl⟩, D, h⟩ := And.intro hl h
  refine ⟨(C : ℝ) • .single none (Module.finrank ℚ K) + D, fun v s => ?_⟩
  refine (v.abs_sum_le _ _ (c := C * (n s)!) (d := D v * (n s)!) ?_ fun j hj => h v ⟨s, j, mem_range.1 hj⟩).trans (le_of_eq ?_)
  · calc (#(range (k s)) : ℝ) ≤ 2 ^ l s := by rw [card_range]; exact mod_cast hk s
      _ ≤ Real.exp 1 ^ l s := by gcongr; linarith [Real.add_one_le_exp 1]
      _ ≤ _ := by rw [Real.exp_one_pow]; gcongr; exact mod_cast hl s
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring_nf

theorem sum {f : σ → ℕ → K} (hk : Short n k)
    (h : ∀ {τ : Type} (e : τ → σ) j, Short (fun t => n (e t)) j → Tame (fun t => n (e t)) fun t => f (e t) (j t)) :
    Tame n fun s => ∑ j ∈ range (k s), f s j :=
  long_sum hk (fun _ => Nat.lt_two_pow_self.le) (h _ _ ((hk.comp _).mono fun x => x.2.2.le))

theorem add (hf : Tame n f) (hg : Tame n g) : Tame n fun s => f s + g s :=
  (sum (f := fun s j => if j = 0 then f s else g s) (.const 2) fun e _ _ => (hf.comp e).ite (hg.comp e)).congr (by simp [sum_range_succ])

theorem choose (h : Short n k) : Tame n fun s => ((k s).choose (l s) : K) :=
  (long_sum (f := fun _ _ => (1 : K)) h (fun s => Nat.choose_le_two_pow (k s) (l s)) (const 1)).congr (by simp)

end Tame

/-- Conditions for admissible with fields `short`, `tame`. See `Theta.Jet.TamePoly.C`. -/
structure TamePoly (n : σ → ℕ) (p : σ → K[X]) : Prop where
  short : Short n fun s => (p s).natDegree
  tame : Tame (fun x : σ × ℕ => n x.1) fun x => (p x.1).coeff x.2

/-- `∑ i ∈ t, monomial i ∘ₗ lcoeff K i`, as used in `Theta.Jet.coeff_part`, `Theta.Jet.TamePoly.part`. -/
def part (t : Finset ℕ) : K[X] →ₗ[K] K[X] := ∑ i ∈ t, monomial i ∘ₗ lcoeff K i

omit [NumberField K] in
@[simp] theorem coeff_part (t) (p : K[X]) (i) : (part t p).coeff i = if i ∈ t then p.coeff i else 0 := by simp [part, coeff_monomial]

namespace TamePoly

theorem comp (h : TamePoly n p) (e : τ → σ) : TamePoly (fun t => n (e t)) fun t => p (e t) := ⟨h.1.comp e, h.2.comp (Prod.map e id)⟩
theorem congr (h : TamePoly n p) (e : ∀ s, q s = p s) : TamePoly n q := _root_.funext e ▸ h
theorem coeff (h : TamePoly n p) : Tame n fun s => (p s).coeff (k s) := h.2.comp fun s => (s, k s)

theorem of_coeff (hk : Short n k) (hp : ∀ s, (p s).natDegree ≤ k s)
    (h : ∀ {τ : Type} (e : τ → σ) j, Short (fun t => n (e t)) j → Tame (fun t => n (e t)) fun t => (p (e t)).coeff (j t)) : TamePoly n p := by
  refine ⟨hk.mono hp, (h Prod.fst (fun x => min x.2 (k x.1 + 1)) ((hk.comp _).succ.mono fun _ => min_le_right ..)).congr fun x => ?_⟩
  obtain e | e := le_total x.2 (k x.1 + 1)
  · rw [min_eq_left e]
  · have := hp x.1
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem monomial (hk : Short n k) (h : Tame n f) : TamePoly n fun s => monomial (k s) (f s) :=
  of_coeff hk (fun _ => natDegree_monomial_le _) fun e _ _ => ((h.comp e).ite (.const 0)).congr fun _ => coeff_monomial

theorem C (h : Tame n f) : TamePoly n fun s => C (f s) := monomial (.const 0) h

theorem add (hp : TamePoly n p) (hq : TamePoly n q) : TamePoly n fun s => p s + q s :=
  ⟨(hp.1.add hq.1).mono fun _ => (natDegree_add_le ..).trans (by simp), (hp.2.add hq.2).congr (by simp)⟩

theorem mul (hp : TamePoly n p) (hq : TamePoly n q) : TamePoly n fun s => p s * q s :=
  of_coeff (hp.1.add hq.1) (fun _ => natDegree_mul_le) fun e j hj => by
    simp only [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact .sum hj.succ fun e' _ _ => ((hp.comp e).comp e').coeff.mul ((hq.comp e).comp e').coeff

theorem neg (hp : TamePoly n p) : TamePoly n fun s => -p s := ((C (.const (-1))).mul hp).congr (by simp)

theorem sum {p : σ → ℕ → K[X]} (hk : Short n k)
    (h : ∀ {τ : Type} (e : τ → σ) j, Short (fun t => n (e t)) j → TamePoly (fun t => n (e t)) fun t => p (e t) (j t)) :
    TamePoly n fun s => ∑ j ∈ range (k s), p s j := by
  obtain ⟨C, hC⟩ := (h (τ := Σ s, Fin (k s)) _ _ ((hk.comp _).mono fun x => x.2.2.le)).1
  refine of_coeff (.blocks C) (fun s => natDegree_sum_le_of_forall_le _ _ fun j hj => hC ⟨s, j, mem_range.1 hj⟩) fun e i _ => ?_
  simp only [finsetSum_coeff]
  exact .sum (hk.comp e) fun e' j hj => (h _ j hj).coeff

theorem choose (h : Short n k) : TamePoly n fun s => ((k s).choose (l s) : K[X]) := (C (.choose (l := l) h)).congr (by simp)

theorem pow (G : K[X]) (h : Short n k) : TamePoly n fun s => G ^ k s := by
  induction G using Polynomial.induction_on' generalizing σ with
  | add G H hG hH =>
    simp only [add_pow]
    exact sum h.succ fun e j hj => ((hG hj).mul (hH (h.comp e).sub)).mul (choose (h.comp e))
  | monomial i c =>
    simp only [monomial_pow]
    exact monomial (h.elim fun C h => ⟨i * C, fun s => by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (h s)⟩) (.pow c h)

theorem const (G : K[X]) : TamePoly n fun _ => G := (pow G (.const 1)).congr (by simp)

theorem subst (hp : TamePoly n p) (G : K[X]) : TamePoly n fun s => (p s).comp G := by
  simp only [Polynomial.comp, eval₂_eq_sum_range]
  exact sum hp.1.succ fun e j hj => (C (hp.comp e).coeff).mul (pow G hj)

theorem deriv (hk : Short n k) (hp : TamePoly n p) : TamePoly n fun s => hasseDeriv (k s) (p s) :=
  of_coeff hp.1.sub (fun _ => natDegree_hasseDeriv_le ..) fun e j hj => by
    simp only [hasseDeriv_coeff]; exact (Tame.choose (hj.add (hk.comp e))).mul (hp.comp e).coeff

theorem part {t : σ → Finset ℕ} (hp : TamePoly n p) : TamePoly n fun s => part (t s) (p s) :=
  ⟨hp.1.mono fun s => natDegree_le_iff_coeff_eq_zero.2 fun i h => by simp [coeff_eq_zero_of_natDegree_lt h],
    (hp.2.ite (.const 0)).congr fun _ => coeff_part ..⟩

end TamePoly

variable (K) in
/-- Construction for admissible used in `Theta.Jet.pw`, `Theta.Jet.Polys`. -/
def polys : Subring (ℕ → K[X]) where
  carrier := {p | TamePoly (fun n => n) p}
  zero_mem' := .const 0
  one_mem' := .const 1
  neg_mem' := .neg
  add_mem' := .add
  mul_mem' := .mul

variable (K) in
/-- `polys K`, as used in `Theta.Jet.times_val`, `Theta.Jet.Polys.add_val`. -/
def Polys : Type := polys K

instance : CommRing (Polys K) := inferInstanceAs (CommRing (polys K))

/-- `Subtype.val Q`, as used in `Theta.Jet.Polys.mk_val`, `Theta.Jet.Polys.add_val`. -/
def Polys.val (Q : Polys K) : ℕ → K[X] := Subtype.val Q

/-- `⟨p, h⟩`, as used in `Theta.Jet.Polys.mk_val`. -/
def Polys.mk (p : ℕ → K[X]) (h : TamePoly (fun n => n) p) : Polys K := ⟨p, h⟩

theorem Polys.ext {Q R : Polys K} (h : ∀ n, Q.val n = R.val n) : Q = R := Subtype.ext (_root_.funext h)
@[simp] theorem Polys.mk_val (p h) : (mk p h : Polys K).val = p := rfl
@[simp] theorem Polys.add_val (Q R : Polys K) (n) : (Q + R).val n = Q.val n + R.val n := rfl
@[simp] theorem Polys.mul_val (Q R : Polys K) (n) : (Q * R).val n = Q.val n * R.val n := rfl

/-- Construction for admissible used in `Theta.Jet.level_apply`. -/
def Polys.level (n : ℕ) : Polys K →+* K[X] := ⟨⟨⟨(·.val n), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

/-- Construction for admissible used in `Theta.Jet.factorialPower_val`, `Theta.Jet.isCoprime_factorialPower`. -/
def pw : K[X] →* Polys K where
  toFun G := ⟨fun n => G ^ n !, .pow G .block⟩
  map_one' := Subtype.ext (funext fun _ => one_pow _)
  map_mul' _ _ := Subtype.ext (funext fun _ => mul_pow ..)

@[simp] theorem factorialPower_val (G : K[X]) (n) : (pw G).val n = G ^ n ! := rfl

theorem isCoprime_factorialPower {G H : K[X]} (h : IsCoprime G H) : IsCoprime (pw G) (pw H) := by
  suffices ∀ x y : K[X], x + y = 1 → IsCoprime (pw x) (pw y) by
    obtain ⟨u, v, h⟩ := h
    replace := this _ _ h
    rw [map_mul, map_mul] at this; exact this.of_mul_left_right.of_mul_right_right
  intro x y h
  refine ⟨.mk (fun n => ∑ j ∈ range (n ! + 1), x ^ j * y ^ ((n)! - j) * (n ! + n !).choose (n ! + j)) ?_,
    .mk (fun n => ∑ j ∈ range n !, x ^ j * y ^ ((n)! - j) * (n ! + n !).choose j) ?_, Polys.ext fun n => ?_⟩
  · exact .sum Short.block.succ fun e j hj => ((TamePoly.pow x hj).mul (.pow y Short.block.sub)).mul (.choose (.add .block .block))
  · exact .sum .block fun e j hj => ((TamePoly.pow x hj).mul (.pow y Short.block.sub)).mul (.choose (.add .block .block))
  have e := add_pow x y (n ! + n !)
  rw [h, one_pow, add_assoc, sum_range_add, add_comm] at e
  refine Eq.trans ?_ e.symm
  simp only [Polys.add_val, Polys.mul_val, Polys.mk_val, factorialPower_val, sum_mul]
  refine congrArg₂ (fun p q : K[X] => p + q) ?_ ?_ <;> refine sum_congr rfl fun j hj => ?_
  · rw [Nat.add_sub_add_left]; ring
  · rw [Nat.add_sub_assoc (mem_range.1 hj).le]; ring

variable (K) in
/-- Construction for admissible used in `Theta.Jet.Ops`, `Theta.Jet.aff`. -/
def ops : Subring (ℕ → Module.End K K[X]) where
  carrier := {A | ∀ {σ : Type} {n : σ → ℕ} {p}, TamePoly n p → TamePoly n fun s => A (n s) (p s)}
  zero_mem' _ := .const 0
  one_mem' h := h
  neg_mem' a _ _ _ h := (a h).neg
  add_mem' a b _ _ _ h := (a h).add (b h)
  mul_mem' a b _ _ _ h := a (b h)

variable (K) in
/-- `ops K`, as used in `Theta.Jet.ops_ext`, `Theta.Jet.times_val`. -/
def Ops : Type := ops K

instance : Ring (Ops K) := inferInstanceAs (Ring (ops K))

/-- `Subtype.val A`, as used in `Theta.Jet.Ops.one_val`, `Theta.Jet.Ops.add_val`. -/
def Ops.val (A : Ops K) : ℕ → Module.End K K[X] := Subtype.val A

@[simp] theorem Ops.one_val (n p) : (1 : Ops K).val n p = p := rfl
@[simp] theorem Ops.add_val (A B : Ops K) (n p) : (A + B).val n p = A.val n p + B.val n p := rfl
@[simp] theorem Ops.mul_val (A B : Ops K) (n p) : (A * B).val n p = A.val n (B.val n p) := rfl

theorem TamePoly.op (h : TamePoly n p) (A : Ops K) : TamePoly n fun s => A.val (n s) (p s) := A.2 h

/-- Construction for admissible used in `Theta.Jet.times_val`, `Theta.Jet.times_smul`. -/
def times : Polys K →+* Ops K where
  toFun Q := ⟨fun n => .mulLeft K (Q.val n), fun {_ n _} h => (TamePoly.comp Q.2 n).mul h⟩
  map_one' := Subtype.ext (funext fun _ => LinearMap.ext one_mul)
  map_zero' := Subtype.ext (funext fun _ => LinearMap.ext zero_mul)
  map_mul' _ _ := Subtype.ext (funext fun _ => LinearMap.ext (mul_assoc _ _))
  map_add' _ _ := Subtype.ext (funext fun _ => LinearMap.ext (add_mul _ _))

/-- Construction for admissible used in `Theta.Jet.aff_val`, `Theta.Jet.aff_T`. -/
def aff (a c : K) : Ops K := ⟨fun _ => (aeval (C a + C c * X)).toLinearMap, fun h => h.subst (C a + C c * X)⟩

/-- Construction for admissible used in `Theta.Jet.proj_val`, `Theta.Jet.proj_apply`. -/
def proj (j : ℕ) : Ops K := ⟨fun n => part (Ico (j * n !) (j * n ! + n !)), fun h => h.part⟩

@[simp] theorem times_val (Q : Polys K) (n p) : (times Q).val n p = Q.val n * p := rfl
@[simp] theorem aff_val (a c : K) (n p) : (aff a c).val n p = p.comp (C a + C c * X) := rfl
theorem ops_ext {A B : Ops K} (h : ∀ n p, A.val n p = B.val n p) : A = B := Subtype.ext (funext fun n => LinearMap.ext (h n))

end GaussianFoundations.Theta.Jet
