-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.MarkedLine.Admissible
import GaussianModel.Foundations.Theta.Defs

noncomputable section
namespace GaussianFoundations.Theta.Jet
open Polynomial Finset Filter
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L) {ι κ : Type} {A B : Ops K} {k l m D E : ℕ}

/-- Construction for polynomial module used in `Theta.Jet.blk_val`, `Theta.Jet.blk_mul`. -/
def blk (A : Ops K) (k l : ℕ) : Large K := ⟨fun n => .of fun p q => (A.val n (X ^ (l * n ! + q))).coeff (k * n ! + p), by
  have : Short (fun x : Σ n, Fin n ! × Fin n ! => x.1) fun x => l * x.1 ! + x.2.2 := (Short.blocks l).add (Short.block.mono fun x => x.2.2.2.le)
  exact (((TamePoly.pow X this).op A).coeff (k := fun x => k * x.1 ! + x.2.1)).imp fun _ h v n p q => h v ⟨n, p, q⟩⟩

@[simp] theorem blk_val (n p q) : (blk A k l).val n p q = (A.val n (X ^ (l * n ! + q))).coeff (k * n ! + p) := rfl

theorem block_eq {a : Big K κ ι} {r c} (h : ∀ n p q, a n (r, p) (c, q) = (blk A k l).val n p q) : block a r c = blk A k l := by
  have e : (fun n => (a n).submatrix (r, ·) (c, ·)) = (blk A k l).1 := by ext; apply h
  simp [block, e]

theorem index_lt {N : ℕ} (h : l < D) (q : Fin N) : l * N + q < D * N := by nlinarith [q.2]

theorem eventually_lt (A : Ops K) (l : ℕ) : ∀ᶠ k in atTop, ∀ n (q : Fin n !), (A.val n (X ^ (l * n ! + q))).natDegree < k * n ! := by
  have : Short (fun x : Σ n, Fin n ! => x.1) fun x => l * x.1 ! + x.2 := (Short.blocks l).add (Short.block.mono fun x => x.2.2.le)
  obtain ⟨C, h⟩ := ((TamePoly.pow X this).op A).1
  filter_upwards [eventually_gt_atTop C] with k hk n q using (h ⟨n, q⟩).trans_lt (Nat.mul_lt_mul_of_pos_right hk n.factorial_pos)

theorem sum_blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (D N : ℕ) : ∑ i ∈ range (D * N), f i = ∑ j ∈ range D, ∑ q : Fin N, f (j * N + q) := by
  induction D with
  | zero => simp
  | succ D h => rw [Nat.succ_mul, sum_range_add, h, sum_range_succ, sum_range (n := N)]

theorem blk_mul (A B : Ops K) (k l : ℕ) : ∀ᶠ D in atTop, blk (A * B) k l = ∑ j ∈ range D, blk A k j * blk B j l := by
  filter_upwards [eventually_lt B l] with D h
  ext n p q
  change (A.val n (B.val n _)).coeff _ = _
  rw [as_sum_range' _ _ (h n q), sum_blocks]
  simp [← smul_X_eq_monomial, Matrix.sum_apply, Matrix.mul_apply, mul_comm]

/-- Construction for polynomial module used in `Theta.Jet.Pol`, `Theta.Jet.Pol.val`. -/
def eventuallyZeroSequences (_ : LargeMatrices K L) : AddSubgroup (ℕ → L.M) where
  carrier := {f | ∀ᶠ k in atTop, f k = 0}
  zero_mem' := .of_forall fun _ => rfl
  neg_mem' h := Eventually.mono h fun _ => neg_eq_zero.2
  add_mem' h h' := (Eventually.and h h').mono fun _ h => by simp [h]

/-- `eventuallyZeroSequences 𝓜`, as used in `Theta.Jet.op_mat`, `Theta.Jet.smul_val`. -/
def Pol : Type := eventuallyZeroSequences 𝓜

instance : AddCommGroup (Pol 𝓜) := inferInstanceAs (AddCommGroup (eventuallyZeroSequences 𝓜))

variable {𝓜} {f g : Pol 𝓜}

namespace Pol

/-- `Subtype.val f`, as used in `Theta.Jet.Pol.mk_val`, `Theta.Jet.Pol.add_val`. -/
def val (f : Pol 𝓜) : ℕ → L.M := Subtype.val f
/-- `⟨f, h⟩`, as used in `Theta.Jet.Pol.mk_val`, `Theta.Jet.poly`. -/
def mk (f : ℕ → L.M) (h : ∀ᶠ k in atTop, f k = 0) : Pol 𝓜 := ⟨f, h⟩

@[ext] theorem ext (h : ∀ k, f.val k = g.val k) : f = g := Subtype.ext (funext h)
@[simp] theorem mk_val (f h) : (mk f h : Pol 𝓜).val = f := rfl
@[simp] theorem zero_val : (0 : Pol 𝓜).val k = 0 := rfl
@[simp] theorem add_val : (f + g).val k = f.val k + g.val k := rfl
@[simp] theorem sub_val : (f - g).val k = f.val k - g.val k := rfl
@[simp] theorem sum_val (s : Finset ι) (f : ι → Pol 𝓜) : (∑ i ∈ s, f i).val k = ∑ i ∈ s, (f i).val k :=
  map_sum (AddMonoidHom.mk' (val · k) fun _ _ => rfl) ..

end Pol

/-- Construction for polynomial module used in `Theta.Jet.smul_below`, `Theta.Jet.poly_below`. -/
def below (D : ℕ) : AddSubgroup (Pol 𝓜) where
  carrier := {f | ∀ k, D ≤ k → f.val k = 0}
  zero_mem' _ _ := rfl
  neg_mem' h k e := neg_eq_zero.2 (h k e)
  add_mem' h h' k e := by simp [h k e, h' k e]

theorem below_mono (h : f ∈ below D) (e : D ≤ E) : f ∈ below E := fun k l => h k (e.trans l)
@[simp] theorem below_zero : f ∈ below 0 ↔ f = 0 := ⟨fun h => Subtype.ext (funext fun k => h k k.zero_le), fun h => h ▸ zero_mem _⟩
theorem eventually_below (f : Pol 𝓜) : ∀ᶠ D in atTop, f ∈ below D := eventually_forall_ge_atTop.2 f.2

theorem finsum_act (h : f ∈ below D) (a : ℕ → Large K) : ∑ᶠ l, 𝓜.act (a l) (f.val l) = ∑ l ∈ range D, 𝓜.act (a l) (f.val l) :=
  finsum_eq_sum_of_support_subset _ fun l e => by by_contra z; simp [h l (by simpa using z)] at e

instance : SMul (Ops K) (Pol 𝓜) where
  smul A f := .mk (fun k => ∑ᶠ l, 𝓜.act (blk A k l) (f.val l)) <| by
    obtain ⟨D, h⟩ := (eventually_below f).exists
    refine ((range D).eventually_all.2 fun l _ => eventually_lt A l).mono fun k e => (finsum_act h _).trans (sum_eq_zero fun l hl => ?_)
    rw [show blk A k l = 0 by ext n p q; exact coeff_eq_zero_of_natDegree_lt (Nat.lt_add_right _ (e l hl n q)), map_zero]; rfl

theorem smul_val (h : f ∈ below D) (A : Ops K) (k) : (A • f).val k = ∑ l ∈ range D, 𝓜.act (blk A k l) (f.val l) := finsum_act h _

theorem index_inj {N : ℕ} {p q : Fin N} : k * N + p = l * N + q ↔ k = l ∧ p = q := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain e | rfl | e := lt_trichotomy k l
  exacts [absurd (index_lt e p) (by omega), by omega, absurd (index_lt e q) (by omega)]

instance : Module (Ops K) (Pol 𝓜) := .ofMinimalAxioms
  (fun A f g => by
    obtain ⟨D, h, h'⟩ := ((eventually_below f).and (eventually_below g)).exists
    ext; simp [smul_val h, smul_val h', smul_val (add_mem h h'), sum_add_distrib])
  (fun A B f => by
    obtain ⟨D, h⟩ := (eventually_below f).exists
    have e k l : blk (A + B) k l = blk A k l + blk B k l := by ext; simp
    ext; simp only [Pol.add_val, smul_val h, e, map_add, ← sum_add_distrib]; rfl)
  (fun A B f => by
    obtain ⟨D, h⟩ := (eventually_below f).exists
    ext k
    obtain ⟨E, h', e⟩ := ((eventually_below (B • f)).and ((range D).eventually_all.2 fun l _ => blk_mul A B k l)).exists
    simp only [smul_val h', smul_val h, map_sum]
    rw [sum_comm]; refine sum_congr rfl fun l hl => ?_
    simp only [e l hl, map_sum, map_mul]; exact AddMonoidHom.finsetSum_apply ..)
  fun f => by
    ext k
    obtain ⟨D, h, hk⟩ := ((eventually_below f).and (eventually_gt_atTop k)).exists
    rw [smul_val h, sum_eq_single_of_mem k (mem_range.2 hk) fun l _ e => ?_, show blk 1 k k = 1 from ?_, map_one]; rfl
    · ext; simp [Matrix.one_apply, Fin.ext_iff]
    · rw [show blk 1 k l = 0 by ext; simp [index_inj, e.symm], map_zero]; rfl

instance : Module (Polys K) (Pol 𝓜) := .compHom _ times

theorem times_smul (Q : Polys K) (f : Pol 𝓜) : times Q • f = Q • f := rfl

theorem smul_val_congr (h : ∀ n p (q : Fin n !), (A.val n p).coeff (k * n ! + q) = (B.val n p).coeff (l * n ! + q)) (f : Pol 𝓜) :
    (A • f).val k = (B • f).val l := finsum_congr fun j => by rw [show blk A k j = blk B l j by ext; apply h]

theorem smul_val_eq (h : ∀ n p (q : Fin n !), (A.val n p).coeff (k * n ! + q) = p.coeff (l * n ! + q)) (f : Pol 𝓜) : (A • f).val k = f.val l := by
  rw [smul_val_congr (B := 1) h, one_smul]

theorem smul_val_zero (h : ∀ n p (q : Fin n !), (A.val n p).coeff (k * n ! + q) = 0) (f : Pol 𝓜) : (A • f).val k = 0 := by
  rw [smul_val_congr (B := 0) (l := 0) h, zero_smul]; rfl

theorem smul_below (h : ∀ n, ∀ i < D * n !, (A.val n (X ^ i)).natDegree < E * n !) (hf : f ∈ below D) : A • f ∈ below E := fun k hk =>
  (smul_val hf ..).trans <| sum_eq_zero fun l hl => by
    rw [show blk A k l = 0 from ?_, map_zero]; rfl
    ext n p q
    exact coeff_eq_zero_of_natDegree_lt ((h _ _ (index_lt (mem_range.1 hl) q)).trans_le (le_add_right (Nat.mul_le_mul_right _ hk)))

theorem smul_val_mem {Y : L.Sub Unit} (hY : On {𝓜.site}ᶜ Y) (h : ∀ k, (fun _ => f.val k) ∈ Y) (A : Ops K) (k) : (fun _ => (A • f).val k) ∈ Y := by
  obtain ⟨D, e⟩ := (eventually_below f).exists
  convert sum_mem (t := range D) fun l _ => act_mem hY (blk A k l) (h l); simp [smul_val e]

theorem proj_apply (j n) : (proj j : Ops K).val n = part (Ico (j * n !) (j * n ! + n !)) := rfl

@[simp] theorem proj_val (j k) (f : Pol 𝓜) : ((proj j : Ops K) • f).val k = if k = j then f.val k else 0 := by
  split_ifs with h
  · exact smul_val_eq (by simp [proj_apply, h]) f
  · refine smul_val_zero (fun n p q => (coeff_part ..).trans (ite_eq_right ?_)) f
    obtain e | e := lt_or_gt_of_ne h
    · simp [index_lt e q]
    · simp; intro; nlinarith

variable (𝓜)

/-- Construction for polynomial module used in `Theta.Jet.poly_val`, `Theta.Jet.smul_poly`. -/
def poly : (Fin D → L.M) →+ Pol 𝓜 :=
  .mk' (fun x => .mk (fun k => if h : k < D then x ⟨k, h⟩ else 0) ((eventually_ge_atTop D).mono fun _ h => by simp [h.not_gt]))
    fun x y => by ext k; by_cases h : k < D <;> simp [h]

variable {𝓜}

@[simp] theorem poly_val (x) (k : Fin D) : (poly 𝓜 x).val k = x k := by simp [poly]
theorem poly_below (x : Fin D → L.M) : poly 𝓜 x ∈ below D := fun k h => by simp [poly, h.not_gt]

theorem exists_poly (h : f ∈ below D) : ∃ x : Fin D → L.M, poly 𝓜 x = f :=
  ⟨fun k => f.val k, by ext k; simpa [poly] using fun e => (h k e).symm⟩

/-- Construction for polynomial module used in `Theta.Jet.op_mat`. -/
def mat (A : κ → Ops K) (k : κ → ℕ) (D : ℕ) : Big K κ (Fin D) := fun n => .of fun r c => (blk (A r.1) (k r.1) c.1).val n r.2 c.2

theorem smul_poly (A : Ops K) (x : Fin D → L.M) (k) : (A • poly 𝓜 x).val k = ∑ l : Fin D, 𝓜.act (blk A k l) (x l) := by
  simp [smul_val (poly_below x), sum_range]

@[simp] theorem op_mat (A : κ → Ops K) (k x r) : op 𝓜 (mat A k D) x r = (A r • poly 𝓜 x).val (k r) := by
  rw [smul_poly, op_apply]; congr! 3; exact block_eq fun _ _ _ => rfl

@[simp] theorem op_taylor (b : K) (x k) : op 𝓜 (Theta.taylor b m D) x k = (aff b 1 • poly 𝓜 x).val k := by
  rw [smul_poly, op_apply]; congr! 3
  exact block_eq fun _ _ _ => by simp [Theta.taylor, index, add_comm (C b), coeff_X_add_C_pow, mul_comm]

end GaussianFoundations.Theta.Jet
