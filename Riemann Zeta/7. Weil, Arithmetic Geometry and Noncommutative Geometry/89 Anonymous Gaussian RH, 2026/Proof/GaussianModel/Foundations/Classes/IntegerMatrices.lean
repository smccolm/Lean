-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.LinearAlgebra.Basic

noncomputable section
namespace GaussianFoundations.Mat
variable {ι ι' κ κ' μ α : Type} {M : Type} [AddCommGroup M]

theorem row_injective : Function.Injective (row : Mat ι κ → _) := by rintro ⟨_⟩ ⟨_⟩ rfl; rfl

theorem app_single [DecidableEq ι] (f : Mat ι κ) (i : ι) (m : M) (k : κ) : f.app (Pi.single i m) k = f.row k i • m := by
  simp +contextual [app, Finsupp.linearCombination_apply, Pi.single_apply]

theorem app_eq_sum [Fintype ι] (f : Mat ι κ) (x : ι → M) (k : κ) : f.app x k = ∑ i, f.row k i • x i := by
  simp [app, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

@[ext] theorem ext {f g : Mat ι κ} (h : ∀ (x : ι → ℤ) k, f.app x k = g.app x k) : f = g := by
  classical
  apply row_injective; ext k i; simpa [app_single] using h (Pi.single i 1) k

instance [Finite ι] [Finite κ] : Countable (Mat ι κ) := row_injective.countable
instance instSMulNat : SMul ℕ (Mat ι κ) := ⟨fun n f => ⟨n • f.row⟩⟩
instance instSMulInt : SMul ℤ (Mat ι κ) := ⟨fun n f => ⟨n • f.row⟩⟩
instance instAddCommGroup : AddCommGroup (Mat ι κ) :=
  row_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- In the treatment of integer matrices, `appHom` denotes `.mk' (·.app x) (add_app · · x)`. -/
def appHom (x : ι → M) : Mat ι κ →+ (κ → M) := .mk' (·.app x) (add_app · · x)

@[simp] theorem nsmul_app (n : ℕ) (f : Mat ι κ) (x : ι → M) : (n • f).app x = n • f.app x := map_nsmul (appHom x) n f
@[simp] theorem zsmul_app (n : ℤ) (f : Mat ι κ) (x : ι → M) : (n • f).app x = n • f.app x := map_zsmul (appHom x) n f
@[simp] theorem finsetSum_app {β : Type*} (s : Finset β) (f : β → Mat ι κ) (x : ι → M) :
    (∑ a ∈ s, f a).app x = ∑ a ∈ s, (f a).app x := map_sum (appHom x) f s

@[simp] theorem app_fun_zero (f : Mat ι κ) : f.app (fun _ => (0 : M)) = 0 := map_zero f.app
theorem app_fun_add (f : Mat ι κ) (x y : ι → M) : f.app (fun i => x i + y i) = f.app x + f.app y := map_add f.app x y
theorem app_fun_sub (f : Mat ι κ) (x y : ι → M) : f.app (fun i => x i - y i) = f.app x - f.app y := map_sub f.app x y
theorem app_fun_neg (f : Mat ι κ) (x : ι → M) : f.app (fun i => -x i) = -f.app x := map_neg f.app x

theorem app_pi (f : Mat ι κ) (x : ι → μ → M) (k : κ) : f.app x k = fun m => f.app (fun i => x i m) k :=
  funext fun m => (f.app_natural (Pi.evalAddMonoidHom (fun _ => M) m) x k).symm

theorem app_comm (f : Mat ι ι') (g : Mat κ κ') (x : ι → κ → M) (i' : ι') (k' : κ') :
    f.app (fun i => g.app (x i) k') i' = g.app (fun k => f.app (fun i => x i k) i') k' := by
  rw [← app_pi f x]; exact f.app_natural ((Pi.evalAddMonoidHom (fun _ => M) k').comp g.app) x i'

theorem app_mem {S : Type*} [SetLike S M] [AddSubgroupClass S M] {X : S} (f : Mat ι κ) {x : ι → M} (h : ∀ i, x i ∈ X) (k : κ) :
    f.app x k ∈ X := sum_mem (S := X) (f := fun i => f.row k i • x i) fun i _ => zsmul_mem (h i) _

/-- Construction for integer matrices used in `Mat.ofEntries_app`, `Mat.push`. -/
def ofEntries [Finite ι] (c : κ → ι → ℤ) : Mat ι κ := ⟨fun k => Finsupp.equivFunOnFinite.symm (c k)⟩

@[simp] theorem ofEntries_app [Fintype ι] (c : κ → ι → ℤ) (x : ι → M) : (ofEntries c).app x = fun k => ∑ i, c k i • x i := by
  ext; simp [app_eq_sum, ofEntries]

/-- In the treatment of integer matrices, `swap` denotes `pull .swap`. -/
abbrev swap : Mat (ι ⊕ κ) (κ ⊕ ι) := pull .swap

/-- `f.comp fst + g.comp snd`, as used in `Lin.Sub.map_copair_prod`, `Heights.h1_relations`. -/
abbrev copair (f : Mat ι μ) (g : Mat κ μ) : Mat (ι ⊕ κ) μ := f.comp fst + g.comp snd

/-- `pair (f.comp fst) (g.comp snd)`, as used in `Mat.prod_app`, `Lin.Sub.prod_map`. -/
def prod (f : Mat ι ι') (g : Mat κ κ') : Mat (ι ⊕ κ) (ι' ⊕ κ') := pair (f.comp fst) (g.comp snd)

/-- Construction for integer matrices used in `Mat.tuple_app`, `Lin.Sub.comap_tuple_pi`. -/
def tuple (f : α → Mat ι κ) : Mat ι (α × κ) := ⟨fun p => (f p.1).row p.2⟩

/-- Construction for integer matrices used in `Mat.sigmaTuple_app`, `Mat.sigma`. -/
def sigmaTuple {κ : α → Type} (f : ∀ a, Mat ι (κ a)) : Mat ι (Σ a, κ a) := ⟨fun p => (f p.1).row p.2⟩

/-- Construction for integer matrices used in `Mat.pi_app`, `Lin.Sub.pi_map`. -/
def pi (f : α → Mat ι κ) : Mat (α × ι) (α × κ) := tuple fun a => (f a).comp (pull (a, ·))

/-- Construction for integer matrices used in `Mat.sigma_app`, `Lin.Sub.sigma_map`. -/
def sigma {ι κ : α → Type} (f : ∀ a, Mat (ι a) (κ a)) : Mat (Σ a, ι a) (Σ a, κ a) := sigmaTuple fun a => (f a).comp (pull (⟨a, ·⟩))

/-- Construction for integer matrices used in `Mat.left_app`, `Mat.tens_eq`. -/
def left (κ : Type) (f : Mat ι ι') : Mat (ι × κ) (ι' × κ) := ⟨fun p => (f.comp (pull (·, p.2))).row p.1⟩

/-- Construction for integer matrices used in `Mat.right_app`, `Mat.tens_eq`. -/
def right (ι : Type) (g : Mat κ κ') : Mat (ι × κ) (ι × κ') := pi fun _ => g

/-- `(f.left κ').comp (g.right ι)`, as used in `Mat.tens_eq`, `Mat.tens_app`. -/
def tens (f : Mat ι ι') (g : Mat κ κ') : Mat (ι × κ) (ι' × κ') := (f.left κ').comp (g.right ι)

@[simp] theorem prod_app (f : Mat ι ι') (g : Mat κ κ') (x : ι ⊕ κ → M) :
    (prod f g).app x = Sum.elim (f.app fun i => x (.inl i)) (g.app fun k => x (.inr k)) := by simp [prod]
@[simp] theorem tuple_app (f : α → Mat ι κ) (x : ι → M) : (tuple f).app x = fun p => (f p.1).app x p.2 := rfl
@[simp] theorem sigmaTuple_app {κ : α → Type} (f : ∀ a, Mat ι (κ a)) (x : ι → M) : (sigmaTuple f).app x = fun p => (f p.1).app x p.2 := rfl
@[simp] theorem pi_app (f : α → Mat ι κ) (x : α × ι → M) : (pi f).app x = fun p => (f p.1).app (fun i => x (p.1, i)) p.2 := by simp [pi]
@[simp] theorem sigma_app {ι κ : α → Type} (f : ∀ a, Mat (ι a) (κ a)) (x : (Σ a, ι a) → M) :
    (sigma f).app x = fun p => (f p.1).app (fun i => x ⟨p.1, i⟩) p.2 := by simp [sigma]
@[simp] theorem left_app (f : Mat ι ι') (x : ι × κ → M) : (f.left κ).app x = fun p => f.app (fun i => x (i, p.2)) p.1 := by
  ext p; change (f.comp (pull (·, p.2))).app x p.1 = _; simp
@[simp] theorem right_app (g : Mat κ κ') (x : ι × κ → M) : (g.right ι).app x = fun p => g.app (fun k => x (p.1, k)) p.2 := pi_app ..
@[simp] theorem tens_app (f : Mat ι ι') (g : Mat κ κ') (x : ι × κ → M) :
    (f.tens g).app x = fun p => f.app (fun i => g.app (fun k => x (i, k)) p.2) p.1 := by simp [tens]

theorem tens_eq (f : Mat ι ι') (g : Mat κ κ') : f.tens g = (g.right ι').comp (f.left κ) := by
  ext x p; simpa using app_comm f g (fun i k => x (i, k)) p.1 p.2

/-- Construction for integer matrices used in `Mat.push_app`. -/
def push [Finite ι] (e : ι → κ) : Mat ι κ := open Classical in ofEntries fun k i => if e i = k then 1 else 0

/-- Construction for integer matrices used in `Mat.total_app`, `Mat.sumFst`. -/
def total (ι : Type) [Finite ι] : Mat ι Unit := ofEntries fun _ _ => 1

/-- `(pull ((), ·)).comp ((total α).left ι)`, as used in `Mat.sumFst_app`, `Lin.Sub.map_sumFst_pi`. -/
def sumFst (α : Type) [Finite α] : Mat (α × ι) ι := (pull ((), ·)).comp ((total α).left ι)

/-- `(pull (·, ())).comp ((total α).right ι)`, as used in `Mat.sumSnd_app`. -/
def sumSnd (α : Type) [Finite α] : Mat (ι × α) ι := (pull (·, ())).comp ((total α).right ι)

@[simp] theorem push_app [Fintype ι] [DecidableEq κ] (e : ι → κ) (x : ι → M) : (push e).app x = fun k => ∑ i with e i = k, x i := by
  simp [push, Finset.sum_filter]
@[simp] theorem total_app [Fintype ι] (x : ι → M) : (total ι).app x = fun _ => ∑ i, x i := by simp [total]
@[simp] theorem sumFst_app [Fintype α] (x : α × ι → M) : (sumFst α).app x = fun i => ∑ a, x (a, i) := by simp [sumFst]
@[simp] theorem sumSnd_app [Fintype α] (x : ι × α → M) : (sumSnd α).app x = fun i => ∑ a, x (i, a) := by simp [sumSnd]

end GaussianFoundations.Mat
