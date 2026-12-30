-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Height.Defs

noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology Classical
open scoped ENNReal

variable {R : Type} [Ring R] {ι κ μ : Type}

theorem sh_add (a b : ℝ) : sh R (a + b) = sh R a * sh R b := by simp [sh]
@[simp] theorem sh_zero : sh R 0 = 1 := rfl
theorem sh_comm (e : ℝ) (x : RealShiftAlgebra R) : sh R e * x = x * sh R e := by
  induction x using AddMonoidAlgebra.induction_linear <;> simp_all [sh, mul_add, add_mul, add_comm]

/-- Conditions for gauge with fields `sh_mem`, `bounded`. See `Cube.le_up`. -/
class IsOrder (O : Subring (RealShiftAlgebra R)) : Prop where
  sh_mem {e : ℝ} : 0 ≤ e → sh R e ∈ O
  bounded (x : RealShiftAlgebra R) : ∃ e, sh R e * x ∈ O

/-- `κ → RealShiftAlgebra R`, as used in `Cube.map_up`, `Cube.cut_le`. -/
abbrev Row (R : Type) [Ring R] (κ : Type) := κ → RealShiftAlgebra R

/-- Construction for gauge used in `Cube.upL_apply`, `Cube.up`. -/
def upL (e : ℝ) : Row R κ →ₗ[RealShiftAlgebra R] Row R κ where
  toFun x := sh R (-e) • x
  map_add' := smul_add _
  map_smul' a x := by simp [smul_smul, sh_comm]

theorem upL_apply (e : ℝ) (x : Row R κ) : upL e x = sh R (-e) • x := rfl

/-- `{s : Set (Row R κ) // s.Finite}`, as used in `Cube.up_up`, `Cube.le_up`. -/
def Rows (R : Type) [Ring R] (κ : Type) := {s : Set (Row R κ) // s.Finite}

instance : SemilatticeSup (Rows R κ) := Subtype.semilatticeSup fun _ _ => Set.Finite.union
instance : OrderBot (Rows R κ) := Subtype.orderBot Set.finite_empty

namespace Rows
@[ext] theorem ext {m n : Rows R κ} (h : m.1 = n.1) : m = n := Subtype.ext h
@[simp] theorem sup_val (m n : Rows R κ) : (m ⊔ n).1 = m.1 ∪ n.1 := rfl
@[simp] theorem bot_val : (⊥ : Rows R κ).1 = ∅ := rfl
/-- `⟨φ '' m.1, m.2.image _⟩`, as used in `Cube.Rows.map_of`, `Cube.Rows.map_val`. -/
def map (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (m : Rows R ι) : Rows R κ := ⟨φ '' m.1, m.2.image _⟩
@[simp] theorem map_val (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (m : Rows R ι) : (m.map φ).1 = φ '' m.1 := rfl
/-- `⟨Set.range f, Set.finite_range f⟩`, as used in `Cube.Rows.of_val`, `Cube.Rows.map_of`. -/
def of [Finite ι] (f : ι → Row R κ) : Rows R κ := ⟨Set.range f, Set.finite_range f⟩
@[simp] theorem of_val [Finite ι] (f : ι → Row R κ) : (of f).1 = Set.range f := rfl
theorem map_of [Finite μ] (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (f : μ → Row R ι) :
    (of f).map φ = of fun i => φ (f i) := by ext; simp
@[simp] theorem map_sup (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (m n : Rows R ι) :
    (m ⊔ n).map φ = m.map φ ⊔ n.map φ := ext (Set.image_union ..)
theorem map_map (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (ψ : Row R κ →ₗ[RealShiftAlgebra R] Row R μ) (m : Rows R ι) :
    (m.map φ).map ψ = m.map (ψ ∘ₗ φ) := ext (Set.image_image ..)
end Rows

/-- `m.map (upL e)`, as used in `Cube.up_up`, `Cube.le_up`. -/
def up (e : ℝ) (m : Rows R κ) : Rows R κ := m.map (upL e)

@[simp] theorem up_sup (e : ℝ) (m n : Rows R κ) : up e (m ⊔ n) = up e m ⊔ up e n := m.map_sup ..
@[simp] theorem up_zero (m : Rows R κ) : up 0 m = m := by ext; simp [up, upL_apply]
@[simp] theorem up_up (a b : ℝ) (m : Rows R κ) : up a (up b m) = up (a + b) m := by
  simp only [up, Rows.map_map]; congr 1
  exact LinearMap.ext fun x => by simp [upL_apply, smul_smul, ← sh_add, add_comm]
@[simp] theorem map_up (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (e : ℝ) (m : Rows R ι) :
    (up e m).map φ = up e (m.map φ) := by
  simp only [up, Rows.map_map]; congr 1; exact LinearMap.ext fun x => by simp [upL_apply]

/-- `m.1 ⊆ Submodule.span O n.1`, as used in `Cube.le_up`, `Cube.up_le_up`. -/
def RowsInSpan (O : Subring (RealShiftAlgebra R)) (m n : Rows R κ) : Prop := m.1 ⊆ Submodule.span O n.1

/-- `m.1 ⊆ Submodule.span (RealShiftAlgebra R) n.1`, as used in `Cube.Dom.up`, `Cube.dom_up`. -/
def Dom (m n : Rows R κ) : Prop := m.1 ⊆ Submodule.span (RealShiftAlgebra R) n.1

variable {O : Subring (RealShiftAlgebra R)} {m m' n n' k : Rows R κ}

theorem RowsInSpan.of_le (h : m ≤ n) : RowsInSpan O m n := fun _ hx => Submodule.subset_span (h hx)
@[simp] theorem RowsInSpan.rfl : RowsInSpan O m m := .of_le le_rfl
theorem RowsInSpan.trans (h : RowsInSpan O m n) (h' : RowsInSpan O n k) : RowsInSpan O m k := fun _ hx => Submodule.span_le.2 h' (h hx)
@[simp] theorem RowsInSpan.sup_iff : RowsInSpan O (m ⊔ m') n ↔ RowsInSpan O m n ∧ RowsInSpan O m' n := Set.union_subset_iff
theorem RowsInSpan.sup (h : RowsInSpan O m n) (h' : RowsInSpan O m' n) : RowsInSpan O (m ⊔ m') n := RowsInSpan.sup_iff.2 ⟨h, h'⟩
theorem RowsInSpan.inl (h : RowsInSpan O m n) : RowsInSpan O m (n ⊔ n') := h.trans (.of_le le_sup_left)
theorem RowsInSpan.inr (h : RowsInSpan O m n') : RowsInSpan O m (n ⊔ n') := h.trans (.of_le le_sup_right)
theorem RowsInSpan.sup_sup (h : RowsInSpan O m n) (h' : RowsInSpan O m' n') : RowsInSpan O (m ⊔ m') (n ⊔ n') := h.inl.sup h'.inr
theorem RowsInSpan.map (h : RowsInSpan O m n) (φ : Row R κ →ₗ[RealShiftAlgebra R] Row R ι) : RowsInSpan O (m.map φ) (n.map φ) := by
  rintro _ ⟨x, hx, e⟩
  exact e ▸ Submodule.apply_mem_span_image_of_mem_span (φ.restrictScalars O) (h hx)
theorem RowsInSpan.up (h : RowsInSpan O m n) (e : ℝ) : RowsInSpan O (up e m) (up e n) := h.map _

theorem RowsInSpan.dom (h : RowsInSpan O m n) : Dom m n := fun _ hx => Submodule.span_subset_span O _ _ (h hx)
theorem Dom.of_le (h : m ≤ n) : Dom m n := fun _ hx => Submodule.subset_span (h hx)
@[simp] theorem Dom.rfl : Dom m m := .of_le le_rfl
theorem Dom.trans (h : Dom m n) (h' : Dom n k) : Dom m k := fun _ hx => Submodule.span_le.2 h' (h hx)
theorem Dom.sup (h : Dom m n) (h' : Dom m' n) : Dom (m ⊔ m') n := Set.union_subset h h'
theorem Dom.inl (h : Dom m n) : Dom m (n ⊔ n') := h.trans (.of_le le_sup_left)
theorem Dom.inr (h : Dom m n') : Dom m (n ⊔ n') := h.trans (.of_le le_sup_right)
theorem up_subset {N : Submodule (RealShiftAlgebra R) (Row R κ)} (h : m.1 ⊆ N) (e : ℝ) : (up e m).1 ⊆ N := by
  rintro _ ⟨x, hx, rfl⟩; exact N.smul_mem _ (h hx)
theorem Dom.up (h : Dom m n) (e : ℝ) : Dom (up e m) n := up_subset h e
theorem dom_up (e : ℝ) : Dom m (up e m) := by simpa using (Dom.rfl (m := up e m)).up (-e)
theorem Dom.map (h : Dom m n) (φ : Row R κ →ₗ[RealShiftAlgebra R] Row R ι) : Dom (m.map φ) (n.map φ) := by
  rintro _ ⟨x, hx, e⟩; exact e ▸ Submodule.apply_mem_span_image_of_mem_span φ (h hx)

section
variable [IsOrder O]

theorem up_le_up {a b : ℝ} (h : a ≤ b) : RowsInSpan O (up a m) (up b m) := by
  rintro _ ⟨x, hx, rfl⟩
  convert Submodule.smul_mem (Submodule.span O (up b m).1) ⟨sh R (b - a), IsOrder.sh_mem (by linarith)⟩
    (Submodule.subset_span ⟨x, hx, rfl⟩) using 1
  simp [upL_apply, Subring.smul_def, smul_smul, ← sh_add, show b - a + -b = -a by ring]

theorem le_up {e : ℝ} (h : 0 ≤ e) : RowsInSpan O m (up e m) := by simpa using up_le_up (O := O) (m := m) h

variable (O) in
theorem Dom.eventually (h : Dom m n) : ∀ᶠ e in atTop, RowsInSpan O m (Cube.up e n) := by
  refine (m.2.eventually_all (p := fun x e => x ∈ Submodule.span O (Cube.up e n).1)).2 fun x hx => ?_
  obtain ⟨r, a, y, e⟩ := Submodule.mem_span_set'.1 (h hx)
  choose b hb using fun i => IsOrder.bounded (O := O) (a i)
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop (b i)] with c hc
  refine e ▸ sum_mem fun i _ => ?_
  convert Submodule.smul_mem _ (⟨_, hb i⟩ : O) (up_le_up (O := O) (m := n) (hc i) ⟨_, (y i).2, Eq.refl _⟩) using 1
  simp [upL_apply, Subring.smul_def, smul_smul, sh_comm (b i) (a i), mul_assoc, ← sh_add]

end

/-- `Rows R κ → Rows R κ → ℝ≥0∞`, as used in `Cube.cut_le`, `Cube.le_cut`. -/
abbrev GaugeFun (R : Type) [Ring R] (κ : Type) := Rows R κ → Rows R κ → ℝ≥0∞

/-- Conditions for gauge with fields `zero`, `chain`, `anti`. See `Cube.IsGauge.map`. -/
structure IsGauge (O : Subring (RealShiftAlgebra R)) (F : GaugeFun R κ) : Prop where
  zero {m n : Rows R κ} : RowsInSpan O m n → F m n = 0
  chain (m m' n : Rows R κ) : F (m ⊔ m') n = F m n + F m' (n ⊔ m)
  anti (m n n' : Rows R κ) : F m (n ⊔ n') ≤ F m n

/-- Construction for gauge used in `Cube.cut_le`, `Cube.le_cut`. -/
def cut (F : GaugeFun R κ) (N : Submodule (RealShiftAlgebra R) (Row R κ)) : GaugeFun R κ :=
  fun m n => ⨅ k : {k : Rows R κ // k.1 ⊆ N}, F m (n ⊔ k)

theorem cut_le (F : GaugeFun R κ) {N : Submodule (RealShiftAlgebra R) (Row R κ)} (h : k.1 ⊆ N) :
    cut F N m n ≤ F m (n ⊔ k) := iInf_le_of_le ⟨k, h⟩ le_rfl

theorem le_cut {F : GaugeFun R κ} {N : Submodule (RealShiftAlgebra R) (Row R κ)} {x}
    (h : ∀ k : Rows R κ, k.1 ⊆ N → x ≤ F m (n ⊔ k)) : x ≤ cut F N m n := le_iInf fun k => h k k.2

/-- `∀ e m n, F (up e m) (up e n) = F m n`, as used in `Cube.Flat.cut`, `Cube.Flat.of_le`. -/
def Flat (F : GaugeFun R κ) : Prop := ∀ e m n, F (up e m) (up e n) = F m n

theorem Flat.of_le {F : GaugeFun R κ} (h : ∀ e m n, F (up e m) (up e n) ≤ F m n) : Flat F :=
  fun e m n => (h e m n).antisymm (by simpa using h (-e) (up e m) (up e n))

theorem Flat.cut {F : GaugeFun R κ} (h : Flat F) (N) : Flat (cut F N) :=
  .of_le fun e m n => le_cut fun k hk => (cut_le F (up_subset hk e)).trans (by rw [← up_sup, h])

namespace IsGauge
variable {F G : GaugeFun R κ} (h : IsGauge O F)
include h

theorem split (l : RowsInSpan O m k) (n) : F k n = F m n + F k (n ⊔ m) := by
  rw [← h.chain, sup_comm, h.chain, h.zero l.inr, add_zero]

theorem mono (l : RowsInSpan O m m') (l' : RowsInSpan O n' n) : F m n ≤ F m' n' :=
  calc F m n ≤ F (n' ⊔ m') n := by rw [h.split l.inr]; exact le_self_add
    _ ≤ F m' n' := by rw [h.chain, h.zero l', zero_add, sup_comm]; exact h.anti ..

theorem congr (l : RowsInSpan O m m') (l₁ : RowsInSpan O m' m) (l' : RowsInSpan O n n') (l₂ : RowsInSpan O n' n) : F m n = F m' n' :=
  (h.mono l l₂).antisymm (h.mono l₁ l')

theorem tower (l : RowsInSpan O n m) (l' : RowsInSpan O m k) : F k n = F m n + F k m := by
  rw [h.split l', h.congr (m := k) .rfl .rfl (l.sup .rfl) RowsInSpan.rfl.inr]

theorem count (h' : IsGauge O G) (le : G ≤ F) (l : RowsInSpan O m k) (e : F k n ≤ G k n) (f : G k n ≠ ⊤) :
    F m n = G m n ∧ F k (n ⊔ m) = G k (n ⊔ m) := by
  rw [h.split l] at e; rw [h'.split l] at e f
  rw [ENNReal.add_ne_top] at f
  exact ⟨le_antisymm (ENNReal.le_of_add_le_add_right f.2 ((add_le_add le_rfl (le _ _)).trans e)) (le _ _),
    le_antisymm (ENNReal.le_of_add_le_add_left f.1 ((add_le_add (le _ _) le_rfl).trans e)) (le _ _)⟩

theorem map (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) : IsGauge O fun m n => F (m.map φ) (n.map φ) :=
  ⟨fun l => h.zero (l.map φ), by simp [h.chain], by simp [h.anti]⟩

theorem cut (N : Submodule (RealShiftAlgebra R) (Row R κ)) : IsGauge O (cut F N) where
  zero l := le_zero_iff.1 ((cut_le F (k := ⊥) (by simp)).trans (h.zero l.inl).le)
  anti m n n' := iInf_mono fun k => h.mono .rfl (.of_le (by order))
  chain m m' n := by
    unfold Cube.cut
    rw [ENNReal.iInf_add_iInf]
    · simp only [h.chain, sup_right_comm n m]
    exact fun i j => ⟨⟨i.1 ⊔ j.1, Set.union_subset i.2 j.2⟩,
      add_le_add (h.mono .rfl (.of_le (by dsimp; order))) (h.mono .rfl (.of_le (by dsimp; order)))⟩

theorem cut_congr {N : Submodule (RealShiftAlgebra R) (Row R κ)} {φ ψ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ}
    (e : ∀ x, φ x - ψ x ∈ N) (m n : Rows R ι) :
    Cube.cut F N (m.map φ) (n.map φ) ≤ Cube.cut F N (m.map ψ) (n.map ψ) := by
  refine le_cut fun k hk => ?_
  have key (φ ψ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (m : Rows R ι) : RowsInSpan O (m.map φ) (m.map (φ - ψ) ⊔ m.map ψ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← sub_add_cancel (φ x) (ψ x)]
    exact add_mem (Submodule.subset_span (.inl ⟨x, hx, rfl⟩)) (Submodule.subset_span (.inr ⟨x, hx, rfl⟩))
  refine (cut_le F (k := k ⊔ m.map (φ - ψ) ⊔ n.map (ψ - φ)) ?_).trans ((h.mono (key φ ψ m) .rfl).trans ?_)
  · rintro _ ((hx | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩)
    exacts [hk hx, e x, by simpa using neg_mem (e x)]
  rw [h.chain, h.zero (.of_le (by order)), zero_add]
  exact h.mono .rfl (((key ψ φ n).trans (.of_le (by order))).sup (.of_le (by order)))

variable [IsOrder O]

theorem antitone_up (m n g : Rows R κ) : Antitone fun b => F m (n ⊔ up b g) :=
  fun _ _ l => h.mono .rfl (RowsInSpan.rfl.sup_sup (up_le_up l))

theorem tendsto_cut (m n g : Rows R κ) :
    Tendsto (fun b => F m (n ⊔ up b g)) atTop (𝓝 (Cube.cut F (.span _ g.1) m n)) := by
  convert tendsto_atTop_iInf (h.antitone_up m n g)
  refine le_antisymm (le_iInf fun b => cut_le F (Dom.rfl.up b)) (le_cut fun k (hk : Dom k g) => ?_)
  obtain ⟨b, hb⟩ := (hk.eventually O).exists
  exact iInf_le_of_le b (h.mono .rfl (RowsInSpan.rfl.sup_sup hb))

theorem rank_eq (fl : Flat F) {r : ℝ} (hr : ∀ e, 0 ≤ e → F (up e n) n = .ofReal (e * r))
    (d : Dom k n) (d' : Dom n k) {e : ℝ} (he : 0 ≤ e) : F (up e k) k = .ofReal (e * r) := by
  obtain ⟨a, ha⟩ := (d'.eventually O).exists
  obtain ⟨b, hb, b0⟩ := (((d.up a).eventually O).and (eventually_ge_atTop 0)).exists
  have fin : F (up a k) n ≠ ⊤ := ne_top_of_le_ne_top (by simp [hr b b0]) (h.mono hb .rfl)
  have t := (h.tower ha (le_up he)).symm.trans (h.tower (le_up he) (ha.up e))
  rw [fl, hr e he, add_comm (ENNReal.ofReal _), ENNReal.add_right_inj fin] at t
  rw [← t, ← fl a, up_up, up_up, add_comm]

end IsGauge
end GaussianFoundations.Cube
