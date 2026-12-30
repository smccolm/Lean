-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.Integrals

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable (y z : Flag α) (f : Map α β)

namespace Map

@[simp] theorem coe_mk (f : α → β) (a b c d) : ⇑(Map.mk f a b c d) = f := rfl
@[gcongr] theorem mono {a b : α} (h : a ≤ b) : f a ≤ f b := f.mono' h
@[simp] theorem bot : f ⊥ = ⊥ := f.bot'
@[simp] theorem top : f ⊤ = ⊤ := f.top'
theorem inf_le (a b : α) : f (a ⊓ b) ≤ f a ⊓ f b := f.mono'.map_inf_le a b
theorem le_sup (a b : α) : f a ⊔ f b ≤ f (a ⊔ b) := f.mono'.le_map_sup a b

theorem bound : ∃ C : NNReal, ∀ a b, a ≤ b → rk (f b) - rk (f a) ≤ C * (rk b - rk a) :=
  let ⟨C, h⟩ := f.bound'
  ⟨C.toNNReal, fun a b l => (h a b l).trans (mul_le_mul_of_nonneg_right C.le_coe_toNNReal (sub_nonneg.2 (rk_mono l)))⟩

@[fun_prop] theorem continuous : Continuous f :=
  let ⟨C, h⟩ := f.bound
  LipschitzWith.continuous <| .of_dist_le_mul (K := C) fun a b => by
    simp only [dist_eq_rk]; linarith [h _ _ (inf_le_sup : a ⊓ b ≤ a ⊔ b), rk_mono (f.inf_le a b), rk_mono (f.le_sup a b)]

/-- Construction for map used in `Flag.Map.coe_ofScale`, `Flag.Map.ofRk`. -/
def ofScale (f : α → β) (mono : Monotone f) (top : f ⊤ = ⊤) (c : ℝ) (h : ∀ a, rk (f a) = c * rk a) : Map α β :=
  ⟨f, mono, by simpa using h ⊥, top, c, fun a b _ => by simp [h, mul_sub]⟩

/-- Construction for map used in `Flag.Map.coe_ofRk`, `Flag.Map.id`. -/
def ofRk (f : α → β) (mono : Monotone f) (top : f ⊤ = ⊤) (h : ∀ a, rk (f a) = rk a) : Map α β := ofScale f mono top 1 (by simp [h])

/-- Construction for map used in `Flag.Map.id_apply`, `Flag.map_id`. -/
protected def id : Map α α := ofRk id monotone_id rfl fun _ => rfl

/-- Construction for map used in `Flag.Map.comp_apply`, `Flag.map_map`. -/
def comp {γ : Type*} [Lattice γ] [BoundedOrder γ] [RankLattice γ] (g : Map β γ) (f : Map α β) : Map α γ :=
  ⟨fun a => g (f a), g.mono'.comp f.mono', by simp, by simp, let ⟨C, h⟩ := g.bound; let ⟨D, h'⟩ := f.bound
    ⟨C * D, fun a b l => (h _ _ (f.mono l)).trans (by rw [mul_assoc]; gcongr; exact h' a b l)⟩⟩

@[simp] theorem coe_ofScale (f : α → β) (a b c d) : ⇑(ofScale f a b c d) = f := rfl
@[simp] theorem coe_ofRk (f : α → β) (a b c) : ⇑(ofRk f a b c) = f := rfl
@[simp] theorem id_apply (a : α) : Map.id a = a := rfl
@[simp] theorem comp_apply {γ : Type*} [Lattice γ] [BoundedOrder γ] [RankLattice γ] (g : Map β γ) (a : α) : g.comp f a = g (f a) := rfl

end Map

theorem exists_law_map : ∃ (C : NNReal) (ν : Measure ℝ), ν ≤ C • y.law ∧ IsLaw (fun t => f (y t)) ν := by
  obtain ⟨C, h⟩ := f.bound
  obtain ⟨ν, l, e⟩ := exists_tail_le (C • y.law) (F := fun t => rk (f (y t))) (fun s t l => by dsimp only; gcongr)
    (fun s t l => by simpa [mul_sub] using h _ _ (y.antitone l)) (by simp) (fun t => by simpa using h ⊥ (y t) bot_le)
  have := isFiniteMeasure_of_le _ l
  refine ⟨C, ν, l, this, tendsto_nhds_unique (tail_atBot ν) ?_, e, (y.memLp.smul_measure (c := C) (by simp)).mono_measure l⟩
  simpa [e] using tendsto_rk ((f.continuous.tendsto _).comp y.tendsto_atBot)

/-- Construction for map used in `Flag.map_id`, `Flag.map_map`. -/
def map : Flag β :=
  ⟨fun t => f (y t), f.mono'.comp_antitone y.antitone, let ⟨_, ν, _, h⟩ := exists_law_map y f; ⟨ν, h⟩⟩

@[simp] theorem map_apply (t : ℝ) : y.map f t = f (y t) := rfl
@[simp] theorem map_id : y.map .id = y := rfl
theorem map_map {γ : Type*} [Lattice γ] [BoundedOrder γ] [RankLattice γ] (g : Map β γ) : (y.map f).map g = y.map (g.comp f) := rfl
@[gcongr] theorem map_mono {y z : Flag α} (h : y ≤ z) : y.map f ≤ z.map f := fun t => f.mono (h t)

theorem law_map_le : ∃ C : NNReal, (y.map f).law ≤ C • y.law :=
  let ⟨C, _, l, h⟩ := exists_law_map y f
  have := h.finite
  ⟨C, (y.map f).law_eq h.tail ▸ l⟩

variable {y} in
theorem integrable_map {g : ℝ → ℝ} (h : Integrable g y.law) : Integrable g (y.map f).law :=
  let ⟨_, l⟩ := y.law_map_le f
  h.smul_measure_nnreal.mono_measure l

variable {y} in
theorem LawSupportedIn.map {S : Set ℝ} (h : y.LawSupportedIn S) : (y.map f).LawSupportedIn S :=
  let ⟨C, l⟩ := y.law_map_le f
  ae_mono l (Measure.ae_smul_measure h C)

@[simp] theorem map_comp {φ : ℝ → ℝ} (h : Score φ) : (y.comp φ h).map f = (y.map f).comp φ h := by
  ext t; obtain e | e | ⟨a, e⟩ := h.cases t <;> simp [comp_eq_on, e]
@[simp] theorem map_shift (c : ℝ) : (y.shift c).map f = (y.map f).shift c := map_comp ..
@[simp] protected theorem map_smul (c : ℝ) : (c • y).map f = c • y.map f := map_comp ..
@[simp] theorem map_ind (Y : α) : (ind Y).map f = ind (f Y) := by ext; simp [ind_apply, apply_ite f]
@[simp] theorem map_const (c : ℝ) : (const c).map f = const c := by ext; simp [const_apply, apply_ite f]
@[simp] protected theorem map_zero : map 0 f = 0 := map_const f 0

section
variable {ι : Type*} {β : ι → Type*} [∀ i, Lattice (β i)] [∀ i, BoundedOrder (β i)] [∀ i, RankLattice (β i)]

/-- Conditions for map with fields `nonneg`, `rk_eq`. See `Flag.Grades.law`. -/
structure Grades (s : Finset ι) (w : ι → ℝ) (f : ∀ i, Map α (β i)) : Prop where
  nonneg (i) : 0 ≤ w i
  rk_eq (a) : ∑ i ∈ s, w i * rk (f i a) = rk a

namespace Grades
variable {s : Finset ι} {w : ι → ℝ} {f : ∀ i, Map α (β i)} (h : Grades s w f) (y z : Flag α)
include h

theorem law : ∑ i ∈ s, (w i).toNNReal • (y.map (f i)).law = y.law := .symm <| y.law_eq fun t => by
  rw [← h.rk_eq, Measure.real, Measure.finsetSum_apply, ENNReal.toReal_sum fun _ _ => by finiteness]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Measure.real]; simp [h.nonneg]

theorem integral {g : ℝ → ℝ} (i : Integrable g y.law) : ∑ i ∈ s, w i * ∫ x, g x ∂(y.map (f i)).law = ∫ x, g x ∂y.law := by
  rw [← h.law y, integral_finsetSum_measure fun _ _ => (integrable_map _ i).smul_measure_nnreal]; simp [NNReal.smul_def, h.nonneg]

theorem mean : ∑ i ∈ s, w i * (y.map (f i)).mean = y.mean := h.integral y y.integrable
theorem norm_sq : ∑ i ∈ s, w i * ‖y.map (f i)‖ ^ 2 = ‖y‖ ^ 2 := by simpa only [Flag.norm_sq] using h.integral y y.integrable_sq

theorem rk_inf_le (a b : α) : rk (a ⊓ b) ≤ ∑ i ∈ s, w i * rk (f i a ⊓ f i b) := by
  rw [← h.rk_eq]; gcongr with i; exacts [h.nonneg i, (f i).inf_le a b]

theorem integrates_meanOn (Z : α) : Integrates (fun t => ∑ i ∈ s, w i * rk (f i (y t) ⊓ f i Z) - rk (y t ⊓ Z))
    (∑ i ∈ s, w i * (y.map (f i)).meanOn (f i Z) - y.meanOn Z) :=
  ((Integrates.sum s fun i => ((y.map (f i)).integrates_meanOn (f i Z)).mul (w i)).sub (y.integrates_meanOn Z)).congr
    (fun t => by split_ifs <;> simp [mul_sub, h.rk_eq]) rfl

theorem integrates_pair : Integrates (fun t => ∑ i ∈ s, w i * (y.map (f i)).meanOn (f i (z t)) - y.meanOn (z t))
    (∑ i ∈ s, w i * pair (y.map (f i)) (z.map (f i)) - pair y z) :=
  ((Integrates.sum s fun i => ((y.map (f i)).integrates_pair (z.map (f i))).mul (w i)).sub (y.integrates_pair z)).congr
    (fun t => by split_ifs <;> simp [mul_sub, h.mean]) rfl

theorem meanOn_le (Z : α) : y.meanOn Z ≤ ∑ i ∈ s, w i * (y.map (f i)).meanOn (f i Z) :=
  sub_nonneg.1 (Integrates.zero.le (h.integrates_meanOn y Z) fun _ => sub_nonneg.2 (h.rk_inf_le ..))

theorem pair_le : pair y z ≤ ∑ i ∈ s, w i * pair (y.map (f i)) (z.map (f i)) :=
  sub_nonneg.1 (Integrates.zero.le (h.integrates_pair y z) fun _ => sub_nonneg.2 (h.meanOn_le ..))

theorem pair_eq (e : ∀ a b, ∑ i ∈ s, w i * rk (f i (y a) ⊓ f i (z b)) = rk (y a ⊓ z b)) :
    ∑ i ∈ s, w i * pair (y.map (f i)) (z.map (f i)) = pair y z :=
  sub_eq_zero.1 ((h.integrates_pair y z).unique .zero fun _ => (h.integrates_meanOn y _).unique .zero (by simp [e]))

theorem d2_sq_le : ∑ i ∈ s, w i * d2 (y.map (f i)) (z.map (f i)) ^ 2 ≤ d2 y z ^ 2 := by
  simp only [d2_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h.norm_sq, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
  linarith [h.pair_le y z]

theorem dist_le : ∑ i ∈ s, w i * dist (y.map (f i)) (z.map (f i)) ≤ dist y z :=
  (Integrates.sum s fun i => (integrates_dist _ _).mul (w i)).le (integrates_dist y z) fun t => by
    simp only [dist_eq_rk, ← h.rk_eq, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub (rk_mono ((f i).le_sup ..)) (rk_mono ((f i).inf_le ..))) (h.nonneg i)

end Grades
end

/-- Conditions for map with fields `pos`, `rk_eq`. See `Flag.Map.Scales.law`. -/
structure Map.Scales (c : ℝ) : Prop where
  pos : 0 < c
  rk_eq (a) : rk (f a) = c * rk a

/-- Conditions for map with fields `rk_eq`. See `Flag.Map.IsEmb.toIsSpec`. -/
structure Map.IsSpec : Prop where
  rk_eq (a) : rk (f a) = rk a

/-- Structure for map with fields `inf`. See `Flag.Map.IsEmb.d2`. -/
structure Map.IsEmb : Prop extends f.IsSpec where
  inf (a b) : f (a ⊓ b) = f a ⊓ f b

namespace Map.Scales
variable {f} {c : ℝ} (h : f.Scales c) (y z : Flag α)
include h

theorem grades : Grades {()} (fun _ => c⁻¹) fun _ => f := ⟨fun _ => inv_nonneg.2 h.pos.le, by simp [h.rk_eq, h.pos.ne']⟩
theorem law : (y.map f).law = c.toNNReal • y.law := law_eq _ (by simp [h.rk_eq, h.pos.le])
theorem integral (g : ℝ → ℝ) : ∫ x, g x ∂(y.map f).law = c * ∫ x, g x ∂y.law := by simp [h.law, NNReal.smul_def, h.pos.le]
theorem mean : (y.map f).mean = c * y.mean := h.integral y _
theorem norm_sq : ‖y.map f‖ ^ 2 = c * ‖y‖ ^ 2 := by simp only [Flag.norm_sq, h.integral]
theorem pair_le : c * pair y z ≤ pair (y.map f) (z.map f) := by simpa [le_inv_mul_iff₀ h.pos] using h.grades.pair_le y z
theorem d2_sq_le : d2 (y.map f) (z.map f) ^ 2 ≤ c * d2 y z ^ 2 := by simpa [inv_mul_le_iff₀ h.pos] using h.grades.d2_sq_le y z
theorem dist_le : dist (y.map f) (z.map f) ≤ c * dist y z := by simpa [inv_mul_le_iff₀ h.pos] using h.grades.dist_le y z

theorem sup {a b : α} (e : f (a ⊓ b) = f a ⊓ f b) : f (a ⊔ b) = f a ⊔ f b := .symm <| eq_of_le_of_rk_le (f.le_sup a b) <| by
  have := rk_sup_add_inf (f a) (f b)
  simp only [← e, h.rk_eq] at this ⊢; linarith [congrArg (c * ·) (rk_sup_add_inf a b)]

variable {y z} (e : ∀ s t, f (y s ⊓ z t) = f (y s) ⊓ f (z t))
include e

theorem joint_eq : joint (y.map f) (z.map f) = c.toNNReal • joint y z :=
  Flag.joint_eq _ _ fun s t => by rw [measureReal_nnreal_smul_apply, joint_quadrant]; simp [← e, h.rk_eq, h.pos.le]
theorem pair_eq : pair (y.map f) (z.map f) = c * pair y z := by simp [pair, h.joint_eq e, NNReal.smul_def, h.pos.le]
theorem d2_sq_eq : d2 (y.map f) (z.map f) ^ 2 = c * d2 y z ^ 2 := by simp only [d2_sq, h.pair_eq e, h.norm_sq]; ring
theorem dist_eq : dist (y.map f) (z.map f) = c * dist y z := by simp [dist_def, h.joint_eq e, NNReal.smul_def, h.pos.le]

end Map.Scales

namespace Map.IsSpec
variable {f} (h : f.IsSpec) (y z : Flag α)
include h

theorem scales : f.Scales 1 := ⟨one_pos, by simp [h.rk_eq]⟩
theorem law : (y.map f).law = y.law := by simp [h.scales.law]
theorem mean : (y.map f).mean = y.mean := by simp [h.scales.mean]
theorem norm : ‖y.map f‖ = ‖y‖ := by simpa using h.scales.norm_sq y
theorem pair_le : pair y z ≤ pair (y.map f) (z.map f) := by simpa using h.scales.pair_le y z
theorem d2_le : d2 (y.map f) (z.map f) ≤ d2 y z := le_of_sq_le_sq (by simpa using h.scales.d2_sq_le y z) (by simp)
theorem dist_le : dist (y.map f) (z.map f) ≤ dist y z := by simpa using h.scales.dist_le y z

variable {y z} (e : ∀ s t, f (y s ⊓ z t) = f (y s) ⊓ f (z t))
include e

theorem joint_eq : joint (y.map f) (z.map f) = joint y z := by simp [h.scales.joint_eq e]
theorem pair_eq : pair (y.map f) (z.map f) = pair y z := by simp only [pair, h.joint_eq e]
theorem d2_eq : d2 (y.map f) (z.map f) = d2 y z := by simp only [d2, h.joint_eq e]
theorem dist_eq : dist (y.map f) (z.map f) = dist y z := by simp only [dist_def, h.joint_eq e]

end Map.IsSpec

namespace Map.IsEmb
variable {f} (h : f.IsEmb) (y z : Flag α)
include h

theorem sup (a b : α) : f (a ⊔ b) = f a ⊔ f b := h.scales.sup (h.inf a b)
theorem joint : joint (y.map f) (z.map f) = joint y z := h.joint_eq fun _ _ => h.inf ..
theorem pair : pair (y.map f) (z.map f) = pair y z := h.pair_eq fun _ _ => h.inf ..
theorem d2 : d2 (y.map f) (z.map f) = d2 y z := h.d2_eq fun _ _ => h.inf ..
theorem dist : dist (y.map f) (z.map f) = dist y z := h.dist_eq fun _ _ => h.inf ..
theorem meanOn (Z : α) : (y.map f).meanOn (f Z) = y.meanOn Z := by simpa using h.pair y (ind Z)
theorem map_inj {y z : Flag α} : y.map f = z.map f ↔ y = z := by simp only [← d2_eq_zero, h.d2]

end Map.IsEmb

end GaussianFoundations.Flag
