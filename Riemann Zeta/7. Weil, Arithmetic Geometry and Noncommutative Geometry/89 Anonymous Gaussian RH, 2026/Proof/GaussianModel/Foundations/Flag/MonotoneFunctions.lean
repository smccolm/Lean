-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.JointLaw

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable (y z : Flag α) {φ ψ : ℝ → ℝ} {P : α → Prop} {c : ℝ}

/-- Construction for monotone functions used in `Flag.law_ofVar`, `Flag.ind`. -/
def ofVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (Y : ℝ → α) (anti : Antitone Y)
    (hX : MemLp X 2 P) (h1 : P.real univ = rk (⊤ : α)) (h : ∀ t, P.real {ω | t ≤ X ω} = rk (Y t)) : Flag α :=
  ⟨Y, anti, P.map X, inferInstance, (map_measureReal_apply_of_aemeasurable hX.aemeasurable .univ).trans h1,
    fun t => (map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici).trans (h t),
    (memLp_map_measure_iff (by fun_prop) hX.aemeasurable).2 hX⟩

theorem law_ofVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (Y : ℝ → α) (anti)
    (hX : MemLp X 2 P) (h1 h) : (ofVar Y anti hX h1 h).law = P.map X :=
  law_eq _ fun t => (map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici).trans (h t)

/-- Conditions for monotone functions with fields `mono`, `closed`, `growth`. See `Flag.on_mono`. -/
structure Score (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  closed (t : ℝ) : IsClosed {x | t ≤ φ x}
  growth : ∃ C D, ∀ x, |φ x| ≤ C * |x| + D

namespace Score

theorem of_continuous (m : Monotone φ) (c : Continuous φ) (C D : ℝ) (g : ∀ x, |φ x| ≤ C * |x| + D) : Score φ :=
  ⟨m, fun _ => isClosed_le continuous_const c, C, D, g⟩

theorem of_lipschitz {K} (m : Monotone φ) (h : LipschitzWith K φ) : Score φ := .of_continuous m h.continuous K |φ 0| fun x => by
  have := h.dist_le_mul x 0; simp only [Real.dist_eq, sub_zero] at this; linarith [abs_sub_abs_le_abs_sub (φ x) (φ 0)]

theorem id : Score fun x => x := .of_lipschitz monotone_id .id
theorem const (c : ℝ) : Score fun _ => c := .of_lipschitz monotone_const (.const c)
theorem add (c : ℝ) : Score (· + c) := .of_continuous (monotone_id.add_const c) (by fun_prop) 1 |c| (by simp [abs_add_le])
theorem mul (h : 0 ≤ c) : Score (c * ·) := .of_continuous (monotone_id.const_mul h) (by fun_prop) |c| 0 (by simp)
protected theorem max (c : ℝ) : Score (max · c) := .of_lipschitz (monotone_id.max monotone_const) (LipschitzWith.id.max_const c)
protected theorem min (c : ℝ) : Score (min · c) := .of_lipschitz (monotone_id.min monotone_const) (LipschitzWith.id.min_const c)

theorem floor : Score fun x => ⌊x⌋ :=
  ⟨Int.cast_mono.comp Int.floor_mono, fun t => by simp only [← Int.ceil_le, Int.le_floor]; exact isClosed_Ici, 1, 1, fun x => by
    have := Int.floor_le x; have := Int.lt_floor_add_one x; grind⟩

theorem cases (h : Score φ) (t : ℝ) : (∀ x, ¬t ≤ φ x) ∨ (∀ x, t ≤ φ x) ∨ ∃ a, ∀ x, t ≤ φ x ↔ a ≤ x := by
  refine or_iff_not_imp_left.2 fun n => or_iff_not_imp_left.2 fun b => ?_
  push Not at n b
  have b : BddBelow {x | t ≤ φ x} := b.imp fun a ha x hx => (h.mono.reflect_lt (ha.trans_le hx)).le
  exact ⟨_, fun x => ⟨fun hx => csInf_le b hx, fun hx => le_trans ((h.closed t).csInf_mem n b) (h.mono hx)⟩⟩

theorem comp (h : Score φ) (h' : Score ψ) : Score fun x => φ (ψ x) := by
  refine ⟨h.mono.comp h'.mono, fun t => ?_, ?_⟩
  · obtain e | e | ⟨a, e⟩ := h.cases t <;> simp only [e] <;> simp [h'.closed]
  · obtain ⟨C, D, g⟩ := h.growth; obtain ⟨C', D', g'⟩ := h'.growth
    exact ⟨|C| * C', |C| * D' + D, fun x => by nlinarith [g (ψ x), g' x, abs_nonneg C, le_abs_self C, abs_nonneg (ψ x)]⟩

theorem memLp (h : Score φ) : MemLp φ 2 y.law :=
  let ⟨C, D, g⟩ := h.growth
  ((y.memLp.abs.const_mul C).add (memLp_const D)).mono' h.mono.measurable.aestronglyMeasurable (.of_forall g)

end Score

open Classical in
/-- `if U = ∅ then ⊥ else if BddBelow U then y (sInf U) else ⊤`, as used in `Flag.on_Ici`, `Flag.on_univ`. -/
def on (U : Set ℝ) : α := if U = ∅ then ⊥ else if BddBelow U then y (sInf U) else ⊤

@[simp] theorem on_empty : y.on ∅ = ⊥ := by simp [on]
@[simp] theorem on_univ : y.on univ = ⊤ := by simp [on]
@[simp] theorem on_Ici (a : ℝ) : y.on {x | a ≤ x} = y a := by simp [on, Ici_def, nonempty_Ici.ne_empty, bddBelow_Ici]

theorem on_mono (h : Score φ) (h' : Score ψ) {s t : ℝ} (l : ∀ x, s ≤ φ x → t ≤ ψ x) : y.on {x | s ≤ φ x} ≤ y.on {x | t ≤ ψ x} := by
  obtain e | e | ⟨a, e⟩ := h.cases s <;> obtain e' | e' | ⟨b, e'⟩ := h'.cases t <;> simp only [e, e'] at l ⊢ <;> try (simp; done)
  · simp at l
  · linarith [l (b - 1) trivial]
  · exact (l a le_rfl).elim
  · simpa using y.antitone (l a le_rfl)

/-- Construction for monotone functions used in `Flag.comp_id`, `Flag.In.comp`. -/
def comp (φ : ℝ → ℝ) (h : Score φ) : Flag α :=
  ofVar (fun t => y.on {x | t ≤ φ x}) (fun _ _ l => y.on_mono h h fun _ => l.trans) (h.memLp y) y.law_univ fun t => by
    obtain e | e | ⟨a, e⟩ := h.cases t <;> simp only [e, on_Ici] <;> simp [Ici_def]

section
variable (h : Score φ) (h' : Score ψ) {t a : ℝ}

theorem comp_eq_on (t : ℝ) : y.comp φ h t = y.on {x | t ≤ φ x} := rfl
theorem comp_apply (e : ∀ x, t ≤ φ x ↔ a ≤ x) : y.comp φ h t = y a := by simp [comp_eq_on, e]
theorem comp_apply_top (e : ∀ x, t ≤ φ x) : y.comp φ h t = ⊤ := by simp [comp_eq_on, e]
theorem comp_apply_bot (e : ∀ x, φ x < t) : y.comp φ h t = ⊥ := by simp [comp_eq_on, (e _).not_ge]
theorem law_comp : (y.comp φ h).law = y.law.map φ := law_ofVar ..
@[simp] theorem comp_id (h) : y.comp (fun x => x) h = y := ext fun _ => y.comp_apply h fun _ => .rfl
theorem comp_le_comp (l : ∀ x, φ x ≤ ψ x) : y.comp φ h ≤ y.comp ψ h' := fun _ => y.on_mono h h' fun x e => e.trans (l x)

theorem comp_comp : (y.comp ψ h').comp φ h = y.comp (fun x => φ (ψ x)) (h.comp h') := by
  ext t; obtain e | e | ⟨a, e⟩ := h.cases t <;> simp only [comp_eq_on, e, on_Ici] <;> simp

theorem comp_mono {y z : Flag α} (h : Score φ) (l : y ≤ z) : y.comp φ h ≤ z.comp φ h := le_def.2 fun t => by
  obtain e | e | ⟨a, e⟩ := h.cases t <;> simp [comp_eq_on, e, le_def.1 l]

theorem joint_comp : joint (y.comp φ h) (z.comp ψ h') = (joint y z).map fun p => (φ p.1, ψ p.2) :=
  joint_eq_map _ _ (h.mono.measurable.prodMap h'.mono.measurable) fun s t => by
    obtain e | e | ⟨a, e⟩ := h.cases s <;> obtain e' | e' | ⟨b, e'⟩ := h'.cases t <;> simp [comp_eq_on, e, e']

theorem integral_comp (f : ℝ → ℝ) (hf : Measurable f := by fun_prop) : ∫ x, f x ∂(y.comp φ h).law = ∫ x, f (φ x) ∂y.law := by
  rw [law_comp, integral_map h.mono.measurable.aemeasurable hf.aestronglyMeasurable]

theorem integral_joint_comp (f : ℝ × ℝ → ℝ) (hf : Measurable f := by fun_prop) :
    ∫ p, f p ∂joint (y.comp φ h) (z.comp ψ h') = ∫ p, f (φ p.1, ψ p.2) ∂joint y z := by
  rw [joint_comp]; exact integral_map (h.mono.measurable.prodMap h'.mono.measurable).aemeasurable hf.aestronglyMeasurable

theorem integral_joint_comp_self (f : ℝ × ℝ → ℝ) (hf : Measurable f := by fun_prop) :
    ∫ p, f p ∂joint (y.comp φ h) (y.comp ψ h') = ∫ x, f (φ x, ψ x) ∂y.law := by
  have := h.mono.measurable; have := h'.mono.measurable
  rw [integral_joint_comp y y h h' f, joint_self, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]

theorem mean_comp : (y.comp φ h).mean = ∫ x, φ x ∂y.law := y.integral_comp h _
theorem norm_comp_sq : ‖y.comp φ h‖ ^ 2 = ∫ x, φ x ^ 2 ∂y.law := by rw [norm_sq, y.integral_comp h _]
theorem pair_comp : pair (y.comp φ h) z = ∫ p, φ p.1 * p.2 ∂joint y z := by
  simpa [pair] using integral_joint_comp y z h .id fun p => p.1 * p.2
theorem d2_comp_sq : d2 (y.comp φ h) y ^ 2 = ∫ x, (φ x - x) ^ 2 ∂y.law := by
  simpa [d2_sq_eq_integral] using integral_joint_comp_self y h .id fun p => (p.1 - p.2) ^ 2

end

/-- Construction for monotone functions used in `Flag.ind_apply`, `Flag.IsLat.ind`. -/
def ind (Y : α) : Flag α := by
  refine ofVar (P := volume.restrict (Ioc 0 (rk (⊤ : α)))) (X := (Iic (rk Y)).indicator fun _ => 1)
    (fun t => if t ≤ 0 then ⊤ else if t ≤ 1 then Y else ⊥) (fun s t l => ?_) ((memLp_const 1).indicator measurableSet_Iic) (by simp) fun t => ?_
  · dsimp only; split_ifs <;> first | (exfalso; linarith) | simp
  · simp only [indicator_apply, mem_Iic]; split_ifs with h h'
    · rw [show {ω : ℝ | t ≤ if ω ≤ rk Y then 1 else 0} = univ by grind]; simp
    · rw [show {ω : ℝ | t ≤ if ω ≤ rk Y then 1 else 0} = Iic (rk Y) by grind]; simp [Iic_inter_Ioc_of_le (rk_le_top Y)]
    · rw [show {ω : ℝ | t ≤ if ω ≤ rk Y then 1 else 0} = ∅ by grind]; simp

theorem ind_apply (Y : α) (t : ℝ) : ind Y t = if t ≤ 0 then ⊤ else if t ≤ 1 then Y else ⊥ := rfl

/-- `(ind ⊥).comp _ (.const c)`, as used in `Flag.comp_const`, `Flag.const_zero`. -/
def const (c : ℝ) : Flag α := (ind ⊥).comp _ (.const c)

theorem const_apply (c t : ℝ) : (const c : Flag α) t = if t ≤ c then ⊤ else ⊥ := by split_ifs with h <;> simp [const, comp_eq_on, h]
@[simp] theorem comp_const (h) : y.comp (fun _ => c) h = const c := by ext t; by_cases h : t ≤ c <;> simp [const, comp_eq_on, h]

instance instZero : Zero (Flag α) := ⟨const 0⟩

@[simp] theorem const_zero : (const 0 : Flag α) = 0 := rfl
protected theorem zero_apply (t : ℝ) : (0 : Flag α) t = if t ≤ 0 then ⊤ else ⊥ := const_apply 0 t

/-- `y.comp _ (.add c)`, as used in `Flag.d2_shift`, `Flag.In.shift`. -/
def shift (c : ℝ) : Flag α := y.comp _ (.add c)

instance : SMul ℝ (Flag α) := ⟨fun c y => y.comp _ (.mul (le_max_right c 0))⟩

theorem smul_def (c : ℝ) : c • y = y.comp _ (.mul (le_max_right c 0)) := rfl
theorem smul_eq (h : 0 ≤ c) : c • y = y.comp _ (.mul h) := by simp [smul_def, h]
@[simp] theorem shift_apply (c t : ℝ) : y.shift c t = y (t - c) := y.comp_apply _ (by simp)
protected theorem smul_apply (h : 0 < c) (t : ℝ) : (c • y) t = y (t / c) := y.comp_apply _ (by simp [h.le, div_le_iff₀' h])
@[simp] theorem shift_zero : y.shift 0 = y := by ext; simp
@[simp] theorem shift_shift (c d : ℝ) : (y.shift c).shift d = y.shift (c + d) := by ext; simp [sub_sub, add_comm]
@[simp] theorem shift_const (c d : ℝ) : (const c : Flag α).shift d = const (c + d) := by ext; simp [const_apply]
@[simp] protected theorem one_smul : (1 : ℝ) • y = y := by simp [smul_def]
@[simp] protected theorem zero_smul : (0 : ℝ) • y = 0 := by simp [smul_def]
theorem const_comp (h : Score φ) : (const c : Flag α).comp φ h = const (φ c) := by rw [const, comp_comp, comp_const]
@[simp] protected theorem smul_zero (c : ℝ) : c • (0 : Flag α) = 0 := (const_comp _).trans (by simp)
protected theorem smul_smul {d : ℝ} (h : 0 ≤ c) (h' : 0 ≤ d) : c • d • y = (c * d) • y := by
  simp [smul_eq, h, h', mul_nonneg h h', comp_comp, mul_assoc]
theorem smul_shift (h : 0 ≤ c) (d : ℝ) : c • y.shift d = (c • y).shift (c * d) := by simp [smul_eq, h, shift, comp_comp, mul_add]

@[simp] theorem mean_const (c : ℝ) : (const c : Flag α).mean = rk (⊤ : α) * c := by rw [const, mean_comp]; simp
@[simp] theorem mean_zero : (0 : Flag α).mean = 0 := by simpa using mean_const (α := α) 0
@[simp] theorem mean_shift (c : ℝ) : (y.shift c).mean = y.mean + rk (⊤ : α) * c := by
  rw [shift, mean_comp, integral_add y.integrable (by simp)]; simp [mean]
theorem mean_smul (h : 0 ≤ c) : (c • y).mean = c * y.mean := by rw [smul_eq y h, mean_comp, integral_const_mul, mean]

@[simp] theorem pair_const_left (c : ℝ) : pair (const c) y = c * y.mean := by rw [const, pair_comp, integral_const_mul, mean_snd]
@[simp] theorem pair_const_right (c : ℝ) : pair y (const c) = c * y.mean := by simp [pair_comm y]
@[simp] theorem pair_zero_left : pair 0 y = 0 := by simpa using y.pair_const_left 0
@[simp] theorem pair_zero_right : pair y 0 = 0 := by simp [pair_comm y]
@[simp] protected theorem norm_zero : ‖(0 : Flag α)‖ = 0 := by simpa only [pair_self, sq_eq_zero_iff] using pair_zero_left (0 : Flag α)
@[simp] theorem d2_zero : d2 y 0 = ‖y‖ := by simp [d2_eq]
@[simp] protected theorem norm_eq_zero {y : Flag α} : ‖y‖ = 0 ↔ y = 0 := by rw [← d2_zero, d2_eq_zero]

theorem pair_shift_left (c : ℝ) : pair (y.shift c) z = pair y z + c * z.mean := by rw [shift, pair_comp, integral_quad y z 0 1 0 0 c 0]; ring
theorem pair_shift_right (c : ℝ) : pair y (z.shift c) = pair y z + c * y.mean := by simp only [pair_comm y, pair_shift_left]
theorem pair_smul_left (h : 0 ≤ c) : pair (c • y) z = c * pair y z := by rw [smul_eq y h, pair_comp, integral_quad y z 0 c 0 0 0 0]; ring
theorem pair_smul_right (h : 0 ≤ c) : pair y (c • z) = c * pair y z := by simp only [pair_comm y, pair_smul_left _ _ h]

theorem norm_shift_sq (c : ℝ) : ‖y.shift c‖ ^ 2 = ‖y‖ ^ 2 + 2 * c * y.mean + rk (⊤ : α) * c ^ 2 := by
  rw [← pair_self, pair_shift_left, pair_shift_right]; simp; ring
protected theorem norm_smul (h : 0 ≤ c) : ‖c • y‖ = c * ‖y‖ := by
  rw [← sq_eq_sq₀ (by simp) (mul_nonneg h (by simp)), ← pair_self, pair_smul_left _ _ h, pair_smul_right _ _ h, pair_self]; ring
@[simp] theorem d2_shift (c : ℝ) : d2 (y.shift c) (z.shift c) = d2 y z := by rw [d2, shift, shift, integral_joint_comp _ _ _ _ _]; simp [d2]
theorem d2_smul (h : 0 ≤ c) : d2 (c • y) (c • z) = c * d2 y z := by
  rw [← sq_eq_sq₀ (by simp) (mul_nonneg h (by simp))]
  simp only [mul_pow, d2_sq, pair_smul_left _ _ h, pair_smul_right _ _ h, Flag.norm_smul _ h]; ring

instance : Lattice (Flag α) where
  inf y z := ofVar (fun t => y t ⊓ z t) (y.antitone.inf z.antitone) ((memLp_fst y z).inf (memLp_snd y z)) (by simp) (by simp)
  sup y z := ofVar (fun t => y t ⊔ z t) (y.antitone.sup z.antitone) ((memLp_fst y z).sup (memLp_snd y z)) (by simp) (by simp)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' t := le_inf (h t) (h' t)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' t := sup_le (h t) (h' t)

@[simp] protected theorem inf_apply (t : ℝ) : (y ⊓ z) t = y t ⊓ z t := rfl
@[simp] protected theorem sup_apply (t : ℝ) : (y ⊔ z) t = y t ⊔ z t := rfl
theorem law_inf : (y ⊓ z).law = (joint y z).map fun p => min p.1 p.2 := law_ofVar ..
theorem law_sup : (y ⊔ z).law = (joint y z).map fun p => max p.1 p.2 := law_ofVar ..

variable {y z}

theorem In.comp (H : y.In P) (hP : IsLat P) (h : Score φ) : (y.comp φ h).In P := fun t => by
  obtain e | e | ⟨a, e⟩ := h.cases t <;> simp [comp_eq_on, e, H _, hP.bot, hP.top]
theorem In.shift (H : y.In P) (c : ℝ) : (y.shift c).In P := fun t => by simp [H _]
theorem In.smul (H : y.In P) (hP : IsLat P) (c : ℝ) : (c • y).In P := H.comp hP _
theorem In.inf (H : y.In P) (H' : z.In P) (hP : IsLat P) : (y ⊓ z).In P := fun t => hP.inf (H t) (H' t)
theorem In.sup (H : y.In P) (H' : z.In P) (hP : IsLat P) : (y ⊔ z).In P := fun t => hP.sup (H t) (H' t)
theorem IsLat.ind (hP : IsLat P) {Y : α} (h : P Y) : (ind Y).In P := fun t => by rw [ind_apply]; split_ifs; exacts [hP.top, h, hP.bot]
theorem IsLat.const (hP : IsLat P) (c : ℝ) : (const c).In P := (hP.ind hP.bot).comp hP _
theorem IsLat.zero (hP : IsLat P) : (0 : Flag α).In P := hP.const 0

end GaussianFoundations.Flag
