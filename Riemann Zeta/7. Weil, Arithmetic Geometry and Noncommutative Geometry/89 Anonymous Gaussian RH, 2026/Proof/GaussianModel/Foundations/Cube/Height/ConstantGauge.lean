-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Height.Gauge

noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology
open scoped ENNReal

variable {R J : Type} [Ring R] {ι κ μ : Type}

/-- `f.map AddMonoidAlgebra.singleZeroRingHom`, as used in `Cube.lift_mul`, `Cube.lift_one`. -/
def lift (f : Matrix ι κ R) : Matrix ι κ (RealShiftAlgebra R) := f.map AddMonoidAlgebra.singleZeroRingHom

/-- `(lift f).vecMulLinear`, as used in `Cube.lin_mem`, `Cube.lin_apply`. -/
def lin [Fintype ι] (f : Matrix ι κ R) : Row R ι →ₗ[RealShiftAlgebra R] Row R κ := (lift f).vecMulLinear

theorem lin_apply [Fintype ι] (f : Matrix ι κ R) (x : Row R ι) : lin f x = x ᵥ* lift f := rfl
theorem lift_mul [Fintype κ] (f : Matrix ι κ R) (g : Matrix κ μ R) : lift (f * g) = lift f * lift g :=
  Matrix.map_mul
@[simp] theorem lift_one [DecidableEq κ] : lift (1 : Matrix κ κ R) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- `.of (lift f)`, as used in `Cube.up_rows`, `Cube.rows_one`. -/
def rows [Finite ι] (f : Matrix ι κ R) : Rows R κ := .of (lift f)

open Classical in
instance [Finite κ] : One (Rows R κ) := ⟨rows (1 : Matrix κ κ R)⟩

variable [Fintype ι] [Fintype κ] [Fintype μ]

@[simp] theorem rows_one [DecidableEq κ] : rows (1 : Matrix κ κ R) = 1 := by
  change _ = rows _; congr!
omit [Fintype μ] in
@[simp] theorem map_lin_lin (f : Matrix ι κ R) (g : Matrix κ μ R) (m : Rows R ι) :
    (m.map (lin f)).map (lin g) = m.map (lin (f * g)) := by
  rw [Rows.map_map]; congr 1; exact LinearMap.ext fun x => by simp [lin_apply, lift_mul]
omit [Fintype μ] in
@[simp] theorem map_lin_one [DecidableEq κ] (m : Rows R κ) : m.map (lin (1 : Matrix κ κ R)) = m := by ext; simp [lin_apply]
omit [Fintype μ] in
@[simp] theorem rows_map_lin (f : Matrix ι κ R) (g : Matrix κ μ R) : (rows f).map (lin g) = rows (f * g) := by
  rw [rows, rows, lift_mul]; exact Rows.map_of ..
omit [Fintype μ] in
@[simp] theorem one_map_lin (g : Matrix κ μ R) : (1 : Rows R κ).map (lin g) = rows g := by
  classical rw [← rows_one, rows_map_lin, Matrix.one_mul]
omit [Fintype κ] in
theorem of_fromRows (f : Matrix ι κ (RealShiftAlgebra R)) (g : Matrix μ κ (RealShiftAlgebra R)) :
    Rows.of (f.fromRows g) = .of f ⊔ .of g := Rows.ext (Set.Sum.elim_range ..)
omit [Fintype κ] in
@[simp] theorem rows_fromRows (f : Matrix ι κ R) (g : Matrix μ κ R) : rows (f.fromRows g) = rows f ⊔ rows g := by
  rw [rows, lift, fromRows_map, of_fromRows]; rfl
omit [Fintype κ] in
theorem lin_mem (f : Matrix ι κ R) (x) : lin f x ∈ Submodule.span (RealShiftAlgebra R) (rows f).1 :=
  (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, (vecMul_eq_sum ..).symm⟩
omit [Fintype κ] in
theorem dom_map_lin (f : Matrix ι κ R) (m : Rows R ι) : Dom (m.map (lin f)) (rows f) := by
  rintro _ ⟨x, -, rfl⟩; exact lin_mem f x
theorem dom_one (m : Rows R κ) : Dom m 1 := by classical simpa using dom_map_lin (1 : Matrix κ κ R) m
omit [Fintype κ] in
theorem up_rows (f : Matrix ι κ R) (b : ℝ) : up b (rows f) = .of (f.map (AddMonoidAlgebra.single (-b))) := by
  refine (Rows.map_of _ _).trans (congrArg Rows.of (funext₂ fun i k => ?_))
  simp [upL_apply, lift, sh]

theorem tendsto_increment {φ : ℝ → ℝ} {e r : ℝ} (he : 0 < e) (h : Monotone fun b => φ (b + e) - φ b)
    (t : Tendsto (fun b => φ b / b) atTop (𝓝 r)) : Tendsto (fun b => φ (b + e) - φ b) atTop (𝓝 (e * r)) := by
  have key (b : ℝ) : Tendsto (fun n : ℕ => (φ (b + n * e) - φ b) / n) atTop (𝓝 (e * r)) := by
    have u : Tendsto (fun n : ℕ => b + n * e) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const he)
    have := (((tendsto_const_div_atTop_nhds_zero_nat b).add_const e).mul (t.comp u)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (φ b))
    simp only [zero_add, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [u.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h1 h2
    simp only [Function.comp]; field_simp
  refine tendsto_atTop_isLUB h ⟨?_, fun c hc => le_of_tendsto (key 0) ?_⟩
  · rintro _ ⟨b, rfl⟩
    refine ge_of_tendsto (key b) ((eventually_gt_atTop 0).mono fun n hn => (le_div_iff₀ (by positivity)).2 ?_)
    clear hn; induction n with
    | zero => simp
    | succ n ih =>
      have := h (le_add_of_nonneg_right (by positivity) : b ≤ b + n * e)
      push_cast at *; rw [add_mul, one_mul, ← add_assoc]; linarith
  · refine (eventually_gt_atTop 0).mono fun n hn => (div_le_iff₀ (by positivity)).2 ?_
    clear hn; induction n with
    | zero => simp
    | succ n ih =>
      have := hc ⟨0 + n * e, rfl⟩
      push_cast at *; rw [add_mul, one_mul, ← add_assoc]; linarith

variable {O : Subring (RealShiftAlgebra R)} {ρ : ConstFun J R} {ℓ : ConstFun J (RealShiftAlgebra R)} {C : κ → J} {m n : Rows R κ}

variable (ℓ C) in
/-- Construction for constant gauge used in `Cube.IsLength.len_of`, `Cube.IsLength.len_mono`. -/
def len (m : Rows R κ) : ℝ := have := m.2.fintype; ℓ (.of fun x : m.1 => x.1) C

variable (ℓ C) in
/-- Construction for constant gauge used in `Cube.IsLength.cond_map`, `Cube.IsLength.gauge_cond`. -/
def cond : GaugeFun R κ := fun m n => .ofReal (len ℓ C (n ⊔ m) - len ℓ C n)

variable (ℓ C) in
/-- Construction for constant gauge used in `Cube.IsLength.sat_map`, `Cube.IsLength.sat_one`. -/
def sat : GaugeFun R κ := fun m n => ⨆ b, cond ℓ C (up b m) (up b n)

omit [Fintype κ] in
theorem Rows.exists_of (m : Rows R κ) : ∃ (ι : Type) (_ : Fintype ι) (f : Matrix ι κ (RealShiftAlgebra R)), m = .of f :=
  have := m.2.fintype; ⟨m.1, this, fun x => x.1, Rows.ext Subtype.range_coe.symm⟩

/-- Predicate for constant gauge used in `Cube.IsLength.sat_map`, `Cube.IsLength.cond_map`. -/
def Plain (a : Matrix κ μ (RealShiftAlgebra R)) (C : κ → J) (C' : μ → J) : Prop :=
  ∀ k k', a k k' = 0 ∨ C k = C' k' ∧ ∃ e, 0 ≤ e ∧ a k k' = sh R e

namespace IsLength
variable (h : IsLength O ρ ℓ)
include h

theorem isOrder : IsOrder O := ⟨h.sh_mem _, h.bounded⟩

theorem le {f : Matrix ι κ (RealShiftAlgebra R)} {g : Matrix μ κ (RealShiftAlgebra R)} (l : RowsInSpan O (.of f) (.of g)) : ℓ f C ≤ ℓ g C := by
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun O).1 (l ⟨i, rfl⟩)
  convert h.left (.of fun i j => (a i j).1) g C fun i j => (a i j).2
  funext i k; simp [← ha i, Matrix.mul_apply, Subring.smul_def]

theorem len_of (f : Matrix ι κ (RealShiftAlgebra R)) : len ℓ C (.of f) = ℓ f C := by
  let _ := (Rows.of f).2.fintype
  exact le_antisymm (h.le (.of_le Subtype.range_coe.le)) (h.le (.of_le Subtype.range_coe.ge))

theorem len_nonneg (m : Rows R κ) : 0 ≤ len ℓ C m := by
  obtain ⟨_, _, f, rfl⟩ := m.exists_of; rw [h.len_of]; exact h.nonneg ..

theorem len_mono (l : RowsInSpan O m n) : len ℓ C m ≤ len ℓ C n := by
  obtain ⟨_, _, f, rfl⟩ := m.exists_of; obtain ⟨_, _, g, rfl⟩ := n.exists_of
  rw [h.len_of, h.len_of]; exact h.le l

theorem len_submod (m m' n : Rows R κ) :
    len ℓ C (m ⊔ (m' ⊔ n)) + len ℓ C n ≤ len ℓ C (m ⊔ n) + len ℓ C (m' ⊔ n) := by
  obtain ⟨_, _, f, rfl⟩ := m.exists_of; obtain ⟨_, _, f', rfl⟩ := m'.exists_of
  obtain ⟨_, _, g, rfl⟩ := n.exists_of
  simpa only [← h.len_of, of_fromRows] using h.submod f f' g C

theorem gauge_cond (C : κ → J) : IsGauge O (cond ℓ C) where
  zero l := by simpa [cond] using h.len_mono (RowsInSpan.rfl.sup l)
  chain m m' n := by
    unfold cond
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.len_mono RowsInSpan.rfl.inl)) (sub_nonneg.2 (h.len_mono RowsInSpan.rfl.inl)),
      sup_assoc]; congr 1; ring
  anti m n n' := ENNReal.ofReal_le_ofReal <| by
    have := h.len_submod (C := C) m n' n
    rw [sup_comm m, sup_comm m, sup_comm n'] at this; linarith

theorem cond_map {a : Matrix κ μ (RealShiftAlgebra R)} {C'} (ha : Plain a C C') (m n : Rows R κ) :
    cond ℓ C' (m.map a.vecMulLinear) (n.map a.vecMulLinear) ≤ cond ℓ C m n := by
  obtain ⟨_, _, f, rfl⟩ := m.exists_of; obtain ⟨_, _, g, rfl⟩ := n.exists_of
  have e {ι : Type} [Fintype ι] (f : Matrix ι κ (RealShiftAlgebra R)) : (Rows.of f).map a.vecMulLinear = .of (f * a) :=
    Rows.map_of ..
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sup_comm, sup_comm (Rows.of g), e, e]
  simpa only [← h.len_of, of_fromRows] using h.right f g a C C' ha

theorem monotone_cond (m n : Rows R κ) : Monotone fun b => cond ℓ C (up b m) (up b n) := fun a b l => by
  classical
  have e (m : Rows R κ) : m.map (diagonal fun _ => sh R (b - a)).vecMulLinear = up (a - b) m := by
    unfold up; congr 1; exact LinearMap.ext fun x => funext fun k => by simp [upL_apply, sh_comm]
  simpa [e] using h.cond_map (a := diagonal fun _ => sh R (b - a)) (C := C) (C' := C) (fun k k' => by
    obtain rfl | e := eq_or_ne k k'
    exacts [.inr ⟨rfl, b - a, by linarith, by simp⟩, .inl (by simp [e])]) (up b m) (up b n)

theorem gauge_sat (C : κ → J) : IsGauge O (sat ℓ C) where
  zero l := by simp [sat, (h.gauge_cond C).zero (l.up _)]
  chain m m' n := by
    unfold sat
    rw [ENNReal.iSup_add_iSup_of_monotone (h.monotone_cond ..) (h.monotone_cond ..)]
    simp [(h.gauge_cond C).chain]
  anti m n n' := iSup_mono fun b => by simp [(h.gauge_cond C).anti]

omit h in
theorem flat_sat : Flat (sat ℓ C) := .of_le fun e m n => iSup_le fun b => le_iSup_of_le (b + e) (by simp)

omit h in
theorem cond_le_sat : cond ℓ C ≤ sat ℓ C := fun m n => le_iSup_of_le (0 : ℝ) (by simp)

theorem sat_map {a : Matrix κ μ (RealShiftAlgebra R)} {C'} (ha : Plain a C C') (m n : Rows R κ) :
    sat ℓ C' (m.map a.vecMulLinear) (n.map a.vecMulLinear) ≤ sat ℓ C m n :=
  iSup_mono fun b => by simpa using h.cond_map ha (up b m) (up b n)

theorem len_up_sup {a b : ℝ} (l : a ≤ b) : len ℓ C (up a m ⊔ up b m) = len ℓ C (up b m) :=
  have := h.isOrder
  (h.len_mono ((up_le_up l).sup .rfl)).antisymm (h.len_mono RowsInSpan.rfl.inr)

theorem sat_rank (f : Matrix ι κ R) (e : ℝ) (he : 0 ≤ e) :
    sat ℓ C (up e (rows f)) (rows f) = .ofReal (e * ρ f C) := by
  obtain rfl | pos := he.eq_or_lt
  · simpa using (h.gauge_sat C).zero .rfl
  have := h.isOrder
  have mono := h.monotone_cond (C := C) (up e (rows f)) (rows f)
  refine tendsto_nhds_unique (tendsto_atTop_iSup mono) ?_
  simp only [cond, up_up, h.len_up_sup (le_add_of_nonneg_right he)] at mono ⊢
  refine ENNReal.tendsto_ofReal (tendsto_increment (φ := fun b => len ℓ C (up b (rows f))) pos
    (fun a b l => ?_) (by simpa only [up_rows, h.len_of] using h.slope f C))
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (h.len_mono (up_le_up (by linarith))))).1 (mono l)

theorem sat_eq_cond {f : Matrix ι κ R} (hf : ∀ b, 0 ≤ b → len ℓ C (up b (rows f)) = b * ρ f C)
    (l : RowsInSpan O (rows f) n) (d : Dom m (rows f)) (d' : Dom n (rows f)) : sat ℓ C m n = cond ℓ C m n := by
  have := h.isOrder
  obtain ⟨e, e1, e2, e0⟩ := ((d.eventually O).and ((d'.eventually O).and (eventually_ge_atTop 0))).exists
  have G := h.gauge_sat C
  have G' := h.gauge_cond C
  have := (G.count (n := rows f) G' cond_le_sat e2 (by
    have h0 := hf 0 le_rfl
    have h1 := h.len_up_sup (C := C) (m := rows f) e0
    rw [up_zero] at h0 h1
    simp [h.sat_rank f e e0, cond, h0, h1, hf e e0]) (by simp [cond])).2
  refine (G.count G' cond_le_sat e1 ?_ (by simp [cond])).1
  exact (G.mono .rfl (l.sup .rfl)).trans (this.le.trans (G'.mono .rfl RowsInSpan.rfl.inr))

theorem len_null_sup (z : len ℓ C n = 0) (m : Rows R κ) : len ℓ C (n ⊔ m) = len ℓ C m := by
  have := h.len_submod (C := C) n m ⊥
  have h0 : 0 ≤ len ℓ C ⊥ := h.len_nonneg _
  simp only [sup_bot_eq] at this
  linarith [h.len_mono (C := C) (RowsInSpan.rfl.inr : RowsInSpan O m (n ⊔ m))]

theorem sat_one (m : Rows R κ) : (sat ℓ C m 1).toReal = len ℓ C m := by
  classical
  have st b (hb : 0 ≤ b) : len ℓ C (up b (rows (1 : Matrix κ κ R))) = b * ρ (1 : Matrix κ κ R) C := by
    rw [up_rows, h.len_of, ← h.steep C b hb]; congr 1
    funext i k; by_cases e : i = k <;> simp [e, sh]
  have z : len ℓ C 1 = 0 := by simpa using st 0 le_rfl
  rw [h.sat_eq_cond st (by simp) (by simp [dom_one]) (by simp), cond, h.len_null_sup z, z, sub_zero]
  exact ENNReal.toReal_ofReal (h.len_nonneg _)

end IsLength
end GaussianFoundations.Cube
