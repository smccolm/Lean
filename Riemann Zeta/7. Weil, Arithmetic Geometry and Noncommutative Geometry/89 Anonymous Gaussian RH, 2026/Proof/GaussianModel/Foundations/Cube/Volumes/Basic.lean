-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Volumes.Defs

noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix GaussianFoundations.Cost

variable {K A s : Type} [Field K] [Ring A] [DecidableEq s]

@[simp] theorem term_mul (a b : A) (γ δ : Gam s) (e f : ℝ) :
    term a γ e * term b δ f = term (a * b) (γ * δ) (e + f) := by simp [term]

@[simp] theorem term_one : (term 1 1 0 : Lam A s) = 1 := rfl
@[simp] theorem shift_zero : shift A s 0 = 1 := rfl
theorem shift_add (e f : ℝ) : shift A s (e + f) = shift A s e * shift A s f := by simp [shift]
@[simp] theorem shift_mul_term (a : A) (γ : Gam s) (e f : ℝ) :
    shift A s e * term a γ f = term a γ (e + f) := by simp [shift]
@[simp] theorem loc_one : (loc 1 1 : Gam s) = 1 := rfl
theorem loc_inv (g h : Equiv.Perm (s → Bool)) : (loc g h)⁻¹ = loc g⁻¹ h⁻¹ := rfl
@[simp] theorem swap_empty : swap (∅ : Finset s) = 1 := rfl

theorem swap_mul (Z Z' : Finset s) : swap Z * swap Z' = swap (symmDiff Z Z') := by
  have e (Z : Finset s) (x) : swapPerm Z x =
    (fun i => if i ∈ Z then x.2 i else x.1 i, fun i => if i ∈ Z then x.1 i else x.2 i) := rfl
  ext x i <;> by_cases h : i ∈ Z <;> by_cases h' : i ∈ Z' <;>
    simp [Cost.swap, e, Finset.mem_symmDiff, h, h']

@[elab_as_elim] theorem induction {p : Lam A s → Prop} (x : Lam A s) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (term : ∀ a γ e, p (term a γ e)) : p x :=
  MonoidAlgebra.induction_linear x zero add fun m a => term a m.1 m.2.toAdd

theorem shift_comm (e : ℝ) (x : Lam A s) : x * shift A s e = shift A s e * x := by
  induction x using induction <;> simp_all [add_mul, mul_add, shift, add_comm]

/-- Construction for volumes used in `Cube.CubeVolumes.Between.magnusAuxiliaryRingMap`, `Cube.CubeVolumes.magnification_term`. -/
def magnusAuxiliaryRingMap (t : ℝ) : Lam A s →+* Lam A s :=
  MonoidAlgebra.mapDomainRingHom A ((MonoidHom.id _).prodMap (AddMonoidHom.mulLeft t).toMultiplicative)

@[simp] theorem magnification_term (t : ℝ) (a : A) (γ : Gam s) (e : ℝ) : magnusAuxiliaryRingMap t (term a γ e) = term a γ (t * e) := by
  simp [magnusAuxiliaryRingMap, term]

@[simp] theorem magnification_shift (t e : ℝ) : magnusAuxiliaryRingMap t (shift A s e) = shift A s (t * e) := magnification_term ..

@[simp] theorem mergeRow_map_magnification (t a : ℝ) (Z : Finset s) :
    (mergeRow A Z a).map (magnusAuxiliaryRingMap t) = mergeRow A Z (t * a) :=
  Matrix.ext fun _ b => by cases b <;> simp [mergeRow]

variable {Φ : Coeffs K A} {v : AbsoluteValue K ℝ} {ε : ℝ}

theorem small_mono {a : A} {b b' : ℝ} (h : Φ.Small v a b) (hb : b ≤ b') : Φ.Small v a b' :=
  fun c hc => h c (hb.trans_lt hc)

theorem small_one {b : ℝ} (hb : 0 ≤ b) : Φ.Small v 1 b := fun c hc => by
  filter_upwards [Φ.val_one] with n h i j
  refine le_trans ?_ (Real.one_le_exp (mul_nonneg (hb.trans hc.le) (Nat.cast_nonneg _)))
  rw [h, one_apply]; split_ifs <;> simp

theorem small_zero (a : A) {b : ℝ} (hb : 0 ≤ b) : Φ.Small (zero K) a b := fun c hc =>
  .of_forall fun n i j => by
    refine le_trans ?_ (Real.one_le_exp (mul_nonneg (hb.trans hc.le) (Nat.cast_nonneg _)))
    by_cases h : Φ.val a n i j = 0 <;> simp [Cost.zero, h]

theorem bounded_zero (Φ : Coeffs K A) : Φ.Bounded (zero K) := fun a => ⟨0, small_zero a le_rfl⟩

theorem small_zero_mul {a : A} {b t : ℝ} (h : Φ.Small (zero K) a b) (ht : 0 ≤ t) :
    Φ.Small (zero K) a (t * b) := by
  rcases le_or_gt 0 b with hb | hb
  · exact small_zero a (by positivity)
  intro c _
  filter_upwards [h (b / 2) (by linarith), Φ.tendsto.eventually_gt_atTop 0] with n h hn i j
  by_cases e : Φ.val a n i j = 0
  · simp [e, Real.exp_nonneg]
  have h1 : 0 ≤ b / 2 * Φ.N n := by simpa [Cost.zero, e] using h i j
  have : (0 : ℝ) < Φ.N n := by positivity
  nlinarith

/-- Conditions for volumes with fields including `le`, `gate`, `loc`, `shift`. See `Cube.CubeVolumes.orders`. -/
structure Orders (O O' : Subring (Lam A s)) : Prop where
  le : O' ≤ O
  gate (γ : Gam s) : term 1 γ 0 ∈ O
  loc (g h) : term 1 (loc g h) 0 ∈ O'
  shift {e : ℝ} : 0 ≤ e → shift A s e ∈ O'
  bounded {x} : x ∈ locals A s → ∀ᶠ e in atTop, Cost.shift A s e * x ∈ O'

theorem orders (hv : Φ.Bounded v) (hε : 0 < ε) : Orders (Φ.int s v ε) (Φ.intLoc s v ε) where
  le := Subring.closure_mono fun _ ⟨a, _, _, e, h⟩ => ⟨a, _, e, h⟩
  gate γ := Subring.subset_closure ⟨1, γ, 0, small_one (by simp), rfl⟩
  loc g h := Subring.subset_closure ⟨1, g, h, 0, small_one (by simp), rfl⟩
  shift {e} he := Subring.subset_closure ⟨1, 1, 1, e, small_one (by positivity), rfl⟩
  bounded {x} hx := by
    have key (a g h f) : ∀ᶠ e in atTop, shift A s e * term a (loc g h) f ∈ Φ.intLoc s v ε := by
      obtain ⟨b, hb⟩ := hv a
      filter_upwards [eventually_ge_atTop (b * ε - f)] with e he
      exact Subring.subset_closure ⟨a, g, h, e + f,
        small_mono hb ((le_div_iff₀ hε).2 (by linarith)), by simp⟩
    induction hx using Subring.closure_induction with
    | mem x h => obtain ⟨a, g, h, f, rfl⟩ := h; exact key ..
    | zero => simp
    | one => exact key 1 1 1 0
    | add x y _ _ h h' => filter_upwards [h, h'] with e h h'; rw [mul_add]; exact add_mem h h'
    | neg x _ h => simpa using h
    | mul x y _ _ h h' =>
      obtain ⟨f, hf⟩ := h'.exists
      filter_upwards [(tendsto_atTop_add_const_right _ (-f) tendsto_id).eventually h] with e he
      have := mul_mem he hf
      rwa [← mul_assoc, shift_comm, ← mul_assoc, ← shift_add, id, add_add_neg_cancel'_right, mul_assoc] at this

theorem magnification_mem_int {t ε' : ℝ} (h : ∀ a e, Φ.Small v a (e / ε) → Φ.Small v a (t * e / ε'))
    {x : Lam A s} (hx : x ∈ Φ.int s v ε) : magnusAuxiliaryRingMap t x ∈ Φ.int s v ε' :=
  (Subring.closure_le (t := (Φ.int s v ε').comap (magnusAuxiliaryRingMap t))).2 (by
    rintro _ ⟨a, γ, e, ha, rfl⟩; exact Subring.subset_closure (R := Lam A s) ⟨a, γ, _, h a e ha, by simp⟩) hx

theorem magnification_mem_intLoc {t ε' : ℝ} (h : ∀ a e, Φ.Small v a (e / ε) → Φ.Small v a (t * e / ε'))
    {x : Lam A s} (hx : x ∈ Φ.intLoc s v ε) : magnusAuxiliaryRingMap t x ∈ Φ.intLoc s v ε' :=
  (Subring.closure_le (t := (Φ.intLoc s v ε').comap (magnusAuxiliaryRingMap t))).2 (by
    rintro _ ⟨a, g, g', e, ha, rfl⟩
    exact Subring.subset_closure (R := Lam A s) ⟨a, g, g', _, h a e ha, by simp⟩) hx

variable (Φ s v) in
/-- Construction for volumes used in `Cube.CubeVolumes.short_sized`, `Cube.CubeVolumes.eventually_sized`. -/
def sized (b : ℝ) : AddSubgroup (Lam A s) :=
  AddSubgroup.closure {x | ∃ a γ e, Φ.Small v a b ∧ x = term a γ e}

theorem magnification_mem_sized (t : ℝ) {b : ℝ} {x : Lam A s} (hx : x ∈ sized s Φ v b) : magnusAuxiliaryRingMap t x ∈ sized s Φ v b := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h => obtain ⟨a, γ, e, h, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨a, γ, t * e, h, by simp⟩
  | zero => simp
  | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
  | neg x _ h => simpa using h

theorem eventually_sized (hv : Φ.Bounded v) (x : Lam A s) : ∀ᶠ b in atTop, x ∈ sized s Φ v b := by
  induction x using induction with
  | zero => simp
  | add x y h h' => filter_upwards [h, h'] with b using add_mem
  | term a γ e =>
    obtain ⟨b, hb⟩ := hv a
    filter_upwards [eventually_ge_atTop b] with c h
    exact AddSubgroup.subset_closure ⟨a, γ, e, small_mono hb h, rfl⟩

theorem short_sized {x : Lam A s} (hx : x ∈ shorts A s) : x ∈ sized s Φ v 0 := by
  refine AddSubgroup.closure_mono (fun y hy => ?_) (Subring.mem_closure_iff.1 hx)
  obtain ⟨γ, e, h⟩ : ∃ γ e, y = term 1 γ e := by
    induction hy using Submonoid.closure_induction with
    | mem y h => exact h
    | one => exact ⟨1, 0, rfl⟩
    | mul y z _ _ h h' => obtain ⟨γ, e, rfl⟩ := h; obtain ⟨δ, f, rfl⟩ := h'; exact ⟨γ * δ, e + f, by simp⟩
  exact ⟨1, γ, e, small_one le_rfl, h⟩

variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

omit [Fintype ι] in
theorem full_iff [DecidableEq ι] {m : Matrix ι κ (Lam A s)} :
    Full m ↔ ∃ a : Matrix κ ι (Lam A s), (∀ k i, a k i ∈ locals A s) ∧ m * a = 1 :=
  exists_congr fun a => and_congr_right fun _ => ⟨fun ⟨h, h'⟩ => Matrix.ext fun i j => by
    by_cases e : i = j <;> simp [e, h, h', one_apply], fun h => by simp +contextual [h]⟩

theorem full_one : Full (1 : Matrix Unit Unit (Lam A s)) := full_iff.2 ⟨1, by simp, by simp⟩

omit [Fintype ι] [Fintype ι'] in
theorem full_add {m : Matrix ι κ (Lam A s)} {m' : Matrix ι' κ' (Lam A s)} (h : Full m) (h' : Full m') :
    Full (fromBlocks m 0 0 m') := by
  classical
  obtain ⟨a, ha, e⟩ := full_iff.1 h
  obtain ⟨a', ha', e'⟩ := full_iff.1 h'
  exact full_iff.2 ⟨fromBlocks a 0 0 a', by simp [ha, ha'], by simp [fromBlocks_multiply, e, e']⟩

omit [Fintype ι] in
theorem full_sum [DecidableEq ι'] {m : ι' → Matrix ι κ (Lam A s)} (h : ∀ i, Full (m i)) :
    Full (blockDiagonal m) := by
  classical
  choose a ha e using fun i => full_iff.1 (h i)
  refine full_iff.2 ⟨blockDiagonal a, fun k i => ?_, ?_⟩
  · rw [blockDiagonal_apply]; split_ifs <;> simp [ha]
  · simp only [← blockDiagonal_mul, e]; exact blockDiagonal_one

theorem full_mergeRow (Z : Finset s) (a : ℝ) : Full (mergeRow A Z a) :=
  ⟨.of fun b _ => if b then 0 else 1, by simp, by simp [Matrix.mul_apply, mergeRow], by simp⟩

variable [Fintype s]

instance : Fintype (Gam s) := Fintype.ofFinite _

variable (A s) in
/-- Construction for volumes used in `Cube.CubeVolumes.allGates_le`, `Cube.CubeVolumes.IsRank.bounds`. -/
def allGates : Matrix Unit (Gam s) (Lam A s) := .of fun _ γ => term 1 γ 0

theorem exists_sum (x : Lam A s) :
    ∃ a : Gam s → Lam A s, (∀ γ, a γ ∈ locals A s) ∧ ∑ γ, term 1 γ 0 * a γ = x := by
  classical
  induction x using induction with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y h h' =>
    obtain ⟨a, ha, rfl⟩ := h; obtain ⟨b, hb, rfl⟩ := h'
    exact ⟨a + b, fun γ => add_mem (ha γ) (hb γ), by simp [mul_add, Finset.sum_add_distrib]⟩
  | term a γ e =>
    refine ⟨fun δ => if δ = γ then term a 1 e else 0, fun δ => ?_, by simp⟩
    dsimp; split_ifs
    exacts [Subring.subset_closure ⟨a, 1, 1, e, rfl⟩, zero_mem _]

/-- Conditions for volumes with fields `lower`, `upper`. See `Cube.CubeVolumes.Orders.between`. -/
structure Between [DecidableEq ι] (O : Subring (Lam A s)) (e : ℝ) (m : Matrix ι κ (Lam A s)) : Prop where
  lower : ∃ a : Matrix κ ι (Lam A s), (∀ k i, a k i ∈ O) ∧ m * a = diagonal fun _ => shift A s e
  upper : ∃ a : Matrix (Gam s × ι) κ (Lam A s), (∀ k i, a k i ∈ O) ∧
    ∀ i k, ∑ γ, term 1 γ (-e) * a (γ, i) k = m i k

theorem Orders.between [DecidableEq ι] {O O' : Subring (Lam A s)} (H : Orders O O')
    {m : Matrix ι κ (Lam A s)} (h : Full m) : ∃ e, Between O' e m := by
  obtain ⟨a, ha, h⟩ := full_iff.1 h
  choose b hb hm using fun i k => exists_sum (m i k)
  have h1 : ∀ᶠ e in atTop, ∀ k i, Cost.shift A s e * a k i ∈ O' := by
    simp only [eventually_all]; exact fun k i => H.bounded (ha k i)
  have h2 : ∀ᶠ e in atTop, ∀ i k γ, Cost.shift A s e * b i k γ ∈ O' := by
    simp only [eventually_all]; exact fun i k γ => H.bounded (hb i k γ)
  obtain ⟨e, h1, h2⟩ := (h1.and h2).exists
  refine ⟨e, ⟨a * diagonal fun _ : ι => Cost.shift A s e, by simpa [shift_comm] using h1,
    by rw [← Matrix.mul_assoc, h, Matrix.one_mul]⟩,
    .of fun p k => Cost.shift A s e * b p.2 k p.1, fun _ _ => h2 .., fun i k => ?_⟩
  simp [← mul_assoc, Cost.shift, hm]

omit [Fintype ι] in
theorem Between.magnusAuxiliaryRingMap [DecidableEq ι] {O O' : Subring (Lam A s)} {e t : ℝ} {m : Matrix ι κ (Lam A s)}
    (h : Between O e m) (hO : ∀ x ∈ O, magnusAuxiliaryRingMap t x ∈ O') : Between O' (t * e) (m.map (magnusAuxiliaryRingMap t)) := by
  obtain ⟨⟨a, ha, h⟩, b, hb, h'⟩ := h
  exact ⟨⟨a.map (CubeVolumes.magnusAuxiliaryRingMap t), fun _ _ => hO _ (ha ..), by rw [← Matrix.map_mul, h]; simp⟩,
    b.map (CubeVolumes.magnusAuxiliaryRingMap t), fun _ _ => hO _ (hb ..), fun i k => by simp [← h']⟩

end GaussianFoundations.Cube.CubeVolumes
