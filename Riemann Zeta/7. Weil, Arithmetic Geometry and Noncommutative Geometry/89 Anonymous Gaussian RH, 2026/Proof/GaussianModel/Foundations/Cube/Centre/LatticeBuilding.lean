-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Topology Set

theorem convex_of_increments {φ : ℝ → ℝ} (hm : Monotone φ) (h : ∀ a b e, a ≤ b → 0 ≤ e → φ (a + e) - φ a ≤ φ (b + e) - φ b) :
    ConvexOn ℝ univ φ := by
  refine convexOn_of_slope_mono_adjacent convex_univ fun {x y z} _ _ hx hz => ?_
  have lo (e : ℝ) (he : 0 ≤ e) (n : ℕ) : φ y - φ (y - n * e) ≤ n * (φ (y + e) - φ y) ∧ n * (φ (y + e) - φ y) ≤ φ (y + n * e) - φ y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := h (y - (n + 1) * e) y e (sub_le_self _ (by positivity)) he
      have h2 := h y (y + n * e) e (le_add_of_nonneg_right (by positivity)) he
      push_cast; ring_nf at *; constructor <;> linarith
  rw [← sub_pos] at hx hz; rw [div_le_iff₀ hx]
  refine ge_of_tendsto (x := atTop) (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (φ z - φ y)).const_add ((φ z - φ y) / (z - y) * (y - x))) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : 0 < (z - y) / n := by positivity
  have h2 := (lo _ he.le n).2
  rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel, ← le_div_iff₀' (by positivity)] at h2
  have h0 := sub_nonneg.2 (hm (le_add_of_nonneg_right he.le : y ≤ _))
  calc φ y - φ x ≤ φ y - φ (y - ⌈(y - x) / ((z - y) / n)⌉₊ * ((z - y) / n)) :=
        sub_le_sub_left (hm (by linarith [(div_le_iff₀ he).1 (Nat.le_ceil ((y - x) / ((z - y) / n)))])) _
    _ ≤ _ := (lo _ he.le _).1
    _ ≤ ((y - x) / ((z - y) / n) + 1) * ((φ z - φ y) / n) := by gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
    _ = _ := by field_simp

/-- Structure for lattice building with fields including `vl`, `tw`, `volume_mono₂`, `volume_modular`. See `Cube.Space.tw_le`. -/
class Building (α : Type*) [Lattice α] where
  vl : α → ℝ
  tw : ℝ → α → α
  volume_mono₂ {X Y} : X ≤ Y → vl X ≤ vl Y
  volume_modular (X Y) : vl (X ⊔ Y) + vl (X ⊓ Y) = vl X + vl Y
  volume_twist₂ (a X) : vl (tw a X) = vl X - a
  tw_zero (X) : tw 0 X = X
  tw_tw (a b X) : tw a (tw b X) = tw (a + b) X
  tw_mono {a b X Y} : b ≤ a → X ≤ Y → tw a X ≤ tw b Y

export Building (vl tw volume_mono₂ volume_modular volume_twist₂ tw_zero tw_tw tw_mono)
/-- Real volume of a lattice point, exported from `Building.vl`. -/
add_decl_doc vl
/-- Twist of a lattice point by a real parameter, exported from `Building.tw`. -/
add_decl_doc tw
attribute [simp] volume_twist₂ tw_zero tw_tw

variable {α : Type*} [Lattice α] [Building α] {X Y Z X' Y' : α} {a b : ℝ}

/-- Construction for lattice building in terms of `Cube.Space.Building`, `Cube.Space.Building.tw`. -/
def twIso (a : ℝ) : α ≃o α :=
  Equiv.toOrderIso ⟨tw a, tw (-a), fun _ => by simp, fun _ => by simp⟩ (fun _ _ => tw_mono le_rfl) fun _ _ => tw_mono le_rfl

theorem tw_sup (a : ℝ) (X Y : α) : tw a (X ⊔ Y) = tw a X ⊔ tw a Y := (twIso a).map_sup X Y
theorem tw_inf (a : ℝ) (X Y : α) : tw a (X ⊓ Y) = tw a X ⊓ tw a Y := (twIso a).map_inf X Y
theorem tw_anti (X : α) (h : b ≤ a) : tw a X ≤ tw b X := tw_mono h le_rfl
theorem tw_le (X : α) (h : 0 ≤ a) : tw a X ≤ X := by simpa using tw_anti X h
theorem le_tw (X : α) (h : a ≤ 0) : X ≤ tw a X := by simpa using tw_anti X h
theorem latticeVolume_add_le_of_le_sup_inf (X Y : α) (h : X' ≤ X ⊔ Y) (h' : Y' ≤ X ⊓ Y) : vl X' + vl Y' ≤ vl X + vl Y := by
  linarith [volume_mono₂ h, volume_mono₂ h', volume_modular X Y]

/-- `vl (X ⊔ Y) - vl Y`, as used in `Cube.Space.ex_eq`, `Cube.Space.ex_tw`. -/
def ex (X Y : α) : ℝ := vl (X ⊔ Y) - vl Y

/-- `ex X Y + ex Y X`, as used in `Cube.Space.gap_nonneg`, `Cube.Space.abs_vl_sub_le_gap`. -/
def gap (X Y : α) : ℝ := ex X Y + ex Y X

theorem ex_eq (X Y : α) : ex X Y = vl X - vl (X ⊓ Y) := by unfold ex; linarith [volume_modular X Y]
theorem ex_swap (X Y : α) : ex Y X = ex X Y + vl Y - vl X := by simp [ex, sup_comm]
theorem ex_nonneg (X Y : α) : 0 ≤ ex X Y := sub_nonneg.2 (volume_mono₂ le_sup_right)
theorem ex_of_le (h : X ≤ Y) : ex X Y = 0 := by simp [ex, h]
theorem gap_nonneg (X Y : α) : 0 ≤ gap X Y := add_nonneg (ex_nonneg ..) (ex_nonneg ..)
@[simp] theorem ex_tw (a : ℝ) (X Y : α) : ex (tw a X) (tw a Y) = ex X Y := by simp [ex, ← tw_sup]
theorem ex_tw_right (a : ℝ) (X Y : α) : ex X (tw a Y) = ex (tw (-a) X) Y := by rw [← ex_tw (-a)]; simp

theorem ex_triangle (X Y Z : α) : ex X Z ≤ ex X Y + ex Y Z := by
  unfold ex; linarith [latticeVolume_add_le_of_le_sup_inf (X ⊔ Y) (Y ⊔ Z) (X' := X ⊔ Z) (Y' := Y) (by order) (by order)]

theorem ex_mono (h : X ≤ X') (h' : Y' ≤ Y) : ex X Y ≤ ex X' Y' := by
  linarith [ex_triangle X X' Y, ex_triangle X' Y' Y, ex_of_le h, ex_of_le h']

theorem ex_sup (X Y X' Y' : α) : ex (X ⊔ Y) (X' ⊔ Y') ≤ ex X X' + ex Y Y' := by
  unfold ex
  linarith [latticeVolume_add_le_of_le_sup_inf (X ⊔ X') (X' ⊔ Y') (X' := X ⊔ X' ⊔ Y') (Y' := X') (by order) (by order),
    latticeVolume_add_le_of_le_sup_inf (X ⊔ X' ⊔ Y') (Y ⊔ Y') (X' := X ⊔ Y ⊔ (X' ⊔ Y')) (Y' := Y') (by order) (by order)]

theorem ex_inf (X Y X' Y' : α) : ex (X ⊓ Y) (X' ⊓ Y') ≤ ex X X' + ex Y Y' := by
  have h1 := ex_mono (inf_le_left : X ⊓ Y ≤ X) (le_refl X')
  have h2 := ex_mono (by order : X ⊓ Y ⊓ X' ≤ Y) (le_refl Y')
  simp only [ex_eq, ← inf_assoc] at *; linarith

theorem abs_vl_sub_le_gap (X Y : α) : |vl X - vl Y| ≤ gap X Y := by
  rw [abs_le, gap]; constructor <;> linarith [ex_swap X Y, ex_nonneg X Y, ex_nonneg Y X]

theorem convex_ex (X M : α) : ConvexOn ℝ univ fun b => ex (tw (-b) X) M := by
  refine convex_of_increments (fun a b h => ex_mono (tw_anti _ (by linarith)) le_rfl) fun a b e h he => ?_
  have h1 := tw_le M he; have h2 := tw_anti X (neg_le_neg h)
  have k c : ex (tw (-(c + e)) X) M = ex (tw (-c) X) (tw e M) := by rw [ex_tw_right]; simp
  rw [k, k]; unfold ex
  linarith [latticeVolume_add_le_of_le_sup_inf (tw (-b) X ⊔ tw e M) (tw (-a) X ⊔ M) (X' := tw (-b) X ⊔ M) (Y' := tw (-a) X ⊔ tw e M) (by order) (by order)]

@[fun_prop] theorem continuous_ex (X M : α) {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun a => ex (tw (f a) X) M := by
  simpa [Function.comp_def] using (continuousOn_univ.1 ((convex_ex X M).continuousOn isOpen_univ)).comp hf.neg

/-- `∀ a, ex (tw a A) M + ex (tw a M) B ≤ ex (tw (2 * a) A) B`, as used in `Cube.Space.exists_mid`, `Cube.Space.View.cube`. -/
def IsMid (A B M : α) : Prop := ∀ a, ex (tw a A) M + ex (tw a M) B ≤ ex (tw (2 * a) A) B

theorem ex_two_le (A B M : α) (a : ℝ) : ex (tw (2 * a) A) B ≤ ex (tw a A) M + ex (tw a M) B := by
  rw [two_mul, ← tw_tw, ← ex_tw a _ M]; exact ex_triangle ..

theorem mid_defect (A B M : α) (a : ℝ) : ex (tw a A) M + ex (tw a M) B - ex (tw (2 * a) A) B =
    vl M + vl (tw a A ⊓ tw (-a) B) - vl (tw a A ⊓ M) - vl (tw (-a) B ⊓ M) := by
  rw [two_mul, ← tw_tw, ← ex_tw (-a) _ B, ← ex_tw (-a) _ B]; simp [ex_eq, inf_comm M]; ring

/-- Construction for lattice building used in `Cube.Space.mid_le`, `Cube.Space.ex_mid`. -/
def mid (A B : α) : ℕ → α
  | 0 => A ⊓ B
  | n + 1 => mid A B n ⊔ tw (Denumerable.ofNat ℚ n) A ⊓ tw (-Denumerable.ofNat ℚ n) B

theorem mid_mono (A B : α) : Monotone (mid A B) := monotone_nat_of_le_succ fun _ => le_sup_left

theorem mid_le {A B : α} {n : ℕ} (h : ∀ c, tw c A ⊓ tw (-c) B ≤ mid A B n → tw c A ⊓ tw (-c) B ≤ X) : mid A B n ≤ X := by
  induction n with
  | zero => simpa [mid] using h 0
  | succ n ih => exact sup_le (ih fun c l => h c (l.trans le_sup_left)) (h _ le_sup_right)

theorem mid_split (A B : α) (n : ℕ) (a : ℝ) : mid A B n ≤ tw a A ⊓ mid A B n ⊔ tw (-a) B ⊓ mid A B n :=
  mid_le fun c l => (le_total a c).elim (fun h => le_sup_of_le_left (le_inf (inf_le_left.trans (tw_anti A h)) l))
    fun h => le_sup_of_le_right (le_inf (inf_le_right.trans (tw_anti B (neg_le_neg h))) l)

theorem ex_mid (A B A' B' : α) (n : ℕ) : ex (mid A B n) (mid A' B' n) ≤ (n + 1) * ex A A' + (n + 1) * ex B B' := by
  induction n with
  | zero => simpa [mid] using ex_inf ..
  | succ n ih => refine (ex_sup ..).trans ((add_le_add ih (ex_inf ..)).trans ?_); simp; linarith

/-- `.of atTop`, as used in `Cube.Space.𝒩_le`, `Cube.Space.tendsto_ex`. -/
def 𝒩 : Ultrafilter ℕ := .of atTop

theorem 𝒩_le : (𝒩 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

/-- Predicate for lattice building used in `Cube.Space.Lim.cauchy`, `Cube.Space.exists_mid`. -/
def Vanishes (G : ℕ → ℕ → ℝ) : Prop := Tendsto (fun p : ℕ × ℕ => G p.1 p.2) ((𝒩 : Filter ℕ).curry 𝒩) (𝓝 0)

theorem Vanishes.add {G H : ℕ → ℕ → ℝ} (h : Vanishes G) (h' : Vanishes H) : Vanishes fun n m => G n m + H n m := by
  simpa [Vanishes] using Tendsto.add h h'

theorem Vanishes.of_le {G H : ℕ → ℕ → ℝ} (h : Vanishes G) (h0 : ∀ n m, 0 ≤ H n m) (l : ∀ n m, H n m ≤ G n m) : Vanishes H :=
  squeeze_zero (fun _ => h0 _ _) (fun _ => l _ _) h

theorem Vanishes.small {G : ℕ → ℕ → ℝ} (h : Vanishes G) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in 𝒩, ∀ᶠ m in 𝒩, G n m < δ :=
  eventually_curry_iff.1 (Tendsto.eventually_lt_const hδ h)

theorem tendsto_ultra {I : Type*} {U : Ultrafilter I} {f : I → ℝ} (a b : ℝ) (h : ∀ᶠ i in U, f i ∈ Icc a b) :
    Tendsto f U (𝓝 (limUnder U f)) :=
  tendsto_nhds_limUnder <| (isCompact_Icc.ultrafilter_le_nhds (U.map f) (le_principal_iff.2 h)).imp fun _ h => h.2

theorem Vanishes.tendsto {G : ℕ → ℕ → ℝ} (h : Vanishes G) {f : ℕ → ℝ} (l : ∀ n m, |f n - f m| ≤ G n m) :
    Tendsto f 𝒩 (𝓝 (limUnder 𝒩 f)) := by
  obtain ⟨n, hn⟩ := (h.small one_pos).exists
  exact tendsto_ultra (f n - 1) (f n + 1) (hn.mono fun m h => by constructor <;> linarith [abs_le.1 (l n m)])

/-- Conditions for lattice building with fields `out`. See `Cube.Space.IsCau.op`. -/
structure IsCau (X : ℕ → α) : Prop where
  out : Vanishes fun n m => gap (X n) (X m)

theorem IsCau.op {f : α → α → α} (l : ∀ X Y X' Y', ex (f X Y) (f X' Y') ≤ ex X X' + ex Y Y') {X Y : ℕ → α} (h : IsCau X) (h' : IsCau Y) :
    IsCau fun n => f (X n) (Y n) := by
  constructor
  refine (h.out.add h'.out).of_le (fun n m => gap_nonneg _ _) fun n m => ?_
  unfold gap; linarith [l (X n) (Y n) (X m) (Y m), l (X m) (Y m) (X n) (Y n)]

variable (α) in
/-- Construction for lattice building used in `Cube.Space.Lim.cauchy`, `Cube.Space.tendsto_ex`. -/
def Lim : Sublattice (ℕ → α) := ⟨{X | IsCau X}, fun _ h _ h' => IsCau.op ex_sup h h', fun _ h _ h' => IsCau.op ex_inf h h'⟩

theorem Lim.cauchy (X : Lim α) : Vanishes fun n m => gap (X.1 n) (X.1 m) := IsCau.out X.2

private theorem tendsto_aux (X : Lim α) : Tendsto (fun n => vl (X.1 n)) 𝒩 (𝓝 (limUnder 𝒩 fun n => vl (X.1 n))) :=
  (Lim.cauchy X).tendsto fun _ _ => abs_vl_sub_le_gap ..

instance : Building (Lim α) where
  vl X := limUnder 𝒩 fun n => vl (X.1 n)
  tw a X := ⟨fun n => tw a (X.1 n), IsCau.mk (by simpa [gap] using Lim.cauchy X)⟩
  volume_mono₂ {X Y} h := le_of_tendsto_of_tendsto' (tendsto_aux X) (tendsto_aux Y) fun n => volume_mono₂ (h n)
  volume_modular X Y := tendsto_nhds_unique (((tendsto_aux (X ⊔ Y)).add (tendsto_aux (X ⊓ Y))).congr fun _ => volume_modular ..)
    ((tendsto_aux X).add (tendsto_aux Y))
  volume_twist₂ a X := by simpa using ((tendsto_aux X).sub_const a).limUnder_eq
  tw_zero _ := by simp
  tw_tw _ _ _ := by simp
  tw_mono h l n := tw_mono h (l n)

@[simp] theorem Lim.tw_apply (a : ℝ) (X : Lim α) (n : ℕ) : (tw a X).1 n = tw a (X.1 n) := rfl
theorem tendsto_volume₂ (X : Lim α) : Tendsto (fun n => vl (X.1 n)) 𝒩 (𝓝 (vl X)) := tendsto_aux X
theorem tendsto_ex (X Y : Lim α) : Tendsto (fun n => ex (X.1 n) (Y.1 n)) 𝒩 (𝓝 (ex X Y)) := (tendsto_volume₂ (X ⊔ Y)).sub (tendsto_volume₂ Y)

theorem exists_mid (A B : Lim α) (hA : Vanishes fun n m => (n + 1) * ex (A.1 n) (A.1 m))
    (hB : Vanishes fun n m => (n + 1) * ex (B.1 n) (B.1 m)) : ∃ M : Lim α, IsMid A B M ∧ ∀ n, M.1 n = mid (A.1 n) (B.1 n) n := by
  let M n := mid (A.1 n) (B.1 n) n
  have h1 : Vanishes fun n m => ex (M n) (M m) := by
    refine squeeze_zero' (.of_forall fun _ => ex_nonneg ..) (eventually_curry_iff.2 (.of_forall fun n => ?_)) (hA.add hB)
    filter_upwards [𝒩_le (eventually_ge_atTop n)] with m h using (ex_mono le_rfl (mid_mono _ _ h)).trans (ex_mid ..)
  have h2 : Tendsto (fun n => vl (M n)) 𝒩 _ := tendsto_ultra (vl (A ⊓ B) - 1) (vl (A ⊔ B) + 1) <| by
    filter_upwards [(tendsto_volume₂ (A ⊓ B)).eventually_const_le (sub_one_lt _), (tendsto_volume₂ (A ⊔ B)).eventually_le_const (lt_add_one _)] with n h h'
    refine ⟨h.trans (volume_mono₂ (mid_mono _ _ n.zero_le)), (volume_mono₂ ((mid_split _ _ n 0).trans ?_)).trans h'⟩
    exact sup_le_sup (by simp) (by simp)
  have h3 : Vanishes fun n m => gap (M n) (M m) := by
    have t1 : Tendsto Prod.fst ((𝒩 : Filter ℕ).curry (𝒩 : Filter ℕ)) 𝒩 := tendsto_fst.mono_left curry_le_prod
    have t2 : Tendsto Prod.snd ((𝒩 : Filter ℕ).curry (𝒩 : Filter ℕ)) 𝒩 := tendsto_snd.mono_left curry_le_prod
    refine h1.add ?_
    simpa [← ex_swap, Vanishes] using (Tendsto.add h1 (h2.comp t2)).sub (h2.comp t1)
  refine ⟨⟨M, IsCau.mk h3⟩, fun a => ?_, fun _ => rfl⟩
  refine Rat.denseRange_cast.induction_on a (isClosed_le (by fun_prop) (by fun_prop)) fun q => ?_
  refine le_of_tendsto_of_tendsto ((tendsto_ex ..).add (tendsto_ex ..)) (tendsto_ex ..) ?_
  obtain ⟨k, rfl⟩ : ∃ k, Denumerable.ofNat ℚ k = q := ⟨_, Denumerable.ofNat_encode q⟩
  filter_upwards [𝒩_le (eventually_ge_atTop (k + 1))] with n h
  have := le_sup_right.trans (mid_mono (A.1 n) (B.1 n) h)
  simp only [Lim.tw_apply]; rw [← sub_nonpos, mid_defect]
  linarith [latticeVolume_add_le_of_le_sup_inf _ _ (mid_split (A.1 n) (B.1 n) n (Denumerable.ofNat ℚ k)) (le_inf (le_inf inf_le_left this) (le_inf inf_le_right this))]

end GaussianFoundations.Cube.Space
