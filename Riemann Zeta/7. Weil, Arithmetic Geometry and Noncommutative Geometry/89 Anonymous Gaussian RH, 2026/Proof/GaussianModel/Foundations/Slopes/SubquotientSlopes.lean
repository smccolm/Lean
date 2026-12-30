-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.TwistedSlopes

noncomputable section
namespace GaussianFoundations
open Lin.Sub Topology MeasureTheory
open Filter (Tendsto atTop atBot)
variable {L : Lin} [Ranked L] [Degrees L] {ι κ μ α : Type} {β : Type*} [Finite ι] [Finite κ] [Finite μ] {X X' Y Y' Y'' : L.Sub ι}
  {Z Z' : L.Sub κ} {f : Mat ι κ} {a b v w C : ℝ}

/-- `(hn 0).h0 Y' Y`, as used in `le_h0`, `h0_le`. -/
def h0 (Y' Y : L.Sub ι) : ℝ → ℝ := (hn 0).h0 Y' Y
/-- `(hn 0).h1 Y' Y`, as used in `le_h1`, `h1_le`. -/
def h1 (Y' Y : L.Sub ι) : ℝ → ℝ := (hn 0).h1 Y' Y
/-- `(hn 0).step Y' Y a`, as used in `le_step`, `step_le`. -/
def step (Y' Y : L.Sub ι) (a : ℝ) : L.Sub ι := (hn 0).step Y' Y a
/-- `(hn 0).law Y' Y`, as used in `slopes_eq`, `slopes_Ici`. -/
def slopes (Y' Y : L.Sub ι) : Measure ℝ := (hn 0).law Y' Y

instance : IsFiniteMeasure (slopes Y' Y) := inferInstanceAs (IsFiniteMeasure (HarderNarasimhanLattice.law ..))

@[simp] theorem hn_zero_h0_eq_h0 : (hn 0).h0 Y' Y = h0 Y' Y := rfl
@[simp] theorem hn_zero_h1_eq_h1 : (hn 0).h1 Y' Y = h1 Y' Y := rfl
@[simp] theorem hn_zero_step_eq_step : (hn 0).step Y' Y = step Y' Y := rfl
@[simp] theorem hn_zero_law_eq_slopes : (hn 0).law Y' Y = slopes Y' Y := rfl

omit [Finite ι] [Finite κ] in
theorem Mat.Integral.untwisted : f.Integral (0 : ι → L.Div) 0 := .const f 0

theorem slopesLe_zero : SlopesLe 0 Y' Y a ↔ ∀ X, Bdl X → Y' ≤ X → X ≤ Y → ht Y' - ht X ≤ a * (rk X - rk Y') := by
  simp only [SlopesLe, deg_zero, neg_sub_neg]
theorem slopesGe_zero : SlopesGe 0 Y' Y a ↔ ∀ X, Bdl X → Y' ≤ X → X ≤ Y → a * (rk Y - rk X) ≤ ht X - ht Y := by
  simp only [SlopesGe, deg_zero, neg_sub_neg]

theorem slopesLe_neutral (h : Neutral Y') (Y : L.Sub ι) : SlopesLe 0 Y' Y 0 := by simpa using SlopesLe.of_neutral (D := 0) (V := 0) h (by simp) Y
theorem slopesGe_neutral (h : Neutral Y) (Y' : L.Sub ι) : SlopesGe 0 Y' Y 0 := by simpa using SlopesGe.of_neutral (D := 0) (V := 0) h (by simp) Y'
theorem slopesLe_bot (Y : L.Sub ι) : SlopesLe 0 ⊥ Y 0 := slopesLe_neutral Neutral.bot Y
theorem slopesGe_top (Y : L.Sub ι) : SlopesGe 0 Y ⊤ 0 := slopesGe_neutral Neutral.top Y

theorem h0_sub_h1 (Y' Y : L.Sub ι) (w : ℝ) : h0 Y' Y w - h1 Y' Y w = ht Y' - ht Y + w * (rk Y - rk Y') :=
  ((hn 0).h0_sub_h1 Y' Y w).trans (by simp only [deg_zero, neg_sub_neg])

theorem le_h0 (h : IsSubbundlePair Y' Y) (hX : Bdl X) (l : Y' ≤ X) (l' : X ≤ Y) (w : ℝ) : ht Y' - ht X + w * (rk X - rk Y') ≤ h0 Y' Y w :=
  ((hn 0).le_h0 h hX l l' w).trans_eq' (by simp only [deg_zero, neg_sub_neg])
theorem h0_le (h : IsSubbundlePair Y' Y) (H : ∀ X, Bdl X → Y' ≤ X → X ≤ Y → ht Y' - ht X + w * (rk X - rk Y') ≤ C) : h0 Y' Y w ≤ C :=
  (hn 0).h0_le h (by simpa only [deg_zero, neg_sub_neg] using H)
theorem le_h1 (h : IsSubbundlePair Y' Y) (hX : Bdl X) (l : Y' ≤ X) (l' : X ≤ Y) (w : ℝ) : ht Y - ht X - w * (rk Y - rk X) ≤ h1 Y' Y w :=
  ((hn 0).le_h1 h hX l l' w).trans_eq' (by simp only [deg_zero, neg_sub_neg])
theorem h1_le (h : IsSubbundlePair Y' Y) (H : ∀ X, Bdl X → Y' ≤ X → X ≤ Y → ht Y - ht X - w * (rk Y - rk X) ≤ C) : h1 Y' Y w ≤ C :=
  (hn 0).h1_le h (by simpa only [deg_zero, neg_sub_neg] using H)

theorem h0_nonneg (h : IsSubbundlePair Y' Y) (w : ℝ) : 0 ≤ h0 Y' Y w := (hn 0).h0_nonneg h w
theorem h1_nonneg (h : IsSubbundlePair Y' Y) (w : ℝ) : 0 ≤ h1 Y' Y w := (hn 0).h1_nonneg h w
@[simp] theorem h0_self (h : Bdl Y) (w : ℝ) : h0 Y Y w = 0 := (hn 0).h0_self h w
@[simp] theorem h1_self (h : Bdl Y) (w : ℝ) : h1 Y Y w = 0 := (hn 0).h1_self h w
theorem h0_mono (h : IsSubbundlePair Y' Y) : Monotone (h0 Y' Y) := (hn 0).h0_mono h
theorem h1_anti (h : IsSubbundlePair Y' Y) : Antitone (h1 Y' Y) := (hn 0).h1_anti h
theorem h0_le_add (h : IsSubbundlePair Y' Y) (l : v ≤ w) : h0 Y' Y w ≤ h0 Y' Y v + (w - v) * (rk Y - rk Y') := (hn 0).h0_le_add h l
theorem abs_h0_sub_le (h : IsSubbundlePair Y' Y) (v w : ℝ) : |h0 Y' Y v - h0 Y' Y w| ≤ (rk Y - rk Y') * |v - w| := (hn 0).abs_h0_sub_le h v w
theorem continuous_h0 (h : IsSubbundlePair Y' Y) : Continuous (h0 Y' Y) := (hn 0).continuous_h0 h
theorem continuous_h1 (h : IsSubbundlePair Y' Y) : Continuous (h1 Y' Y) := (hn 0).continuous_h1 h

theorem h0_le_ht (h : IsSubbundlePair Y' Y) (w : ℝ) : h0 Y' Y w ≤ ht Y' + max w 0 * (rk Y - rk Y') :=
  h0_le h fun X hX l l' => by nlinarith [ht_nonneg hX, rk_mono l, rk_mono l', le_max_left w 0, le_max_right w 0]
theorem h1_le_ht (h : IsSubbundlePair Y' Y) (hw : 0 ≤ w) : h1 Y' Y w ≤ ht Y := h1_le h fun X hX _ l => by nlinarith [ht_nonneg hX, rk_mono l]

theorem h0_sub_le (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) (w : ℝ) : h0 Y'' Y' w ≤ h0 Y'' Y w := (hn 0).h0_sub_le h h' w
theorem h1_quot_le (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) (w : ℝ) : h1 Y' Y w ≤ h1 Y'' Y w := (hn 0).h1_quot_le h h' w
theorem h0_sub_le_add (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) (l : -w ≤ a) : h0 Y'' Y' w ≤ (w + a) * (rk Y' - rk Y'') + h0 Y'' Y (-a) :=
  (hn 0).h0_sub_le_add h h' l
theorem h0_subadd (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) (w : ℝ) : h0 Y'' Y w ≤ h0 Y'' Y' w + h0 Y' Y w := (hn 0).h0_subadd h h' w
theorem h1_subadd (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) (w : ℝ) : h1 Y'' Y w ≤ h1 Y'' Y' w + h1 Y' Y w := (hn 0).h1_subadd h h' w

theorem h0_le_of_injective (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) (l : Y.map f ≤ Z) (e : Y ⊓ Z'.comap f = Y') (w : ℝ) : h0 Y' Y w ≤ h0 Z' Z w :=
  Mat.Integral.untwisted.mor.h0_le h h' l e w
theorem h1_le_of_surjective (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) (l : Y'.map f ≤ Z') (e : Y.map f ⊔ Z' = Z) (w : ℝ) : h1 Z' Z w ≤ h1 Y' Y w :=
  Mat.Integral.untwisted.mor.h1_le h h' l e w
theorem h0_le_of_inf (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair X' X) (l : Y ≤ X) (e : Y ⊓ X' = Y') (w : ℝ) : h0 Y' Y w ≤ h0 X' X w :=
  (hn 0).mor_id.h0_le h h' l e w
theorem h1_le_of_sup (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair X' X) (l : Y' ≤ X') (e : Y ⊔ X' = X) (w : ℝ) : h1 X' X w ≤ h1 Y' Y w :=
  (hn 0).mor_id.h1_le h h' l e w
theorem h0_comap_le (f : Mat ι κ) (h : IsSubbundlePair Z' Z) (w : ℝ) : h0 (Z'.comap f) (Z.comap f) w ≤ h0 Z' Z w := hn_h0_comap_le_of_integral .untwisted h w
theorem h1_map_le (f : Mat ι κ) (h : IsSubbundlePair Y' Y) (w : ℝ) : h1 (Y'.map f) (Y.map f) w ≤ h1 Y' Y w := hn_h1_map_le_of_integral .untwisted h w
theorem h0_inf_le (h : IsSubbundlePair Y' Y) (hX : Bdl X) (w : ℝ) : h0 (Y' ⊓ X) (Y ⊓ X) w ≤ h0 Y' Y w := (hn 0).h0_inf_le h hX w
theorem h1_sup_le (h : IsSubbundlePair Y' Y) (hX : Bdl X) (w : ℝ) : h1 (Y' ⊔ X) (Y ⊔ X) w ≤ h1 Y' Y w := (hn 0).h1_sup_le h hX w
theorem h0_inf_inf (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (w : ℝ) : h0 (X' ⊓ Y') (X ⊓ Y) w ≤ h0 X' X w + h0 Y' Y w := (hn 0).h0_inf_inf h h' w
theorem h1_sup_sup (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (w : ℝ) : h1 (X' ⊔ Y') (X ⊔ Y) w ≤ h1 X' X w + h1 Y' Y w := (hn 0).h1_sup_sup h h' w

theorem slopesLe_iff (h : IsSubbundlePair Y' Y) : SlopesLe 0 Y' Y a ↔ h0 Y' Y (-a) ≤ 0 := (hn 0).le_iff h
theorem slopesGe_iff (h : IsSubbundlePair Y' Y) : SlopesGe 0 Y' Y a ↔ h1 Y' Y (-a) ≤ 0 := (hn 0).ge_iff h
theorem SlopesLe.h0_eq (H : SlopesLe 0 Y' Y a) (h : IsSubbundlePair Y' Y) (l : a + w ≤ 0) : h0 Y' Y w = 0 := (hn_le.2 H).h0_eq h l
theorem SlopesLe.h0_le (H : SlopesLe 0 Y' Y a) (h : IsSubbundlePair Y' Y) (w : ℝ) : h0 Y' Y w ≤ max (a + w) 0 * (rk Y - rk Y') := (hn_le.2 H).h0_le h w
theorem SlopesGe.h1_eq (H : SlopesGe 0 Y' Y a) (h : IsSubbundlePair Y' Y) (l : 0 ≤ a + w) : h1 Y' Y w = 0 := (hn_ge.2 H).h1_eq h l
theorem SlopesGe.h0_eq (H : SlopesGe 0 Y' Y a) (h : IsSubbundlePair Y' Y) (l : 0 ≤ a + w) : h0 Y' Y w = ht Y' - ht Y + w * (rk Y - rk Y') := by
  rw [← h0_sub_h1, H.h1_eq h l, sub_zero]

theorem h0_top (h : Bdl Y) (l : 0 ≤ w) : h0 Y ⊤ w = ht Y + w * (Nat.card ι - rk Y) := by
  simpa using (slopesGe_top Y).h0_eq (w := w) (isSubbundlePair_top h) (by simpa)
theorem h0_bot_le (h : Bdl Y) (l : 0 ≤ w) : h0 ⊥ Y w ≤ w * rk Y := by simpa [l] using (slopesLe_bot Y).h0_le (isSubbundlePair_bot h) w
theorem h0_neutral (h' : Neutral Y') (h : Neutral Y) (l : Y' ≤ Y) (w : ℝ) : h0 Y' Y w = max w 0 * (rk Y - rk Y') := by
  obtain k | k := le_total w 0
  · simpa [k] using (slopesLe_neutral h' Y).h0_eq (w := w) ⟨h'.1, h.1, l⟩
  · simpa [k, h.2, h'.2] using (slopesGe_neutral h Y').h0_eq (w := w) ⟨h'.1, h.1, l⟩

/-- `HarderNarasimhanLattice.Alike (hn 0) (hn 0) Y' Y Z' Z C`, as used in `Alike.le`, `Alike.ge`. -/
abbrev Alike (Y' Y : L.Sub ι) (Z' Z : L.Sub κ) (C : ℝ) : Prop := HarderNarasimhanLattice.Alike (hn 0) (hn 0) Y' Y Z' Z C

namespace Alike
variable (k : Alike Y' Y Z' Z C)
include k

theorem h0_eq (w : ℝ) : h0 Z' Z w = C * h0 Y' Y w := HarderNarasimhanLattice.Alike.h0_eq k w
theorem h1_eq (w : ℝ) : h1 Z' Z w = C * h1 Y' Y w := HarderNarasimhanLattice.Alike.h1_eq k w
theorem ht_eq : ht Z' - ht Z = C * (ht Y' - ht Y) := by simpa only [deg_zero, neg_sub_neg] using k.degree_eq
theorem le (H : SlopesLe 0 Y' Y a) : SlopesLe 0 Z' Z a := HarderNarasimhanLattice.Alike.le k H
theorem ge (H : SlopesGe 0 Y' Y a) : SlopesGe 0 Z' Z a := HarderNarasimhanLattice.Alike.ge k H
theorem symm (n : C ≠ 0) : Alike Z' Z Y' Y C⁻¹ := HarderNarasimhanLattice.Alike.symm k n
theorem trans {X' X : L.Sub μ} {C'} (k' : Alike Z' Z X' X C') : Alike Y' Y X' X (C' * C) := HarderNarasimhanLattice.Alike.trans k k'
theorem rk_step [Complete L] (a : ℝ) : rk (step Z' Z a) - rk Z' = C * (rk (step Y' Y a) - rk Y') := k.rank_step a
theorem slopes_eq [Complete L] : slopes Z' Z = ENNReal.ofReal C • slopes Y' Y := k.law_eq

end Alike

theorem alike_of_map (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) (e : Y.map f ⊔ Z' = Z) (e' : Y ⊓ Z'.comap f = Y') (d : ht Z' - ht Z ≤ ht Y' - ht Y) :
    Alike Y' Y Z' Z 1 := Mat.Integral.untwisted.mor.alike h h' e e' (by simpa only [deg_zero, neg_sub_neg])
theorem alike_of_sup_inf (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair X' X) (e : Y ⊔ X' = X) (e' : Y ⊓ X' = Y') (d : ht X' - ht X ≤ ht Y' - ht Y) :
    Alike Y' Y X' X 1 := alike_of_map (f := 1) h h' (by simpa) (by simpa) d
theorem alike_reindex (e : ι ≃ κ) (h : IsSubbundlePair Y' Y) : Alike Y' Y (Y'.reindex e) (Y.reindex e) 1 := (hn_scales_reindex_one e 0 h).toAlike

theorem scales_map_of_injOn (h : IsSubbundlePair Y' Y) (n : Neutral X) (le : Y ≤ X) (inj : X ⊓ ker f = ⊥) : HarderNarasimhanLattice.Scales (hn 0) (hn 0) Y' Y (map f) 1 := by
  have r Y (l : Y ≤ X) : rk (Y.map f) = rk Y := rk_map_eq fun x hx z => inj.le ⟨l hx, z⟩
  refine .of_h1 h zero_le_one (fun Z hZ l l' => ⟨Bdl.map hZ, map_mono f l, map_mono f l', ?_⟩) fun w => by simpa using h1_map_le f h w
  simp [r, l'.trans le, h.3.trans le, ht_map_of_injOn hZ n _ inj, ht_map_of_injOn h.1 n _ inj]

theorem alike_map_of_injOn (h : IsSubbundlePair Y' Y) (n : Neutral X) (le : Y ≤ X) (inj : X ⊓ ker f = ⊥) : Alike Y' Y (Y'.map f) (Y.map f) 1 :=
  (scales_map_of_injOn h n le inj).toAlike

theorem scales_comap (h : IsSubbundlePair Z' Z) (le : Z ≤ map f ⊤) : HarderNarasimhanLattice.Scales (hn 0) (hn 0) Z' Z (comap f) 1 := by
  refine .of_h0 h zero_le_one (fun X hX l l' => ⟨Bdl.comap hX, comap_mono f l, comap_mono f l', ?_⟩) fun w => by simpa using h0_comap_le f h w
  simp [rk_comap, excess_of_ge₂, ht_comap_eq, hX, h.1, l'.trans le, h.3.trans le]

theorem alike_comap (h : IsSubbundlePair Z' Z) (le : Z ≤ map f ⊤) : Alike Z' Z (Z'.comap f) (Z.comap f) 1 := (scales_comap h le).toAlike

section
variable [Complete L] (h : IsSubbundlePair Y' Y)
include h

theorem bundle_step (a : ℝ) : Bdl (step Y' Y a) := (hn 0).step_mem h a
theorem le_step (a : ℝ) : Y' ≤ step Y' Y a := (hn 0).le_step h a
theorem step_le (a : ℝ) : step Y' Y a ≤ Y := (hn 0).step_le h a
theorem subquotient_left_step (a : ℝ) : IsSubbundlePair Y' (step Y' Y a) := (hn 0).pair_step h a
theorem subquotient_step_right (a : ℝ) : IsSubbundlePair (step Y' Y a) Y := (hn 0).step_pair h a
theorem step_anti : Antitone (step Y' Y) := (hn 0).step_anti h
theorem subquotient_step_step_of_le (l : a ≤ b) : IsSubbundlePair (step Y' Y b) (step Y' Y a) := (hn 0).pair_steps h l
theorem slopesGe_step (a : ℝ) : SlopesGe 0 Y' (step Y' Y a) a := (hn 0).ge_step h a
theorem slopesLe_step (a : ℝ) : SlopesLe 0 (step Y' Y a) Y a := (hn 0).le_quot_step h a

theorem h0_step (a : ℝ) : h0 Y' Y (-a) = ht Y' - ht (step Y' Y a) - a * (rk (step Y' Y a) - rk Y') :=
  ((hn 0).h0_step h a).trans (by simp only [deg_zero, neg_sub_neg, hn_zero_step_eq_step])
theorem h1_step (a : ℝ) : h1 Y' Y (-a) = ht Y - ht (step Y' Y a) + a * (rk Y - rk (step Y' Y a)) := by linarith [h0_step h a, h0_sub_h1 Y' Y (-a)]
theorem ht_step_le_left (a : ℝ) : ht (step Y' Y a) ≤ ht Y' - a * (rk (step Y' Y a) - rk Y') := by linarith [h0_step h a, h0_nonneg h (-a)]
theorem ht_step_le_right (a : ℝ) : ht (step Y' Y a) ≤ ht Y + a * (rk Y - rk (step Y' Y a)) := by linarith [h1_step h a, h1_nonneg h (-a)]

theorem le_step_of_max (hX : Bdl X) (l : Y' ≤ X) (l' : X ≤ Y) (H : h0 Y' Y (-a) ≤ ht Y' - ht X - a * (rk X - rk Y')) : X ≤ step Y' Y a :=
  (hn 0).le_step_of_max h hX l l' (H.trans_eq (by simp only [deg_zero, neg_sub_neg]))
theorem SlopesGe.le_step (H : SlopesGe 0 X' X a) (hX : IsSubbundlePair X' X) (l : X' ≤ step Y' Y a) (l' : X ≤ Y) : X ≤ step Y' Y a :=
  (hn_ge.2 H).le_step h hX l l'
theorem step_eq_right : step Y' Y a = Y ↔ SlopesGe 0 Y' Y a := (hn 0).step_eq_right h
theorem step_eq_left (H : SlopesLe 0 Y' Y a) (l : a < b) : step Y' Y b = Y' := (hn 0).step_eq_left h H l
theorem step_sub_step (a b : ℝ) : step Y' (step Y' Y a) b = step Y' Y (max a b) := (hn 0).step_sub_step h a b
theorem step_quot_step (a b : ℝ) : step (step Y' Y a) Y b = step Y' Y (min a b) := (hn 0).step_quot_step h a b

theorem map_step_le (h' : IsSubbundlePair Z' Z) (l' : Y'.map f ≤ Z') (l : Y.map f ≤ Z) (a : ℝ) : (step Y' Y a).map f ≤ step Z' Z a :=
  Mat.Integral.untwisted.mor.step h h' l' l a
theorem step_mono (h' : IsSubbundlePair X' X) (l' : Y' ≤ X') (l : Y ≤ X) (a : ℝ) : step Y' Y a ≤ step X' X a := (hn 0).mor_id.step h h' l' l a
theorem step_reindex (e : ι ≃ κ) (a : ℝ) : step (Y'.reindex e) (Y.reindex e) a = (step Y' Y a).reindex e := (hn_scales_reindex_one e 0 h).step_eq a

theorem h0_add_le (w v : ℝ) : h0 Y' Y w + (v - w) * (rk (step Y' Y (-w)) - rk Y') ≤ h0 Y' Y v := (hn 0).exists_subgradient h w v
theorem h0_sub_h0 (v w : ℝ) : h0 Y' Y w - h0 Y' Y v = ∫ u in v..w, rk (step Y' Y (-u)) - rk Y' := (hn 0).h0_sub_h0 h v w

theorem mul_step_le (a w : ℝ) : (a + w) * (rk (step Y' Y a) - rk Y') ≤ h0 Y' Y w := (hn 0).mul_step_le h a w
theorem mul_quot_step_le (a w : ℝ) : (-a - w) * (rk Y - rk (step Y' Y a)) ≤ h1 Y' Y w := (hn 0).mul_quot_step_le h a w
theorem mul_step_le_ht (a : ℝ) : a * (rk (step Y' Y a) - rk Y') ≤ ht Y' := by linarith [ht_step_le_left h a, ht_nonneg (bundle_step h a)]
theorem mul_quot_step_le_ht (a : ℝ) : a * (rk Y - rk (step Y' Y (-a))) ≤ ht Y := by linarith [ht_step_le_right h (-a), ht_nonneg (bundle_step h (-a))]

theorem tendsto_step_atTop : Tendsto (step Y' Y) atTop (𝓝 Y') :=
  tendsto_iff_dist_tendsto_zero.2 <| by simpa [dist_comm _ Y', dist_of_le (le_step h _)] using ((hn 0).tendsto_step_atTop h).sub_const (rk Y')
theorem tendsto_step_atBot : Tendsto (step Y' Y) atBot (𝓝 Y) :=
  tendsto_iff_dist_tendsto_zero.2 <| by simpa [dist_of_le (step_le h _)] using ((hn 0).tendsto_step_atBot h).const_sub (rk Y)
theorem tendsto_step (a : ℝ) : Tendsto (step Y' Y) (𝓝[≤] a) (𝓝 (step Y' Y a)) :=
  tendsto_iff_dist_tendsto_zero.2 <| (tendsto_sub_nhds_zero_iff.2 ((hn 0).tendsto_step h a)).congr' <|
    eventually_nhdsWithin_of_forall fun _ l => (dist_of_le (step_anti h l)).symm.trans (dist_comm ..)
theorem tendsto_h0 : Tendsto (h0 Y' Y) atBot (𝓝 0) := (hn 0).tendsto_h0 h (HarderNarasimhanLattice.saturated _ _ _)
theorem tendsto_h1 : Tendsto (h1 Y' Y) atTop (𝓝 0) := (hn 0).tendsto_h1 h

theorem slopes_Ici (a : ℝ) : (slopes Y' Y).real (.Ici a) = rk (step Y' Y a) - rk Y' := (hn 0).law_Ici h a
theorem slopes_Iio (a : ℝ) : (slopes Y' Y).real (.Iio a) = rk Y - rk (step Y' Y a) := (hn 0).law_Iio h a
theorem slopes_univ : (slopes Y' Y).real .univ = rk Y - rk Y' := (hn 0).law_univ h
theorem slopes_step (a : ℝ) : slopes Y' (step Y' Y a) = (slopes Y' Y).restrict (.Ici a) := (hn 0).law_step h a
theorem slopes_quot_step (a : ℝ) : slopes (step Y' Y a) Y = (slopes Y' Y).restrict (.Iio a) := (hn 0).law_quot_step h a
theorem integrable_slopes : Integrable (fun x => x) (slopes Y' Y) := (hn 0).integrable_law h (HarderNarasimhanLattice.saturated _ _ _)
theorem integral_slopes : ∫ x, x ∂slopes Y' Y = ht Y' - ht Y :=
  ((hn 0).integral_law h (HarderNarasimhanLattice.saturated _ _ _)).trans (by simp only [deg_zero, neg_sub_neg])
theorem h0_eq_integral (w : ℝ) : h0 Y' Y w = ∫ x, max (x + w) 0 ∂slopes Y' Y := (hn 0).h0_eq_integral h (HarderNarasimhanLattice.saturated _ _ _) w
theorem h1_eq_integral (w : ℝ) : h1 Y' Y w = ∫ x, max (-x - w) 0 ∂slopes Y' Y := (hn 0).h1_eq_integral h (HarderNarasimhanLattice.saturated _ _ _) w
theorem slopes_eq {m : Measure ℝ} [IsFiniteMeasure m] (i : Integrable (fun x => x) m) (H : ∀ w, h0 Y' Y w = ∫ x, max (x + w) 0 ∂m) :
    slopes Y' Y = m := (hn 0).law_eq h (HarderNarasimhanLattice.saturated _ _ _) i H
theorem slopesLe_iff_ae : SlopesLe 0 Y' Y a ↔ ∀ᵐ x ∂slopes Y' Y, x ≤ a := (hn 0).le_iff_ae h (HarderNarasimhanLattice.saturated _ _ _)
theorem slopesGe_iff_ae : SlopesGe 0 Y' Y a ↔ ∀ᵐ x ∂slopes Y' Y, a ≤ x := (hn 0).ge_iff_ae h (HarderNarasimhanLattice.saturated _ _ _)

theorem h0_prod (h' : IsSubbundlePair Z' Z) (w : ℝ) : h0 (Y'.prod Z') (Y.prod Z) w = h0 Y' Y w + h0 Z' Z w := by
  have := (hn_h0_and_step_prod 0 0 h h').1 w; rwa [Sum.elim_zero_zero] at this
theorem step_prod (h' : IsSubbundlePair Z' Z) (a : ℝ) : step (Y'.prod Z') (Y.prod Z) a = (step Y' Y a).prod (step Z' Z a) := by
  have := (hn_h0_and_step_prod 0 0 h h').2 a; rwa [Sum.elim_zero_zero] at this
theorem h1_prod (h' : IsSubbundlePair Z' Z) (w : ℝ) : h1 (Y'.prod Z') (Y.prod Z) w = h1 Y' Y w + h1 Z' Z w := by
  have := h0_sub_h1 (Y'.prod Z') (Y.prod Z) w
  rw [h0_prod h h', ht_prod h.1 h'.1, ht_prod h.2 h'.2, rk_prod, rk_prod] at this; linarith [h0_sub_h1 Y' Y w, h0_sub_h1 Z' Z w]

omit h
theorem h0_pi [Fintype α] {Y' Y : α → L.Sub ι} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) (w : ℝ) : h0 (pi Y') (pi Y) w = ∑ k, h0 (Y' k) (Y k) w := (hn_h0_and_step_pi 0 h).1 w
theorem step_pi [Fintype α] {Y' Y : α → L.Sub ι} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) (a : ℝ) :
    step (pi Y') (pi Y) a = pi fun k => step (Y' k) (Y k) a := (hn_h0_and_step_pi 0 h).2 a
theorem h0_sigma [Fintype α] {ι : α → Type} [∀ k, Finite (ι k)] {Y' Y : ∀ k, L.Sub (ι k)} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) (w : ℝ) :
    h0 (sigma Y') (sigma Y) w = ∑ k, h0 (Y' k) (Y k) w := (hn_h0_and_step_sigma 0 h).1 w

end

theorem SlopesLe.pi [Finite α] {Y' Y : α → L.Sub ι} (H : ∀ k, SlopesLe 0 (Y' k) (Y k) a) (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) :
    SlopesLe 0 (pi Y') (pi Y) a := .finsetInf (fun k _ => (H k).comap .untwisted (h k)) fun k _ => (h k).comap _

section
variable {L : Lin} [Sited L] [Degrees L] [Invariant L] {Y' Y : L.Sub ι} (g : Equiv.Perm Site) (h : IsSubbundlePair Y' Y)
include h

theorem alike_perm : Alike Y' Y (perm g Y') (perm g Y) 1 := (hn_scales_perm_one g 0 h).toAlike
theorem h0_perm (w : ℝ) : h0 (perm g Y') (perm g Y) w = h0 Y' Y w := by simp [(alike_perm g h).h0_eq]
theorem h1_perm (w : ℝ) : h1 (perm g Y') (perm g Y) w = h1 Y' Y w := by simp [(alike_perm g h).h1_eq]
variable [Complete L]
theorem slopes_perm : slopes (perm g Y') (perm g Y) = slopes Y' Y := by simp [(alike_perm g h).slopes_eq]
theorem step_perm (a : ℝ) : step (perm g Y') (perm g Y) a = perm g (step Y' Y a) := (hn_scales_perm_one g 0 h).step_eq a
theorem on_step {S : Set Site} (o' : On S Y') (o : On S Y) (a : ℝ) : On S (step Y' Y a) := on_harderNarasimhan_step₂ 0 h o' o a

end
end GaussianFoundations
