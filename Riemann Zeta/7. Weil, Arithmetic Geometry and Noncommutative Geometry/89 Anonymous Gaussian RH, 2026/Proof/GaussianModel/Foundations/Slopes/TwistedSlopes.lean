-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.Degree
import GaussianModel.Foundations.Slopes.StepsUnderIsomorphisms
import GaussianModel.Foundations.Classes.DirectSums

noncomputable section
namespace GaussianFoundations
open Lin.Sub Topology
variable {L : Lin} [Ranked L] [Degrees L] {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ] {X X' Y Y' Y'' : L.Sub ι} {Z Z' : L.Sub κ}
  {D D' : ι → L.Div} {E : κ → L.Div} {V : L.Div} {f : Mat ι κ} {a b w : ℝ}

/-- Construction for twisted slopes used in `hn_le`, `hn_ge`. -/
theorem hn (D : ι → L.Div) : HarderNarasimhanLattice (Bdl (L := L)).Mem rk (deg D) :=
  .ofRank (fun h h' => ⟨Bdl.sup h h', Bdl.inf h h', deg_sup_add_inf D h h'⟩) <| by
    have := Fintype.ofFinite ι
    exact ⟨_, fun X h => (deg_le_vol D h).trans (by simpa using le_of_abs_le (abs_vol_sub_vol_le_sum 0 D X) : _ ≤ ∑ a, ddeg |D a|)⟩

instance [Complete L] : (hn D).IsComplete := HarderNarasimhanLattice.isComplete_of_closed _ (isClosed_le_deg D)

/-- `HarderNarasimhanLattice.Pair (Bdl (L := L)).Mem Y' Y`, as used in `SlopesLe.inf`, `SlopesGe.sup`. -/
abbrev IsSubbundlePair (Y' Y : L.Sub ι) : Prop := HarderNarasimhanLattice.Pair (Bdl (L := L)).Mem Y' Y

theorem isSubbundlePair_top (h : Bdl Y) : IsSubbundlePair Y ⊤ := ⟨h, Bdl.top, le_top⟩
theorem isSubbundlePair_bot (h : Bdl Y) : IsSubbundlePair ⊥ Y := ⟨Bdl.bot, h, bot_le⟩

namespace HarderNarasimhanLattice.Pair

theorem sup (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) : IsSubbundlePair (X' ⊔ Y') (X ⊔ Y) := (hn 0).pair_sup h h'
theorem inf (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) : IsSubbundlePair (X' ⊓ Y') (X ⊓ Y) := (hn 0).pair_inf h h'
theorem map (h : IsSubbundlePair Y' Y) (f : Mat ι κ) : IsSubbundlePair (Y'.map f) (Y.map f) := ⟨Bdl.map h.1, Bdl.map h.2, map_mono f h.3⟩
theorem comap (h : IsSubbundlePair Z' Z) (f : Mat ι κ) : IsSubbundlePair (Z'.comap f) (Z.comap f) := ⟨Bdl.comap h.1, Bdl.comap h.2, comap_mono f h.3⟩
theorem reindex (h : IsSubbundlePair Y' Y) (e : ι ≃ κ) : IsSubbundlePair (Y'.reindex e) (Y.reindex e) := h.comap _
theorem prod (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) : IsSubbundlePair (Y'.prod Z') (Y.prod Z) := (h.comap _).inf (h'.comap _)
theorem tens (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) : IsSubbundlePair (Y'.tens Z') (Y.tens Z) := ⟨Bdl.tens h.1 h'.1, Bdl.tens h.2 h'.2, tens_mono h.3 h'.3⟩
theorem pow {Q' Q : L.Sub Unit} (h : IsSubbundlePair Q' Q) (ι : Type) [Finite ι] : IsSubbundlePair (Q'.pow ι) (Q.pow ι) := ⟨Bdl.pow h.1, Bdl.pow h.2, pow_mono h.3⟩
theorem finsetInf {s : Finset β} {Y' Y : β → L.Sub ι} (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) : IsSubbundlePair (s.inf Y') (s.inf Y) :=
  ⟨Bdl.finsetInf fun k m => (h k m).1, Bdl.finsetInf fun k m => (h k m).2, Finset.inf_mono_fun fun k m => (h k m).3⟩
theorem finsetSup {s : Finset β} {Y' Y : β → L.Sub ι} (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) : IsSubbundlePair (s.sup Y') (s.sup Y) :=
  ⟨Bdl.finsetSup fun k m => (h k m).1, Bdl.finsetSup fun k m => (h k m).2, Finset.sup_mono_fun fun k m => (h k m).3⟩
theorem sigma [Finite α] {ι : α → Type} [∀ k, Finite (ι k)] {Y' Y : ∀ k, L.Sub (ι k)} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) :
    IsSubbundlePair (sigma Y') (sigma Y) := finsetInf fun k _ => (h k).comap _
theorem pi [Finite α] {Y' Y : α → L.Sub ι} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) : IsSubbundlePair (pi Y') (pi Y) := finsetInf fun k _ => (h k).comap _

end HarderNarasimhanLattice.Pair

/-- Predicate for twisted slopes used in `hn_ge`, `SlopesGe.sup`. -/
def SlopesGe (D : ι → L.Div) (Y' Y : L.Sub ι) (a : ℝ) : Prop := ∀ X, Bdl X → Y' ≤ X → X ≤ Y → a * (rk Y - rk X) ≤ deg D Y - deg D X

theorem hn_le : (hn D).Le Y' Y a ↔ SlopesLe D Y' Y a := .rfl
theorem hn_ge : (hn D).QuotientSlopesGe Y' Y a ↔ SlopesGe D Y' Y a := .rfl

theorem Mat.Integral.mor (i : f.Integral D E) : HarderNarasimhanLattice.Mor (hn D) (hn E) (map f) (comap f) :=
  ⟨gc f, Bdl.map, fun h h' => Bdl.inf h (Bdl.comap h'), fun _ _ => rk_fibre .., deg_fibre i⟩

theorem hn_h0_comap_le_of_integral (i : f.Integral D E) (h : IsSubbundlePair Z' Z) (w : ℝ) : (hn D).h0 (Z'.comap f) (Z.comap f) w ≤ (hn E).h0 Z' Z w :=
  i.mor.h0_le (h.comap f) h (map_le_iff.2 le_rfl) (inf_eq_right.2 (comap_mono f h.3)) w

theorem hn_h1_map_le_of_integral (i : f.Integral D E) (h : IsSubbundlePair Y' Y) (w : ℝ) : (hn E).h1 (Y'.map f) (Y.map f) w ≤ (hn D).h1 Y' Y w :=
  i.mor.h1_le h (h.map f) le_rfl (sup_eq_left.2 (map_mono f h.3)) w

theorem hn_h0_le_of_divisor_le (l : ∀ i, D i ≤ D' i) (h : IsSubbundlePair Y' Y) (w : ℝ) : (hn D).h0 Y' Y w ≤ (hn D').h0 Y' Y w := by
  simpa using hn_h0_comap_le_of_integral (.one l) h w

theorem hn_h0_finset_inf_le_sum {s : Finset β} {Y' Y : β → L.Sub ι} (D : ι → L.Div) (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) (w : ℝ) :
    (hn D).h0 (s.inf Y') (s.inf Y) w ≤ ∑ k ∈ s, (hn D).h0 (Y' k) (Y k) w := by
  induction s using Finset.cons_induction with
  | empty => simp [(hn D).h0_self Bdl.top]
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.inf_cons, Finset.sum_cons]; linarith [(hn D).h0_inf_inf h.1 (.finsetInf h.2) w, ih h.2]

theorem hn_h1_finset_sup_le_sum {s : Finset β} {Y' Y : β → L.Sub ι} (D : ι → L.Div) (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) (w : ℝ) :
    (hn D).h1 (s.sup Y') (s.sup Y) w ≤ ∑ k ∈ s, (hn D).h1 (Y' k) (Y k) w := by
  induction s using Finset.cons_induction with
  | empty => simp [(hn D).h1_self Bdl.bot]
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.sup_cons, Finset.sum_cons]; linarith [(hn D).h1_sup_sup h.1 (.finsetSup h.2) w, ih h.2]

theorem hn_h0_add_divisor_eq_shift (D : ι → L.Div) (V : L.Div) (Y' Y : L.Sub ι) (w : ℝ) :
    (hn fun i => D i + V).h0 Y' Y w = (hn D).h0 Y' Y (w + ddeg V) := by
  simp only [HarderNarasimhanLattice.h0, deg_add_const]; congr! 2; ring

theorem hn_step_add_divisor_eq_shift (D : ι → L.Div) (V : L.Div) (Y' Y : L.Sub ι) (a : ℝ) :
    (hn fun i => D i + V).step Y' Y a = (hn D).step Y' Y (a - ddeg V) := by
  have : (hn fun i => D i + V).Best Y' Y a = (hn D).Best Y' Y (a - ddeg V) := by
    simp only [HarderNarasimhanLattice.Best, hn_h0_add_divisor_eq_shift, deg_add_const, show -(a - ddeg V) = -a + ddeg V by ring]; congr! 6; ring
  unfold HarderNarasimhanLattice.step; rw [this]

theorem hn_scales_map_of_leftInverse {g : Mat κ ι} (i : f.Integral D E) (j : g.Integral E D) (h : IsSubbundlePair Y' Y) (e : ∀ x ∈ Y, g.app (f.app x) = x) :
    HarderNarasimhanLattice.Scales (hn D) (hn E) Y' Y (map f) 1 := by
  have inj X (l : X ≤ Y) : rk (X.map f) = rk X := rk_map_eq fun x hx z => by rw [← e x (l hx), z, map_zero]
  refine .of_h1 h zero_le_one (fun X hX l l' => ⟨Bdl.map hX, map_mono f l, map_mono f l', ?_, ?_⟩) fun w => by simpa using hn_h1_map_le_of_integral i h w
  · rw [inj X l', inj Y' h.3, one_mul]
  · rw [deg_map_eq i j hX fun x m => e x (l' m), deg_map_eq i j h.1 fun x m => e x (h.3 m), one_mul]

theorem hn_scales_reindex_one (e : ι ≃ κ) (E : κ → L.Div) (h : IsSubbundlePair Y' Y) : HarderNarasimhanLattice.Scales (hn fun i => E (e i)) (hn E) Y' Y (reindex e) 1 := by
  rw [funext (reindex_eq_map (L := L) e)]
  exact hn_scales_map_of_leftInverse (g := .pull e) (.pull (by simp)) (.pull (by simp)) h (by simp)

namespace SlopesLe

theorem self (D : ι → L.Div) (Y : L.Sub ι) (a : ℝ) : SlopesLe D Y Y a := (hn D).le_self Y a
theorem mono (H : SlopesLe D Y' Y a) (l : a ≤ b) : SlopesLe D Y' Y b := fun X h k k' => by nlinarith [H X h k k', rk_mono k]
theorem sub (H : SlopesLe D Y' Y a) (l : X ≤ Y) : SlopesLe D Y' X a := (hn_le.2 H).sub l
theorem trans (H : SlopesLe D Y'' Y' a) (H' : SlopesLe D Y' Y a) (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) : SlopesLe D Y'' Y a := (hn_le.2 H).trans H' h h'
theorem inf (H : SlopesLe D X' X a) (H' : SlopesLe D Y' Y a) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) : SlopesLe D (X' ⊓ Y') (X ⊓ Y) a :=
  (hn_le.2 H).inf H' h h'
theorem finsetInf {s : Finset β} {Y' Y : β → L.Sub ι} (H : ∀ k ∈ s, SlopesLe D (Y' k) (Y k) a) (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) :
    SlopesLe D (s.inf Y') (s.inf Y) a :=
  ((hn D).le_iff (.finsetInf h)).2 ((hn_h0_finset_inf_le_sum D h _).trans (Finset.sum_nonpos fun k m => ((hn D).le_iff (h k m)).1 (H k m)))
theorem of_injective (H : SlopesLe E Z' Z a) (i : f.Integral D E) (h : IsSubbundlePair Z' Z) (hY : Bdl Y) (l : Y.map f ≤ Z) (e : Y ⊓ Z'.comap f = Y') :
    SlopesLe D Y' Y a := i.mor.le (e ▸ ⟨Bdl.inf hY (Bdl.comap h.1), hY, inf_le_left⟩) h l e H
theorem of_inf (H : SlopesLe D X' X a) (h : IsSubbundlePair X' X) (hY : Bdl Y) (l : Y ≤ X) (e : Y ⊓ X' = Y') : SlopesLe D Y' Y a :=
  H.of_injective (.refl D) h hY (by simpa) (by simpa)
theorem comap (H : SlopesLe E Z' Z a) (i : f.Integral D E) (h : IsSubbundlePair Z' Z) : SlopesLe D (Z'.comap f) (Z.comap f) a :=
  H.of_injective i h (Bdl.comap h.2) (map_le_iff.2 le_rfl) (inf_eq_right.2 (comap_mono f h.3))
theorem deg_le (H : SlopesLe D Y' Y a) (h : IsSubbundlePair Y' Y) : deg D Y - deg D Y' ≤ a * (rk Y - rk Y') := H Y h.2 h.3 le_rfl
theorem of_neutral (h : Neutral Y') (l : ∀ i, D i ≤ V) (Y : L.Sub ι) : SlopesLe D Y' Y (ddeg V) := fun X hX k _ => by
  unfold deg; linarith [vol_sub_le_of_le l k, h.2, ht_nonneg hX]

end SlopesLe
namespace SlopesGe

theorem self (D : ι → L.Div) (Y : L.Sub ι) (a : ℝ) : SlopesGe D Y Y a := (hn D).ge_self Y a
theorem mono (H : SlopesGe D Y' Y b) (l : a ≤ b) : SlopesGe D Y' Y a := fun X h k k' => by nlinarith [H X h k k', rk_mono k']
theorem quot (H : SlopesGe D Y' Y a) (l : Y' ≤ X) : SlopesGe D X Y a := (hn_ge.2 H).quot l
theorem trans (H : SlopesGe D Y'' Y' a) (H' : SlopesGe D Y' Y a) (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) : SlopesGe D Y'' Y a := (hn_ge.2 H).trans H' h h'
theorem sup (H : SlopesGe D X' X a) (H' : SlopesGe D Y' Y a) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) : SlopesGe D (X' ⊔ Y') (X ⊔ Y) a :=
  (hn_ge.2 H).sup H' h h'
theorem finsetSup {s : Finset β} {Y' Y : β → L.Sub ι} (H : ∀ k ∈ s, SlopesGe D (Y' k) (Y k) a) (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) :
    SlopesGe D (s.sup Y') (s.sup Y) a :=
  ((hn D).ge_iff (.finsetSup h)).2 ((hn_h1_finset_sup_le_sum D h _).trans (Finset.sum_nonpos fun k m => ((hn D).ge_iff (h k m)).1 (H k m)))
theorem of_surjective (H : SlopesGe D Y' Y a) (i : f.Integral D E) (h : IsSubbundlePair Y' Y) (hZ : Bdl Z') (l : Y'.map f ≤ Z') (e : Y.map f ⊔ Z' = Z) :
    SlopesGe E Z' Z a := i.mor.ge h (e ▸ ⟨hZ, Bdl.sup (Bdl.map h.2) hZ, le_sup_right⟩) l e H
theorem of_sup (H : SlopesGe D Y' Y a) (h : IsSubbundlePair Y' Y) (hX : Bdl X') (l : Y' ≤ X') (e : Y ⊔ X' = X) : SlopesGe D X' X a :=
  H.of_surjective (.refl D) h hX (by simpa) (by simpa)
theorem map (H : SlopesGe D Y' Y a) (i : f.Integral D E) (h : IsSubbundlePair Y' Y) : SlopesGe E (Y'.map f) (Y.map f) a :=
  H.of_surjective i h (Bdl.map h.1) le_rfl (sup_eq_left.2 (map_mono f h.3))
theorem le_deg (H : SlopesGe D Y' Y a) (h : IsSubbundlePair Y' Y) : a * (rk Y - rk Y') ≤ deg D Y - deg D Y' := H Y' h.1 le_rfl h.3
theorem of_neutral (h : Neutral Y) (l : ∀ i, V ≤ D i) (Y' : L.Sub ι) : SlopesGe D Y' Y (ddeg V) := fun X hX _ k => by
  unfold deg; linarith [le_vol_sub_of_le l k, h.2, ht_nonneg hX]

theorem le_of_slopesLe (H : SlopesGe D X' X b) (H' : SlopesLe D Y' Y a) (l : a < b) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (k' : X' ≤ Y') (k : X ≤ Y) :
    X ≤ Y' := by
  have p := Bdl.sup h.2 h'.1
  refine sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right ?_).symm
  nlinarith [H.of_sup h h'.1 k' rfl Y' h'.1 le_rfl le_sup_right, H' _ p le_sup_right (sup_le k h'.3)]

end SlopesGe

section
variable [Complete L]

theorem hn_h0_and_step_sigma [Fintype α] {ι : α → Type} [∀ k, Finite (ι k)] (D : (Σ k, ι k) → L.Div) {Y' Y : ∀ k, L.Sub (ι k)} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) :
    (∀ w, (hn D).h0 (sigma Y') (sigma Y) w = ∑ k, (hn fun i => D ⟨k, i⟩).h0 (Y' k) (Y k) w) ∧
      ∀ a, (hn D).step (sigma Y') (sigma Y) a = sigma fun k => (hn fun i => D ⟨k, i⟩).step (Y' k) (Y k) a := by
  refine (hn D).eq_of_family (.sigma h) (fun a => .sigma fun k => HarderNarasimhanLattice.pair_step _ (h k) a) (fun a => sigma_mono fun k => HarderNarasimhanLattice.step_le _ (h k) a)
    (fun w => ?_) (fun a => ?_) fun a => ?_
  · simp only [sigma, inter_eq_inf]
    exact (hn_h0_finset_inf_le_sum D (fun k _ => (h k).comap _) w).trans (Finset.sum_le_sum fun k _ => hn_h0_comap_le_of_integral (.pull fun _ => le_rfl) (h k) w)
  · simp only [deg_sigma D fun k => (h k).1, deg_sigma D fun k => HarderNarasimhanLattice.step_mem (hn _) (h k) a, rk_sigma, HarderNarasimhanLattice.h0_step _ (h _), ← Finset.sum_sub_distrib,
      Finset.mul_sum, le_rfl]
  · simpa using tendsto_finsetSum _ fun k _ => HarderNarasimhanLattice.tendsto_step (hn fun i => D ⟨k, i⟩) (h k) a

theorem hn_h0_and_step_pi [Fintype α] (D : α × ι → L.Div) {Y' Y : α → L.Sub ι} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) :
    (∀ w, (hn D).h0 (pi Y') (pi Y) w = ∑ k, (hn fun i => D (k, i)).h0 (Y' k) (Y k) w) ∧
      ∀ a, (hn D).step (pi Y') (pi Y) a = pi fun k => (hn fun i => D (k, i)).step (Y' k) (Y k) a := by
  have s := hn_scales_reindex_one (.sigmaEquivProd α ι) D (.sigma h)
  simp only [pi_eq_sigma, s.h0_eq, s.step_eq, one_mul, reindex_inj]; exact hn_h0_and_step_sigma _ h

theorem hn_h0_and_step_prod (D : ι → L.Div) (E : κ → L.Div) (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) :
    (∀ w, (hn (Sum.elim D E)).h0 (Y'.prod Z') (Y.prod Z) w = (hn D).h0 Y' Y w + (hn E).h0 Z' Z w) ∧
      ∀ a, (hn (Sum.elim D E)).step (Y'.prod Z') (Y.prod Z) a = ((hn D).step Y' Y a).prod ((hn E).step Z' Z a) := by
  refine HarderNarasimhanLattice.eq_of_family _ (h.prod h') (fun a => ((hn D).pair_step h a).prod ((hn E).pair_step h' a))
    (fun a => prod_mono ((hn D).step_le h a) ((hn E).step_le h' a)) (fun w => ?_) (fun a => ?_) fun a => ?_
  · exact (HarderNarasimhanLattice.h0_inf_inf _ (h.comap _) (h'.comap _) w).trans (add_le_add (hn_h0_comap_le_of_integral .fst h w) (hn_h0_comap_le_of_integral .snd h' w))
  · rw [deg_prod D E h.1 h'.1, deg_prod D E ((hn D).step_mem h a) ((hn E).step_mem h' a), HarderNarasimhanLattice.h0_step _ h, HarderNarasimhanLattice.h0_step _ h', rk_prod, rk_prod]
    linarith
  · simpa using ((hn D).tendsto_step h a).add ((hn E).tendsto_step h' a)

end

section
variable {L : Lin} [Sited L] [Degrees L] [Invariant L] {Y' Y : L.Sub ι} (g : Equiv.Perm Site) (D : ι → L.Div)

theorem HarderNarasimhanLattice.Pair.perm (h : IsSubbundlePair Y' Y) (g : Equiv.Perm Site) : IsSubbundlePair (perm g Y') (perm g Y) := ⟨by simp [h.1], by simp [h.2], by simp [h.3]⟩

theorem hn_scales_perm_one (h : IsSubbundlePair Y' Y) : HarderNarasimhanLattice.Scales (hn D) (hn D) Y' Y (fun X => perm g X) 1 := by
  refine .of_surjective h zero_le_one (fun X hX l l' => by simp [*, deg_perm, h.1]) fun X hX l l' => ?_
  obtain ⟨X, rfl⟩ : ∃ Z : L.Sub ι, perm g Z = X := ⟨perm g⁻¹ X, by simp [← perm_mul]⟩
  exact ⟨X, by simp_all⟩

theorem SlopesLe.perm {D : ι → L.Div} (H : SlopesLe D Y' Y a) (h : IsSubbundlePair Y' Y) (g) : SlopesLe D (perm g Y') (perm g Y) a := (hn_scales_perm_one g D h).le H
theorem SlopesGe.perm {D : ι → L.Div} (H : SlopesGe D Y' Y a) (h : IsSubbundlePair Y' Y) (g) : SlopesGe D (perm g Y') (perm g Y) a := (hn_scales_perm_one g D h).ge H

theorem on_harderNarasimhan_step₂ [Complete L] {S : Set Site} (h : IsSubbundlePair Y' Y) (o' : On S Y') (o : On S Y) (a : ℝ) : On S ((hn D).step Y' Y a) := by
  obtain ⟨T, l, c, e⟩ := o
  obtain ⟨T', l', c', e'⟩ := o'
  refine ⟨T ∪ T', Set.union_subset l l', c.union c', fun g hg => ?_⟩
  simpa only [e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)] using ((hn_scales_perm_one g D h).step_eq a).symm

end
end GaussianFoundations
