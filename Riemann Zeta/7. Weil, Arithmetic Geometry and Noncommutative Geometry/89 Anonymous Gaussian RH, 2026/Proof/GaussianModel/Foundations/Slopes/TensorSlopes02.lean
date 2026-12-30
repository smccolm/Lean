-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.SubquotientSlopes
import GaussianModel.Foundations.Slopes.TensorSlopes
import GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations
open Lin.Sub MeasureTheory
variable {L : Lin} [World L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {X X' : L.Sub ι} {Y Y' : L.Sub κ} {Z Z' : L.Sub μ}
  {Q Q' R R' : L.Sub Unit} {a b : ℝ}

theorem deg_tens (D : ι → L.Div) (E : κ → L.Div) (h : Bdl X) (h' : Bdl Y) (i : Indep X Y := by indep) :
    deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y := let ⟨_, o, o'⟩ := i; World.deg_tens D E o o' h h'

theorem ht_tens (h : Bdl X) (h' : Bdl Y) (i : Indep X Y := by indep) : ht (X.tens Y) = rk Y * ht X + rk X * ht Y := by
  have := deg_tens 0 0 h h' i
  simp at this; linarith

theorem ht_inf_pow (h : Bdl X) (h' : Bdl Q) (i : Indep X Q := by indep) : ht (X ⊓ Q.pow ι) = rk Q * ht X + rk X * ht Q := by
  rw [← tens_unit, ht_reindex _ (Bdl.tens h h'), ht_tens h h']

theorem Indep.ht_inf (i : Indep R Q) (h : Bdl R) (h' : Bdl Q) : ht (R ⊓ Q) = rk Q * ht R + rk R * ht Q := by simpa using ht_inf_pow h h' i

theorem Indep.indep_hn_step (i' : Indep X' Y) (i : Indep X Y) (D : ι → L.Div) (h : IsSubbundlePair X' X) (a : ℝ) : Indep ((hn D).step X' X a) Y := by
  obtain ⟨S, o, o'⟩ : Indep (X'.prod X) Y := by indep
  exact ⟨S, on_harderNarasimhan_step₂ D h (by simpa using (On S).map (f := .fst) o) (by simpa using (On S).map (f := .snd) o) a, o'⟩

protected theorem Indep.step (i' : Indep X' Y) (i : Indep X Y) (h : IsSubbundlePair X' X) (a : ℝ) : Indep (step X' X a) Y := i'.indep_hn_step i 0 h a

theorem twisted_slopes_add_of_indep (D : ι → L.Div) (E : κ → L.Div) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (i : Indep (X'.prod X) (Y'.prod Y) := by indep) :
    HarderNarasimhanLattice.Adds (hn D) (hn E) (hn fun p => D p.1 + E p.2) X' X Y' Y (X'.tens Y ⊔ X.tens Y') (X.tens Y) := by
  obtain ⟨S, o, o'⟩ := i
  have W {X' X : L.Sub ι} {Y' Y : L.Sub κ} (h : HarderNarasimhanLattice.Pair (fun X => Bdl X ∧ On S X) X' X) (k : HarderNarasimhanLattice.Pair (fun Y => Bdl Y ∧ On Sᶜ Y) Y' Y) :=
    World.slopes_tens D E h.1.2 h.2.2 k.1.2 k.2.2 h.1.1 h.2.1 k.1.1 k.2.1 h.3 k.3
  have st {ι : Type} [Finite ι] (D : ι → L.Div) {S X' X} (h : HarderNarasimhanLattice.Pair (fun X : L.Sub ι => Bdl X ∧ On S X) X' X) :
      IsSubbundlePair X' X ∧ ∀ t, Bdl ((hn D).step X' X t) ∧ On S ((hn D).step X' X t) :=
    have q : IsSubbundlePair X' X := ⟨h.1.1, h.2.1, h.3⟩
    ⟨q, fun t => ⟨(hn D).step_mem q t, on_harderNarasimhan_step₂ D q h.1.2 h.2.2 t⟩⟩
  exact HarderNarasimhanLattice.Product.adds (m := tens) (A := fun X => Bdl X ∧ On S X) (B := fun Y => Bdl Y ∧ On Sᶜ Y)
    ⟨st D, st E, tens_inf_tens, fun h k => ⟨Bdl.tens h.1 k.1, Tensor.rk_tens h.2 k.2, World.deg_tens D E h.2 k.2 h.1 k.1⟩,
      fun h k => (W h k).1, fun s t h k => (W h k).2 s t⟩
    ⟨⟨h.1, by simpa using (On S).map (f := .fst) o⟩, ⟨h.2, by simpa using (On S).map (f := .snd) o⟩, h.3⟩
    ⟨⟨h'.1, by simpa using (On Sᶜ).map (f := .fst) o'⟩, ⟨h'.2, by simpa using (On Sᶜ).map (f := .snd) o'⟩, h'.3⟩

theorem twisted_slopes_add_pow_of_indep (D : ι → L.Div) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Q' Q) (i : Indep (X'.prod X) (Q'.prod Q) := by indep) :
    HarderNarasimhanLattice.Adds (hn D) (hn 0) (hn D) X' X Q' Q (X' ⊓ Q.pow ι ⊔ X ⊓ Q'.pow ι) (X ⊓ Q.pow ι) := by
  have p := twisted_slopes_add_of_indep D 0 h h' i
  rw [show (fun p : ι × Unit => D p.1 + (0 : Unit → L.Div) p.2) = fun p => D (Equiv.prodPUnit ι p) by simp] at p
  simpa only [reindex_sup, tens_unit] using p.alike (hn_scales_reindex_one (.prodPUnit ι) D p.pair).toAlike

/-- Predicate for tensor slopes02 used in `Adds.le`, `Adds.ge`. -/
abbrev Adds (X' X : L.Sub ι) (Y' Y : L.Sub κ) (Z' Z : L.Sub μ) : Prop := HarderNarasimhanLattice.Adds (hn 0) (hn 0) (hn 0) X' X Y' Y Z' Z

namespace Adds
variable (p : Adds X' X Y' Y Z' Z)
include p

theorem symm : Adds Y' Y X' X Z' Z := HarderNarasimhanLattice.Adds.symm p
theorem isSubbundlePair_tensor : IsSubbundlePair Z' Z := p.pair
theorem alike {U' U : L.Sub ν} (k : Alike Z' Z U' U 1) : Adds X' X Y' Y U' U := HarderNarasimhanLattice.Adds.alike p k
theorem slopes_eq : slopes Z' Z = slopes X' X ∗ slopes Y' Y := p.law_eq
theorem ht_eq : ht Z' - ht Z = (rk Y - rk Y') * (ht X' - ht X) + (rk X - rk X') * (ht Y' - ht Y) := by
  simpa only [deg_zero, neg_sub_neg] using p.degree_eq
theorem le (H : SlopesLe 0 X' X a) (H' : SlopesLe 0 Y' Y b) : SlopesLe 0 Z' Z (a + b) := HarderNarasimhanLattice.Adds.le p H H'
theorem ge (H : SlopesGe 0 X' X a) (H' : SlopesGe 0 Y' Y b) : SlopesGe 0 Z' Z (a + b) := HarderNarasimhanLattice.Adds.ge p H H'
theorem h0_eq (w : ℝ) : h0 Z' Z w = ∫ x, h0 Y' Y (x + w) ∂slopes X' X := HarderNarasimhanLattice.Adds.h0_eq p w
theorem h0_le (H : SlopesLe 0 X' X a) (w : ℝ) : h0 Z' Z w ≤ (rk X - rk X') * h0 Y' Y (a + w) := HarderNarasimhanLattice.Adds.h0_le p H w

theorem h0_le_add (a w : ℝ) : h0 Z' Z w ≤ (rk X - rk X') * h0 Y' Y (a + w) + h0 X' X (-a) * (rk Y - rk Y') := HarderNarasimhanLattice.Adds.h0_le_add p a w

theorem h0_le_split (H : SlopesLe 0 X' X b) (a w : ℝ) :
    h0 Z' Z w ≤ (rk X - rk X') * h0 Y' Y (a + w) + (slopes X' X).real (.Ioi a) * h0 Y' Y (b + w) := HarderNarasimhanLattice.Adds.h0_le_split p H a w

theorem alike_right (n' : Neutral X') (n : Neutral X) : Alike Y' Y Z' Z (rk X - rk X') :=
  p.alike_of_constant (slopesLe_neutral n' X) (slopesGe_neutral n X')
theorem alike_left (n' : Neutral Y') (n : Neutral Y) : Alike X' X Z' Z (rk Y - rk Y') := p.symm.alike_right n' n

end Adds

theorem adds_tens (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (i : Indep (X'.prod X) (Y'.prod Y) := by indep) :
    Adds X' X Y' Y (X'.tens Y ⊔ X.tens Y') (X.tens Y) := by
  have p := twisted_slopes_add_of_indep 0 0 h h' i
  rwa [show (fun p : ι × κ => (0 : ι → L.Div) p.1 + (0 : κ → L.Div) p.2) = 0 from funext fun _ => add_zero 0] at p

theorem adds_tens_sub (h : IsSubbundlePair X' X) (h' : Bdl Y) (i : Indep (X'.prod X) Y := by indep) : Adds X' X ⊥ Y (X'.tens Y) (X.tens Y) := by
  simpa using adds_tens h (isSubbundlePair_bot h') ((Apart _).prod (Apart _).bot i.symm.apart).symm

theorem adds_sub_tens (h : Bdl X) (h' : IsSubbundlePair Y' Y) (i : Indep X (Y'.prod Y) := by indep) : Adds ⊥ X Y' Y (X.tens Y') (X.tens Y) := by
  simpa using adds_tens (isSubbundlePair_bot h) h' ((Apart _).prod (Apart _).bot i.apart)

theorem adds_tens_quot (h : Bdl X) (h' : Bdl Y) (i : Indep X Y := by indep) : Adds X ⊤ Y ⊤ (X.left κ ⊔ Y.right ι) ⊤ := by
  simpa using adds_tens (isSubbundlePair_top h) (isSubbundlePair_top h')

theorem adds_pow (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Q' Q) (i : Indep (X'.prod X) (Q'.prod Q) := by indep) :
    Adds X' X Q' Q (X' ⊓ Q.pow ι ⊔ X ⊓ Q'.pow ι) (X ⊓ Q.pow ι) := twisted_slopes_add_pow_of_indep 0 h h' i

theorem adds_pow_sub (h : IsSubbundlePair X' X) (h' : Bdl Q) (i : Indep (X'.prod X) Q := by indep) : Adds X' X ⊥ Q (X' ⊓ Q.pow ι) (X ⊓ Q.pow ι) := by
  simpa using adds_pow h (isSubbundlePair_bot h') ((Apart _).prod (Apart _).bot i.symm.apart).symm

theorem adds_pow_quot (h : IsSubbundlePair X' X) (h' : Bdl Q) (i : Indep (X'.prod X) Q := by indep) : Adds X' X Q ⊤ (X' ⊔ X ⊓ Q.pow ι) X := by
  simpa using adds_pow h (isSubbundlePair_top h') ((Apart _).prod i.symm.apart (Apart _).top).symm

theorem ht_sup_pow (h : Bdl X) (h' : Bdl Q) (i : Indep X Q := by indep) : ht (X ⊔ Q.pow ι) = (1 - rk Q) * ht X + (Nat.card ι - rk X) * ht Q := by
  simpa using (adds_pow_quot (isSubbundlePair_top h) h').ht_eq

theorem adds_layer (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Q' Q) (i : Indep (X'.prod X) (Q'.prod Q) := by indep) :
    Adds X' X Q' Q (Q'.pow ι ⊔ X' ⊓ Q.pow ι) (Q'.pow ι ⊔ X ⊓ Q.pow ι) := by
  obtain ⟨S, o, o'⟩ := i
  have o1 := (On S).map (f := .fst) o; have o2 := (On S).map (f := .snd) o
  have o3 := (On Sᶜ).map (f := .fst) o'; have o4 := (On Sᶜ).map (f := .snd) o'
  simp only [map_fst_prod, map_snd_prod] at o1 o2 o3 o4
  have p := adds_pow h h' ⟨S, o, o'⟩
  have p1 := adds_pow (isSubbundlePair_top h.1) h' ⟨S, by in_class, o'⟩
  have p2 := adds_pow (isSubbundlePair_top h.2) h' ⟨S, by in_class, o'⟩
  simp only [top_inf_eq, sup_comm _ (Q'.pow ι)] at p1 p2
  have l := h.3
  have l' := (h'.pow ι).3
  have e : X ⊓ Q.pow ι ⊔ (Q'.pow ι ⊔ X' ⊓ Q.pow ι) = Q'.pow ι ⊔ X ⊓ Q.pow ι := by order
  refine p.alike (alike_of_sup_inf p.isSubbundlePair_tensor ⟨p1.isSubbundlePair_tensor.1, p2.isSubbundlePair_tensor.1, by gcongr⟩ e (eq_of_le_of_rk_le (by order) ?_).symm
    (by linarith [p.ht_eq, p1.ht_eq, p2.ht_eq]))
  have := rk_sup_add_inf (X ⊓ Q.pow ι) (Q'.pow ι ⊔ X' ⊓ Q.pow ι)
  rw [e] at this; linarith [p.rk_eq, p1.rk_eq, p2.rk_eq]

theorem adds_sup_pow (h : IsSubbundlePair X' X) (h' : Bdl Q) (i : Indep (X'.prod X) Q := by indep) : Adds X' X Q ⊤ (X' ⊔ Q.pow ι) (X ⊔ Q.pow ι) := by
  simpa [sup_comm (Q.pow ι)] using adds_layer h (isSubbundlePair_top h') ((Apart _).prod i.symm.apart (Apart _).top).symm

theorem adds_inf (h : IsSubbundlePair R' R) (h' : IsSubbundlePair Q' Q) (i : Indep (R'.prod R) (Q'.prod Q) := by indep) : Adds R' R Q' Q (R' ⊓ Q ⊔ R ⊓ Q') (R ⊓ Q) := by
  simpa using adds_pow h h' i

theorem adds_sub_sub (h : Bdl R) (h' : Bdl Q) (i : Indep R Q := by indep) : Adds ⊥ R ⊥ Q ⊥ (R ⊓ Q) := by
  simpa using adds_inf (isSubbundlePair_bot h) (isSubbundlePair_bot h')

theorem adds_quot_quot (h : Bdl R) (h' : Bdl Q) (i : Indep R Q := by indep) : Adds R ⊤ Q ⊤ (R ⊔ Q) ⊤ := by
  simpa using adds_inf (isSubbundlePair_top h) (isSubbundlePair_top h')

theorem Indep.ht_sup (i : Indep R Q) (h : Bdl R) (h' : Bdl Q) : ht (R ⊔ Q) = (1 - rk Q) * ht R + (1 - rk R) * ht Q := by
  simpa using ht_sup_pow h h' i

theorem hn_scales_inf_pow_of_neutral (D : ι → L.Div) (h : IsSubbundlePair X' X) (n : Neutral Q) (i : Indep (X'.prod X) Q := by indep) :
    HarderNarasimhanLattice.Alike (hn D) (hn D) X' X (X' ⊓ Q.pow ι) (X ⊓ Q.pow ι) (rk Q) := by
  simpa using (twisted_slopes_add_pow_of_indep D h (isSubbundlePair_bot n.1) ((Apart _).prod (Apart _).bot i.symm.apart).symm).symm.alike_of_constant
    (slopesLe_bot Q) (slopesGe_neutral n ⊥)

theorem alike_inf_pow (h : IsSubbundlePair X' X) (n : Neutral Q) (i : Indep (X'.prod X) Q := by indep) : Alike X' X (X' ⊓ Q.pow ι) (X ⊓ Q.pow ι) (rk Q) :=
  hn_scales_inf_pow_of_neutral 0 h n i

theorem alike_tens (h : IsSubbundlePair X' X) (n : Neutral Y) (i : Indep (X'.prod X) Y := by indep) : Alike X' X (X'.tens Y) (X.tens Y) (rk Y) := by
  simpa using (adds_tens_sub h n.1 i).alike_left Neutral.bot n

theorem alike_tens' (n : Neutral X) (h : IsSubbundlePair Y' Y) (i : Indep X (Y'.prod Y) := by indep) : Alike Y' Y (X.tens Y') (X.tens Y) (rk X) := by
  simpa using (adds_sub_tens n.1 h i).alike_right Neutral.bot n

theorem alike_left (κ : Type) [Finite κ] (h : IsSubbundlePair X' X) : Alike X' X (X'.left κ) (X.left κ) (Nat.card κ) := by
  simpa using alike_tens (κ := κ) h Neutral.top .top_right
theorem alike_right (κ : Type) [Finite κ] (h : IsSubbundlePair X' X) : Alike X' X (X'.right κ) (X.right κ) (Nat.card κ) := by
  simpa using alike_tens' (ι := κ) Neutral.top h .top_left
theorem alike_pow (κ : Type) [Finite κ] (h : IsSubbundlePair Q' Q) : Alike Q' Q (Q'.pow κ) (Q.pow κ) (Nat.card κ) := by
  simpa only [← pow_eq_right, one_mul] using (alike_right κ h).trans (alike_reindex (.prodPUnit κ) (alike_right κ h).target)

theorem step_tens (h : IsSubbundlePair X' X) (n : Neutral Y) (a : ℝ) (i' : Indep X' Y := by indep) (i : Indep X Y := by indep) :
    step (X'.tens Y) (X.tens Y) a = (step X' X a).tens Y := by
  have j := i'.step i h a
  refine (alike_tens h n).step_eq_of (Bdl.tens (bundle_step h a) n.1) (tens_mono (le_step h a) le_rfl) (tens_mono (step_le h a) le_rfl) ?_ ?_ <;>
    simp only [deg_zero, hn_zero_step_eq_step, rk_tens j, rk_tens i', ht_tens (bundle_step h a) n.1 j, ht_tens h.1 n.1 i', n.2] <;> ring

theorem step_inf_pow (h : IsSubbundlePair X' X) (n : Neutral Q) (a : ℝ) (i' : Indep X' Q := by indep) (i : Indep X Q := by indep) :
    step (X' ⊓ Q.pow ι) (X ⊓ Q.pow ι) a = step X' X a ⊓ Q.pow ι := by
  simp only [← tens_unit, step_reindex (h.tens (.refl n.1)), step_tens h n a]

theorem step_left (h : IsSubbundlePair X' X) (a : ℝ) : step (X'.left κ) (X.left κ) a = (step X' X a).left κ := by
  simpa using step_tens (κ := κ) h Neutral.top a
theorem step_right (h : IsSubbundlePair X' X) (a : ℝ) : step (X'.right κ) (X.right κ) a = (step X' X a).right κ :=
  have := Fintype.ofFinite κ; step_pi (fun _ => h) a
theorem step_pow (h : IsSubbundlePair Q' Q) (a : ℝ) : step (Q'.pow κ) (Q.pow κ) a = (step Q' Q a).pow κ := by
  simp only [pow_eq_right, step_reindex (alike_right κ h).target, step_right h]

end GaussianFoundations
