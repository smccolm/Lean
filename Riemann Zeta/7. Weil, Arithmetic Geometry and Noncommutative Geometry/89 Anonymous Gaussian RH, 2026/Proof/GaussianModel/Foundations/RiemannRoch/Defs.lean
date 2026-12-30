-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.GeneratedClasses
import GaussianModel.Foundations.Sites.PermutationStableClasses
import GaussianModel.Foundations.Slopes.SubquotientSlopes
import GaussianModel.Foundations.Sheaves.Supports
import GaussianModel.Foundations.Sheaves.Slopes.Defs

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf
variable {L : Lin} [World L] {I : Type*}

/-- Structure for riemann roch with fields `ample`, `neutral`. See `Fibres.sharp`. -/
structure Constants (L : Lin) [World L] extends Class L where
  ample : toClass.Ample
  neutral {ι : Type} [Finite ι] {X : L.Sub ι} : toClass X → Neutral X

instance : CoeFun (Constants L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨fun C => @Class.Mem _ C.toClass⟩

/-- Predicate for riemann roch used in `Class.HasSteps.perm`, `Class.stepClosure_le`. -/
def Class.HasSteps (P : Class L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y' Y : L.Sub ι⦄, IsSubbundlePair Y' Y → P Y' → P Y → ∀ a, P (step Y' Y a)

/-- `sInf {Q | P ≤ Q ∧ Q.Closed ∧ Q.HasSteps}`, as used in `Class.le_stepClosure`, `Class.stepClosure_le`. -/
def Class.stepClosure (P : Class L) : Class L := sInf {Q | P ≤ Q ∧ Q.Closed ∧ Q.HasSteps}

namespace Constants
variable (C : Constants L) (A : I → L.Sub Unit)

/-- Construction for riemann roch used in `Constants.expr_le`, `Constants.expr_copy`. -/
def expr : Class L := C.adjoin fun p : Equiv.Perm Site × I => perm p.1 (A p.2)

/-- `(C.expr A).closure`, as used in `Constants.algebraic_le`, `Constants.algebraic_copy`. -/
def algebraic : Class L := (C.expr A).closure

/-- `(C.algebraic A).stepClosure`, as used in `Constants.regular_le`, `Constants.regular_sat`. -/
def regular : Class L := (C.algebraic A).stepClosure

/-- `images (C.regular A)`, as used in `Constants.sheaves_mul`, `Constants.sheaves_move`. -/
def sheaves [Core L] : Class (Core.lin L) := images (C.regular A)

/-- `C.sheaves A ⊓ Lies Sᶜ`, as used in `Constants.sheavesOff_eq`, `Constants.sheavesOff_iff`. -/
def sheavesOff [Moves L] (S : Set Site) : Class (Core.lin L) := C.sheaves A ⊓ Lies Sᶜ

end Constants

/-- `.extend (Fin.castLE h)`, as used in `Mat.widen_app`, `Mat.widen_self`. -/
def Mat.widen {j k : ℕ} (h : j ≤ k) : Mat (Fin j) (Fin k) := .extend (Fin.castLE h)

/-- Structure for riemann roch with fields including `sites`, `countable`, `T`, `Γ`. See `Sections.exc_weightedSections_map_le_H1`. -/
structure Sections [Sheaves L] (C : Constants L) (A : I → L.Sub Unit) where
  /-- Field of `Sections` used by `Sections.copy_sites`, `Sections.restrict_sites`. -/
  sites : Set Site
  countable : sites.Countable
  /-- Field of `Sections` used by `Sections.T_nat`, `Sections.T_self`. -/
  T (k : ℕ) (w : ℝ) : L.Sub (Fin k)
  /-- Field of `Sections` used by `Sections.on_Γ`, `Sections.rk_Γ`. -/
  Γ {ι : Type} [Finite ι] (k : ℕ) (F : L.Sheaf ι) : L.Sub (Fin k × ι)
  const_T (k w) : C (T k w)
  on_T (k w) : On sites (T k w)
  T_mono (k) : Monotone (T k)
  rk_T {k : ℕ} {w : ℝ} : 0 ≤ w → w ≤ k → rk (T k w) = w
  map_T {j k : ℕ} (h : j ≤ k) {w : ℝ} : w ≤ j → (T j w).map (.widen h) = T k w
  const_Γ {ι : Type} [Finite ι] (k) (F : L.Sheaf ι) : C (Γ k F)
  Γ_move {ι : Type} [Finite ι] (k) {g : Equiv.Perm Site} (F : L.Sheaf ι) : (∀ s ∈ sites, g s = s) → Γ k (move g F) = perm g (Γ k F)
  Γ_inf {ι : Type} [Finite ι] (k) {F G : L.Sheaf ι} : C.sheavesOff A sites F → C.sheavesOff A sites G → Γ k (F ⊓ G) = Γ k F ⊓ Γ k G
  Γ_comap {ι κ : Type} [Finite ι] [Finite κ] (k) (f : Mat κ ι) {F : L.Sheaf ι} :
    C.sheavesOff A sites F → Γ k (F.comap f) = (Γ k F).comap (f.right (Fin k))
  Γ_const {ι : Type} [Finite ι] (k) {X : L.Sub ι} : C X → On sitesᶜ X → Γ k (sheaf X) = X.right (Fin k)
  comap_widen {ι : Type} [Finite ι] {j k : ℕ} (h : j ≤ k) (F : L.Sheaf ι) : (Γ k F).comap ((Mat.widen h).left ι) = Γ j F
  rk_inf_T {ι : Type} [Finite ι] {k : ℕ} {w : ℝ} {F : L.Sheaf ι} :
    C.sheavesOff A sites F → 0 ≤ w → w ≤ k → rk (Γ k F ⊓ (T k w).left ι) = H0 ⊥ F w
  generation {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {k : ℕ} {w w' : ℝ} {F : L.Sheaf ι} :
    C.sheavesOff A sites F → 0 ≤ w → w ≤ w' → w' ≤ k →
    (w' - w) * rk ((sat F).map f) - H1 ⊥ F w ≤ exc ((Γ k F ⊓ (T k w').left ι).map (f.right (Fin k))) ((T k w).left κ)

/-- `C.sheavesOff A σ.sites`, as used in `Sections.rk_Γ`, `Sections.rk_Γw`. -/
abbrev Sections.Dom [Sheaves L] {C : Constants L} {A : I → L.Sub Unit} (σ : Sections C A) : Class (Core.lin L) := C.sheavesOff A σ.sites

end GaussianFoundations
