-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.Height
import GaussianModel.Foundations.Classes.GeneratedClasses
import GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' : Lin} {ι κ α : Type} [Finite ι] [Finite κ]

/-- Conditions for reduction with fields `nonneg`, `pos`. See `distAt_eq`. -/
structure PosDiv [Ranked L] [Degrees L] (V : L.Div) : Prop where
  nonneg : 0 ≤ V
  pos : 0 < ddeg V

theorem PosDiv.smul [Ranked L] [Degrees L] {V : L.Div} (h : PosDiv V) {t : ℝ} (p : 0 < t) : PosDiv (t • V) :=
  ⟨fun x => mul_nonneg p.le (h.nonneg x), by simpa using mul_pos p h.pos⟩

/-- Construction for reduction used in `Reduction.Images.rk_tens`, `Reduction.exists_reduction`. -/
def Reduction.spanned [Ranked L'] (φ : Lax L L') (P : Class L) : Class L' :=
  sInf {Q | Q.Closed ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → Q (φ X)}

/-- Structure for reduction with fields including `lin`, `complete`, `red`, `rk_map_red`. See `On.redOn`. -/
class Reductions (L : Lin) [World L] where
  /-- Field of `Reductions` used by `On.redOn`, `distAt_eq`. -/
  lin : L.Div → Lin
  /-- Field of `Reductions` used by `On.redOn`, `distAt_eq`. -/
  [ranked (V) : Ranked (lin V)]
  complete (V) : Complete (lin V)
  red (V) : Spec L (lin V)
  rk_map_red {ι κ : Type} [Finite ι] [Finite κ] {V} (h : PosDiv V) (f : Mat ι κ) (X : L.Sub ι) :
    rk ((red V X).map f) = lenAt V f X / ddeg V
  rk_map_red_of_not {ι κ : Type} [Finite ι] [Finite κ] {V} (h : ¬PosDiv V) (f : Mat ι κ) (X : L.Sub ι) :
    rk ((red V X).map f) = rk (X.map f)
  rk_tens_red {ι κ : Type} [Finite ι] [Finite κ] {V S} {Z : (lin V).Sub ι} {Y : L.Sub κ} :
    Reduction.spanned (red V).toLax (On S) Z → On Sᶜ Y → rk (Z.tens (red V Y)) = rk Z * rk Y

export Reductions (red rk_map_red rk_map_red_of_not rk_tens_red)
/-- Reduction of a subspace at a divisor, exported from `Reductions.red`. -/
add_decl_doc red

variable [World L] [Reductions L] {V : L.Div}

/-- `Reductions.lin V`, as used in `On.redOn`, `RedOn.closed`. -/
abbrev Red (V : L.Div) : Lin := Reductions.lin V

instance : Ranked (Red V) := Reductions.ranked V
instance : Complete (Red V) := Reductions.complete V

/-- `Reduction.spanned (red V).toLax (On S)`, as used in `On.redOn`, `RedOn.closed`. -/
abbrev RedOn (V : L.Div) (S : Set Site) : Class (Red V) := Reduction.spanned (red V).toLax (On S)

theorem On.redOn {S : Set Site} {X : L.Sub ι} (h : On S X) : RedOn V S (red V X) := fun _ m => m.2 h
theorem RedOn.closed (S : Set Site) : (RedOn V S).Closed := by
  rw [RedOn, Reduction.spanned, sInf_eq_iInf']; exact Class.closed_iInf fun Q => Q.2.1

section
variable (h : PosDiv V) (X Y Z : L.Sub ι)
include h

theorem distAt_eq : distAt V X Y = dist (red V X) (red V Y) := by
  rw [distAt, mul_div_assoc, ← rk_map_red h, Lax.map_prod, ← Lin.Sub.sup_eq_map, rk_sup_eq_dist]; simp; ring

theorem distAt_nonneg : 0 ≤ distAt V X Y := by simp [distAt_eq h]
theorem distAt_self : distAt V X X = 0 := by simp [distAt_eq h]
theorem distAt_comm : distAt V X Y = distAt V Y X := by simp [distAt_eq h, dist_comm]
theorem distAt_triangle : distAt V X Z ≤ distAt V X Y + distAt V Y Z := by simp [distAt_eq h, dist_triangle]
theorem distAt_le_dist : distAt V X Y ≤ dist X Y := distAt_eq h X Y ▸ (red V).dist_le X Y

theorem abs_distAt_sub_le (X' Y' : L.Sub ι) : |distAt V X Y - distAt V X' Y'| ≤ dist X X' + dist Y Y' := by
  rw [distAt_eq h, distAt_eq h]; exact (dist_dist_dist_le ..).trans (add_le_add ((red V).dist_le ..) ((red V).dist_le ..))

theorem distAt_reindex (e : ι ≃ κ) : distAt V (X.reindex e) (Y.reindex e) = distAt V X Y := by simp [distAt_eq h]
theorem distAt_prod (X' Y' : L.Sub κ) : distAt V (X.prod X') (Y.prod Y') = distAt V X Y + distAt V X' Y' := by simp [distAt_eq h]
theorem distAt_pi [Fintype α] (X Y : α → L.Sub ι) : distAt V (pi X) (pi Y) = ∑ a, distAt V (X a) (Y a) := by simp [distAt_eq h]
theorem distAt_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (X Y : ∀ a, L.Sub (ι a)) :
    distAt V (sigma X) (sigma Y) = ∑ a, distAt V (X a) (Y a) := by simp [distAt_eq h]
theorem distAt_left : distAt V (X.left κ) (Y.left κ) = Nat.card κ * distAt V X Y := by simp [distAt_eq h]
theorem distAt_right : distAt V (X.right κ) (Y.right κ) = Nat.card κ * distAt V X Y := by simp [distAt_eq h]
theorem distAt_pow (Q Q' : L.Sub Unit) : distAt V (Q.pow κ) (Q'.pow κ) = Nat.card κ * distAt V Q Q' := by simp [distAt_eq h]

end
end GaussianFoundations
