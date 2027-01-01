-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Station

/-!
Signals at the station.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

/-- In reeds, `right` denotes `(r.flight n i s).right (x.wire (i,s,none)) (t.ink i)`. See `ArithmeticIntersections.Measurements.Mask.Run.Z_eq`, `ArithmeticIntersections.Measurements.Mask.Run.live_right`. -/
def right (i : I) (s : Bool) : Signal p L :=
  (r.flight n i s).right (x.wire (i,s,none)) (t.ink i)

/-- In reeds, `Z` denotes `VCut.X (x.wire (i,true,none)) + t.ink i + VCut.X (x.wire (i,false,none))`. See `ArithmeticIntersections.Measurements.Mask.Run.Z_eq`, `ArithmeticIntersections.Measurements.Mask.Run.Z_poly`. -/
def Z (i : I) : Signal p L :=
  VCut.X (x.wire (i,true,none)) + t.ink i + VCut.X (x.wire (i,false,none))

lemma Z_eq (i) : x.Z i = x.right i true - x.right i false := by
  simp [Z,right,VCut.right,x.long.sign]

/-- In reeds, `U` denotes `VCut.X (x.wire (i,s,some j))`. See `ArithmeticIntersections.Measurements.Mask.Run.live_U`, `ArithmeticIntersections.Measurements.Mask.Run.small_U`. -/
def U (i : I) (s : Bool) (j : J) : Signal p L :=
  VCut.X (x.wire (i,s,some j))

/-- In reeds, `V` denotes `x.Z i - ∑ s, ∑ j, x.U i s j`. See `ArithmeticIntersections.Measurements.Mask.Run.V_poly`, `ArithmeticIntersections.Measurements.Mask.Run.live_V`. -/
def V (i : I) : Signal p L :=
  x.Z i - ∑ s, ∑ j, x.U i s j

/-- In reeds, `G` denotes `MvPolynomial.aeval x.V (t.gauge i)`. See `ArithmeticIntersections.Measurements.Mask.Run.G_poly`, `ArithmeticIntersections.Measurements.Mask.Run.affine`. -/
def G (i : I) : Signal p L := MvPolynomial.aeval x.V (t.gauge i)

variable (B : ℝ)

lemma live_right (i s) : (x.station B).Live 0 (x.right i s) :=
  (x.flew B i s).live_right (x.station_good B) le_rfl (x.long.good i s).hi

lemma live_Z (i) : (x.station B).Live 0 (x.Z i) :=
  x.Z_eq i ▸ (x.live_right ..).sub (x.live_right ..)

lemma live_U (i s j) : (x.station B).Live 0 (x.U i s j) :=
  (x.strip_good B).live_over x.good (x.fresh B) (i,s,j) ((x.strip_good B).active _)
lemma live_V (i) : (x.station B).Live 0 (x.V i) :=
  (x.live_Z ..).sub (Finset.univ.sum_induction _ _
    (fun _ _ => Kit.Live.add) Kit.live_zero (fun _ _ =>
      Finset.univ.sum_induction _ _ (fun _ _ => Kit.Live.add) Kit.live_zero (fun _ _ =>
        x.live_U ..)))

lemma live_G (i) : (x.station B).Live 0 (x.G i) := by
  unfold G
  induction t.gauge i using MvPolynomial.induction_on with
  | C _ => rw [MvPolynomial.aeval_C]; exact Kit.live_C _
  | add _ _ h h' => rw [map_add]; exact h.add h'
  | mul_X _ _ h => rw [map_mul,MvPolynomial.aeval_X]; exact h.mul (x.live_V ..)

open MvPolynomial
lemma Z_poly (i l) : x.Z i l = rename x.wire (t.Z J l i) := by
  simp [Z,Tape.Z,Tape.ink,VCut.X]

lemma V_poly (i l) : x.V i l = rename x.wire (t.V J l i) := by
  simp [V,Tape.V,Z_poly,U,VCut.X,Finset.sum_apply]

lemma G_poly (i l) : x.G i l = rename x.wire (t.special J l i) := by
  unfold G Tape.special
  induction t.gauge i using MvPolynomial.induction_on with
  | C _ => rw [aeval_C,eval₂Hom_C,rename_C]; rfl
  | add _ _ h h' => rw [map_add,Pi.add_apply,h,h',map_add,map_add]
  | mul_X _ _ h => simp [h,V_poly]

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
