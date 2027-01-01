-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Reeds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Canvas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Wind

/-!
The mask canvas over a sequence of runs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : ℕ → LocalScene p N} {rte : Wind.Route}

/-- Data for reel with fields `x`. See `ArithmeticIntersections.Measurements.Mask.verify`, `ArithmeticIntersections.Measurements.Mask.Reel.hr`. -/
structure Reel (r : Config I J W) (t : Tape I L (QpBar p)) (a : Apt N)
    (rte : Wind.Route) (c : ℕ → LocalScene p N) where
  /-- Field of `Reel` with type `Run r t a (c k) (rte.m k) (rte.n k)`. See `ArithmeticIntersections.Measurements.Mask.Reel.V_eq`, `ArithmeticIntersections.Measurements.Mask.Reel.Z_eq`. -/
  x (k) : Run r t a (c k) (rte.m k) (rte.n k)

namespace Reel

variable (X : Reel r t a rte c)

include X in
lemma hr : r.Valid := (X.x 0).hr
include X in
lemma ht : t.Valid r.h := (X.x 0).ht

/-- Construction for reel used in `ArithmeticIntersections.Measurements.Mask.Reel.V_eq`, `ArithmeticIntersections.Measurements.Mask.Reel.Z_eq`. -/
def page : Canvas p L I J where
  Z i k := (X.x k).Z i
  U i s j k := (X.x k).U i s j

lemma V_eq (k i) : X.page.V i k = (X.x k).V i := by
  simp [Canvas.V,page,Run.V,Finset.sum_apply]

end Reel

namespace Reel

/-- Construction for reel used in `ArithmeticIntersections.Measurements.Mask.Reel.pad_eq`, `ArithmeticIntersections.Measurements.Mask.Reel.station_eq`. -/
def core (D : Stage p N (.fixed L)) (X : Reel r t a rte D.c) : World D where
  k k := (X.x k).core
  good := .of_forall fun k => (X.x k).good

/-- Construction for reel used in `ArithmeticIntersections.Measurements.Mask.Reel.dock`, `ArithmeticIntersections.Measurements.Mask.Reel.afford`. -/
def station (D : Stage p N (.fixed L)) (X : Reel r t a rte D.c) (B : ℝ) : World D where
  k k := (X.x k).station B
  good := .of_forall fun k => (X.x k).station_good B

variable {D : Stage p N (.fixed L)} {X : Reel r t a rte D.c} {w : World D} {B : ℝ}

/-- Conditions for reel with fields `span`, `le`. See `ArithmeticIntersections.Measurements.Mask.Reel.dock`, `ArithmeticIntersections.Measurements.Mask.Reel.pad_eq`. -/
structure Docked (w : World D) (X : Reel r t a rte D.c) (B : ℝ) : Prop where
  span : Tendsto rte.n D.U atTop
  le : X.station D B ≤ w

lemma Docked.core (h : X.Docked w B) : X.core D ≤ w :=
  le_trans (b := X.station D B) (.of_forall fun k => (X.x k).core_station _) h.le

lemma Docked.extend (h : X.Docked w B) {v : World D} (hs : w ≤ v) : X.Docked v B :=
  ⟨h.span,h.le.trans hs⟩

lemma dock (hu : D.U = Wind.mix) (hs : X.station D B ≤ w) : X.Docked w B :=
  ⟨hu.symm ▸ rte.span, hs⟩

end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
