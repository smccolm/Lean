-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Gear.Load
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Flow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Spec

/-!
# One configuration with tilt
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

open Matrix

variable {G : Ac.{0}} [Abel G] [Space G] {X : G} {n : Type} [Fintype n]
    [Division] [TorsionData] [Phases]
variable {I J : Type} [Fintype I] [Fintype J]

/-- Data for a flight. -/
structure Station (b : Bundle n X) (I J : Type) [Fintype I] [Fintype J] where
  /-- Field of `Station` with type `Gear b`. See `FundamentalCurve.Hull.Cross.Station.late`, `FundamentalCurve.Hull.Cross.Station.connect`. -/
  gear : Gear b
  /-- Field of `Station` with type `Config I J`. See `FundamentalCurve.Hull.Cross.Station.connect`, `FundamentalCurve.Hull.Cross.Station.entersJ`. -/
  cfg : Config I J
  /-- Field of `Station` with type `Mat`. See `FundamentalCurve.Hull.Cross.Station.degree`, `FundamentalCurve.Hull.Cross.Station.entersJ`. -/
  B₀ : Mat
  /-- Field of `Station` with type `Mat`. See `FundamentalCurve.Hull.Cross.Station.early`, `FundamentalCurve.Hull.Cross.Station.degree`. -/
  B : Mat
  /-- Field of `Station` with type `Keys n`. See `FundamentalCurve.Hull.Cross.Station.late`, `FundamentalCurve.Hull.Cross.Station.costJ`. -/
  L : Keys n
  full : Full L
  formula : B = B₀ + toll L b.T
  ok : cfg.OK B

namespace Station

variable {b : Bundle n X} (s : Station b I J)

/-- In station, `A` denotes `s.gear.A`. See `FundamentalCurve.Hull.Cross.Station.kerJ`, `FundamentalCurve.Hull.Cross.Station.late`. -/
abbrev A := s.gear.A
/-- In station, `pos` denotes `s.cfg.pos j`. See `FundamentalCurve.Hull.Cross.Station.entersP`, `FundamentalCurve.Hull.Cross.Station.piP`. -/
abbrev pos (j) := s.cfg.pos j
/-- In station, `neg` denotes `s.cfg.neg k`. See `FundamentalCurve.Hull.Cross.Station.entersJ`, `FundamentalCurve.Hull.Cross.Station.comp_right`. -/
abbrev neg (k) := s.cfg.neg k
/-- In station, `left` denotes `(s.pos j).left s.B 0 (mp s.L)`. See `FundamentalCurve.Hull.Cross.Station.costP`, `FundamentalCurve.Hull.Cross.Station.countP`. -/
abbrev left (j) := (s.pos j).left s.B 0 (mp s.L)
/-- In station, `right` denotes `(s.neg k).right s.B 0 (mp s.L)`. See `FundamentalCurve.Hull.Cross.Station.costJ`, `FundamentalCurve.Hull.Cross.Station.countJ`. -/
abbrev right (k) := (s.neg k).right s.B 0 (mp s.L)
/-- In station, `test` denotes `(s.neg k).testSide s.B 0 (mp s.L)`. See `FundamentalCurve.Hull.Cross.Station.kerJ`, `FundamentalCurve.Hull.Cross.Station.shortJ`. -/
abbrev test (k) := (s.neg k).testSide s.B 0 (mp s.L)
/-- In station, `P` denotes `sampleP s.cfg s.B₀ s.L b.scanner j`. See `FundamentalCurve.Hull.Cross.Station.late`, `FundamentalCurve.Hull.Cross.Station.early`. -/
abbrev P (j) := sampleP s.cfg s.B₀ s.L b.scanner j
/-- In station, `Jcut` denotes `sampleJ s.cfg s.B₀ s.L b.scanner k`. See `FundamentalCurve.Hull.Cross.Station.kerJ`, `FundamentalCurve.Hull.Cross.Station.late`. -/
abbrev Jcut (k) := sampleJ s.cfg s.B₀ s.L b.scanner k
/-- In station, `cost` denotes `rates s.cfg s.B`. See `FundamentalCurve.Hull.Cross.Station.late`, `FundamentalCurve.Hull.Cross.Station.costJ`. -/
abbrev cost := rates s.cfg s.B

lemma move_loc (r : Batch I J) i j :
    along (r.dir ᵥ* s.L) (r.base i ᵥ* mp s.L) (r.panel.pt j) =
      move s.L r (i,j) := by
  simpa [mulVec_transpose,move,Batch.loc,mp_transpose] using
    (along_pull s.Lᵀ r.dir (r.base i) (r.panel.pt j)).symm

lemma vp_row (p : Dir) :
    vp p ᵥ* mp s.L = vp (p ᵥ* s.L) := by
  simpa [mulVec_transpose,mp_transpose] using (vp_mulVec s.Lᵀ p).symm

lemma notNull {r : Batch I J} {B} (h : r.OK B) : r.dir ᵥ* s.L ≠ 0 := by
  intro e
  have := h.positive
  rw [s.full _ e] at this
  simp [deg] at this

lemma degree (p : Dir) :
    deg s.B₀ p + deg b.T (p ᵥ* s.L) = deg s.B p := by
  rw [s.formula,deg_add]
  simpa [mulVec_transpose,toll] using congrArg (deg s.B₀ p + ·) (deg_pull b.T s.Lᵀ p).symm

lemma twist_total (p : Dir) (a) :
    twist s.B₀ 0 p a + twist b.T 0 (p ᵥ* s.L) (a ᵥ* mp s.L) = twist s.B 0 p a := by
  have h := twist_add s.B₀ (toll s.L b.T) 0 0 p a
  rw [add_zero] at h
  rw [s.formula,h]
  simpa [mulVec_transpose,toll,mp_transpose] using
    congrArg (twist s.B₀ 0 p a + ·) (twist_pull b.T s.Lᵀ 0 p a).symm

lemma entersP (j) :
    Enters b (plusQuery s.cfg s.B₀ s.L j) ((s.pos j).dir ᵥ* s.L)
      (s.left j) (s.pos j).panel (move s.L (s.pos j)) where
  ne := s.notNull (s.ok.pos j)
  probe _ := rfl
  pts _ := rfl
  loc := s.move_loc _
  row := s.vp_row _
  degree _ := s.degree _
  twist _ := s.twist_total ..
  panel := (s.ok.pos j).panel
  stripe := (s.ok.pos j).left_good ..

lemma entersJ (k) :
    Enters b (minusQuery s.cfg s.B₀ s.L k) ((s.neg k).dir ᵥ* s.L)
      (s.right k) (s.neg k).panel (move s.L (s.neg k)) where
  ne := s.notNull (s.ok.neg k)
  probe _ := rfl
  pts _ := rfl
  loc := s.move_loc _
  row := (Batch.right_row ..).trans (s.vp_row _)
  degree i := by simp [Query.actual,minusQuery,right,neg,Batch.right_d,add_assoc,s.degree]
  twist i := by simp [Bundle.twistAt,minusQuery,right,neg,Batch.right_u,add_assoc,s.twist_total]
  panel := (s.ok.neg k).panel
  stripe := (s.ok.neg k).right_good ..

lemma comp_right (k) : (s.right k).comp (s.neg k).panel = s.test k :=
  Stripe.comp_comp ..

end Station

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
