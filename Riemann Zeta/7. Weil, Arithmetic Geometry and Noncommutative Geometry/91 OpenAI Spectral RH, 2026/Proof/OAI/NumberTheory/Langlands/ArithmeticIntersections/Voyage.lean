-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Conductor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HNSection

/-!
# Arithmetic realization of a conductor, interface for Q:realize
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith LMS

section
variable [CompletionTheory.{0}] [HaveCanSpec]
  {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} [Fintype I]
  {T : I → LMS C} {w : I → ℝ}

/-- Arithmetic realization over measured places `u`. -/
structure Voyage (c : Conductor T w) {S : Arith} [Full S] (u : I → S.Place) where
  /-- Field of `Voyage` with type `RowFun C S.B`. See `ArithmeticIntersections.Voyage.neutral`, `ArithmeticIntersections.Voyage.agrees_loc`. -/
  F : RowFun C S.B
  weight (i) : (u i).weight = w i
  /-- Field of `Voyage` with type `c.G.Embedding (S.generic.pull F)`. See `ArithmeticIntersections.Voyage.carry`. -/
  gen : c.G.Embedding (S.generic.pull F)
  /-- Field of `Voyage` with type `(T i).Embedding ((u i).system.pull F)`. See `ArithmeticIntersections.Voyage.agrees_loc`, `ArithmeticIntersections.Voyage.along`. -/
  loc (i) : (T i).Embedding ((u i).system.pull F)
  sun (i) {A} (x : c.G A) : loc i (c.sun i x) = (u i).canSun (gen x)
  deg (A) : (F.row A).bdl.deg = A.dim * rk (c.k A)
  profit (A) (t) : (F.row A).bdl.degree.profit t ≤ A.dim * gap (c.k A) (shift 0 t)
  cost {A} (h : c.k A = 0) {x : c.G A} {a} (hx : c.q.cap x a) : S.rowCost (gen x) ≤ a

/-- Data for voyage with fields including `r`, `v`. See `ArithmeticIntersections.Voyage.agrees_loc`, `ArithmeticIntersections.Voyage.agrees_place`. -/
structure Origin (c : Conductor T w) (R : Arith) [Full R] [BsClosed R] where
  /-- Field of `Origin` with type `RowFun R.Bs C`. See `ArithmeticIntersections.Voyage.agrees_loc`, `ArithmeticIntersections.Voyage.agrees_place`. -/
  r : RowFun R.Bs C
  /-- Field of `Origin` with type `I → R.Place`. See `ArithmeticIntersections.Voyage.agrees_loc`, `ArithmeticIntersections.Voyage.agrees_place`. -/
  v : I → R.Place
  weight (i) : (v i).weight = w i
  /-- Field of `Origin` with type `(R.generic.pull R.bs.inclR).Embedding (c.G.pull r)`. -/
  gen : (R.generic.pull R.bs.inclR).Embedding (c.G.pull r)
  /-- Field of `Origin` with type `((v i).system.pull R.bs.inclR).Embedding ((T i).pull r)`. See `ArithmeticIntersections.Voyage.agrees_loc`, `ArithmeticIntersections.Voyage.along`. -/
  loc (i) : ((v i).system.pull R.bs.inclR).Embedding ((T i).pull r)
  sun (i) {A} (x : R.generic.pull R.bs.inclR A) :
    c.sun i (gen x) = loc i ((v i).canSun x)
  k (A) : c.k (r.row A) = gen (R.hnSection A)
end

/-- Voyage api in the construction of voyage. See `ArithmeticIntersections.overVoyage`, `ArithmeticIntersections.buildVoyage`. -/
class VoyageAPI : Prop where
  voyage [CompletionTheory.{0}] [HaveCanSpec]
    {C : Ac.{0}} [Tensor C] [Rows C] [Rows.Mixable C] [QLinear C]
    {I : Type} [Fintype I] [Nonempty I] {T : I → LMS C} {w : I → ℝ}
    (c : Conductor T w) (hw : ∀ i, 0 < w i) :
    ∃ S : Arith, ∃ _ : Full S, Trimmed S ∧ ∃ u : I → S.Place, Nonempty (Voyage c u)

/-- Voyage over api in the construction of voyage. See `ArithmeticIntersections.solve`, `ArithmeticIntersections.solution`. -/
class VoyageOverAPI : Prop where
  over [CompletionTheory.{0}] [HaveCanSpec]
    {C : Ac.{0}} [Tensor C] [Rows C] [Rows.Mixable C] [QLinear C]
    {I : Type} [Fintype I] [Nonempty I] {T : I → LMS C} {w : I → ℝ} {c : Conductor T w}
    {R : Arith} [Full R] [Trimmed R] [BsClosed R] (hr : R.Abounds) (o : Origin c R) :
    ∃ S : Arith, ∃ _ : Full S, Trimmed S ∧ ∃ m : Map R S, m.Strong ∧
    ∃ f : Voyage c (fun i => m.place (o.v i)),
      Nonempty (TI (o.r.seq f.F).toTFun (R.bs.inclR.seq m.bundleR).toTFun)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
