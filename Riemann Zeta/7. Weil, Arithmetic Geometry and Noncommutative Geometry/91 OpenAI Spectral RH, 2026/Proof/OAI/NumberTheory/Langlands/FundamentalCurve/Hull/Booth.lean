-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Matrix
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Dividends
public import OAI.NumberTheory.Langlands.Sb.Prod
public import OAI.NumberTheory.Langlands.AbelShear
public import OAI.NumberTheory.Langlands.ED.K0

/-!
# Local sales and the Booth property
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle Reactor ED
open scoped Ac

variable {G : Ac.{0}} [Abel G]

/-- Local interval predicate for all columns. -/
abbrev Sales (Y : G) :=
  (c : Col) → Sb (c.eval Y) → Sb (c.eval Y) → ℕ → W₂ → Prop

/-- Sales compatible with direct sums and scalar shears. -/
structure Booth {Y : G} (s : K0 →+* Mor Y Y) (sale : Sales Y) : Prop where
  left {c : Col} {U V n W} (Q) : sale c U V n W →
    sale (c.plus c) (U.prod Q) (V.prod Q) n W
  right {c : Col} {U V n W} (P : Sb (c.eval Y)) : sale c U V n W →
    sale (c.plus c) (P.prod U) (P.prod V) n W
  shear {c : Col} {U V n W} (M) : sale (c.plus c) U V n W →
    let f := (bip.shear (c.lin c s M)).hom
    sale (c.plus c) (f.push U) (f.push V) n W

/-- Plane widths and multiplicities, for the four vertices and for the middle. -/
structure Prices where
  /-- Field of `Prices` with type `Bool → ℕ`. See `FundamentalCurve.Hull.Cross.Station.early`, `FundamentalCurve.Hull.Cross.Station.countP`. -/
  m : Bool → ℕ
  /-- Field of `Prices` with type `Bool → ℕ`. See `FundamentalCurve.Hull.Cross.Station.early`, `FundamentalCurve.Hull.Cross.Station.countJ`. -/
  n : Bool → ℕ
  /-- Field of `Prices` with type `ℕ`. See `FundamentalCurve.Hull.Prices.count`. -/
  r : ℕ
  /-- Field of `Prices` with type `Bool → W₂`. See `FundamentalCurve.Hull.Cross.Station.costP`, `FundamentalCurve.Hull.Prices.width`. -/
  U : Bool → W₂
  /-- Field of `Prices` with type `Bool → W₂`. See `FundamentalCurve.Hull.Cross.Station.costJ`, `FundamentalCurve.Hull.Prices.width`. -/
  V : Bool → W₂
  /-- Field of `Prices` with type `W₂`. See `FundamentalCurve.Hull.Prices.width`. -/
  W : W₂

/-- Local post-side algebra specification. Here sale is at the arity of R.
The middle price does not depend on the edge. -/
structure LocalPost {R : G}
    (sale : Sb R → Sb R → ℕ → W₂ → Prop) (p : Prices)
    (P J : Bool → Sb R) (h : Bool → Bool → Mor R R) : Prop where
  vertexP (j) : sale ⊥ (P j) (p.m j) (p.U j)
  vertexJ (k) : sale ⊥ (J k) (p.n k) (p.V k)
  edgeP {j k} : Edge j k → sale (P j ⊓ (h j k).pull (J k)) (P j) p.r p.W
  edgeJ {j k} : Edge j k → sale (J k) (J k ⊔ (h j k).push (P j)) p.r p.W

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
