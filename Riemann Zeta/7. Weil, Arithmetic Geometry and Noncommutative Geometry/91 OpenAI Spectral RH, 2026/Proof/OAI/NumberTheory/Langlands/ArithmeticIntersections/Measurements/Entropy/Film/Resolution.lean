-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Machine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Tri

/-!
# Resolution API

Two kinds of products are made here. All mathematically are kernels, and also allow
signal implementations of controlled cost. A lens provides one kernel for each tube and scratch parameter `N`; implementation
means eventual agreement as `N` tends to infinity. Thus kernels automatically may be
made common to any finite set of calls. (In use `N` allows wide enough bin ranges
for all calls.)

* Center: symmetric binary or cyclic ternary, localized near the barycenter.
  For uniformity we regard the binary one as ternary with third input set to 1.
* Balanced: many terms localized in the simplex away from all vertices.
  The sum reproduces every bit `b` when tested on `b,b,3-2*b`.

The small-input version is what is made directly using slope splits. An independent
step boosts this to arbitrary inputs, as needed subsequently.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Filter
open Real (exp)

variable {O : Type} [CommRing O]

/-- Trilinear kernel factory. -/
abbrev Lens :=
  (D : Kaleid.Tube) → ℕ → Tri D

variable {P : Params O} {Ω : Type}

/-- Agreement on every spot. -/
def Displays (t : Test P Ω) (K : Lens) (x y z w : Ω → O) : Prop :=
  ∀ d : Spot t.tube, ∀ᶠ N in atTop,
    d.op (t.ev w) = d.op (K t.tube N (t.ev x) (t.ev y) (t.ev z))

/-- Predicate for resolution used in `ArithmeticIntersections.Measurements.Entropy.Film.Boost.mono`, `ArithmeticIntersections.Measurements.Entropy.Film.Boost.zero`. -/
def CanDisplay (R : Rig P Ω) (K : Lens) (δ B : ℝ) (x y z : Ω → O) : Prop :=
  Build R.machine δ
    (fun w => P.box.Bound w B)
    (fun w t Q =>
      t.Good x → t.Good y → t.Good z →
      t.Good w ∧ Displays t K x y z w ∧
      (t.Quiet x → t.Quiet y → t.Quiet z → t.Quiet w ∧ Q))

/-- Predicate for resolution used in `ArithmeticIntersections.Measurements.Entropy.Film.Boost.all`, `ArithmeticIntersections.Measurements.Entropy.Film.BoundedResolution`. -/
def BoundedImpl (R : Rig P Ω) (C g : ℝ) (K : Lens) : Prop :=
  ∀ ⦃G⦄, g ≤ G → ∀ ⦃x y z⦄,
    P.box.Bound x 1 → P.box.Bound y 1 → P.box.Bound z 1 →
    CanDisplay R K (exp (-G)) (exp (C*G)) x y z

/-- Output log width at most sum of input log widths plus C*G. -/
def Implements (R : Rig P Ω) (C g : ℝ) (K : Lens) : Prop :=
  ∀ ⦃G⦄, g ≤ G → ∀ ⦃a b c x y z⦄,
    P.box.Bound x (exp a) → P.box.Bound y (exp b) → P.box.Bound z (exp c) →
    CanDisplay R K (exp (-G)) (exp (a+b+c+C*G)) x y z

/-- Label on simplex. -/
structure Label where
  /-- Field of `Label` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Fork.clear`, `ArithmeticIntersections.Measurements.Entropy.Film.Tray.Platter.label`. -/
  a : ℝ
  /-- Field of `Label` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Fork.clear`, `ArithmeticIntersections.Measurements.Entropy.Film.Tray.Platter.label`. -/
  b : ℝ
  /-- Field of `Label` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Fork.clear`, `ArithmeticIntersections.Measurements.Entropy.Film.Tray.Platter.label`. -/
  c : ℝ
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  c_nonneg : 0 ≤ c
  a_le : a ≤ 0.85
  b_le : b ≤ 0.85
  c_le : c ≤ 0.85
  sum : a+b+c = 1

section Center
variable {E : Kaleid.Tube}

/-- Predicate for resolution used in `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Fork.clear`, `ArithmeticIntersections.Measurements.Entropy.Film.Tray.Platter.label`. -/
def Localized (d : Spot E) (F : Tri E) (ε a b c : ℝ) : Prop :=
  ∀ ⦃u v w x y z⦄,
    d.Pure u x → d.Pure v y → d.Pure w z → u+v+w = 1 →
    d.op (F x y z) ≠ 0 →
    |u-a| ≤ ε ∧ |v-b| ≤ ε ∧ |w-c| ≤ ε


/-- Conditions for resolution with fields `flip`, `loc`. See `ArithmeticIntersections.Measurements.Entropy.Film.Power.bin`, `ArithmeticIntersections.Measurements.Entropy.Film.Power.acts_bin`. -/
structure Central₂ (d : Spot E) (F : Tri E) (ε : ℝ) : Prop where
  flip (x y) : F x y 1 = F y x 1
  loc : Localized d F ε (1/2) (1/2) 0
  diag {x} : d.Pure (1/2) x → x ∈ sector → d.op (F x x 1) = d.op (x^2)

/-- Conditions for resolution with fields `cycle`, `loc`. See `ArithmeticIntersections.Measurements.Entropy.Film.Power.tern`, `ArithmeticIntersections.Measurements.Entropy.Film.Power.acts_tern`. -/
structure Central₃ (d : Spot E) (F : Tri E) (ε : ℝ) : Prop where
  cycle (x y z) : F x y z = F y z x
  loc : Localized d F ε (1/3) (1/3) (1/3)
  diag {x} : d.Pure (1/3) x → x ∈ sector → d.op (F x x x) = d.op (x^3)

end Center

/-- In resolution, `IsCenter` denotes `∀ D d N, (P.p = 2 → Central₂ d (K D N) ε) ∧ (P.p = 3 → Central₃ d (K D N) ε)`. See `ArithmeticIntersections.Measurements.Entropy.Film.Tree.single`, `ArithmeticIntersections.Measurements.Entropy.Film.Power.action`. -/
def IsCenter (P : Params O) (K : Lens) (ε : ℝ) : Prop :=
  ∀ D d N,
    (P.p = 2 → Central₂ d (K D N) ε) ∧
    (P.p = 3 → Central₃ d (K D N) ε)

/-- Data for resolution with fields including `Index`, `fintype`. See `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Layer.one`, `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Layer.card`. -/
structure Balanced (ε : ℝ) where
  /-- Field of `Balanced` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Layer.one`, `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Layer.card`. -/
  Index : Type
  [fintype : Fintype Index]
  /-- Field of `Balanced` with type `Index → Label`. See `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Layer.one`, `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Layer.card`. -/
  label : Index → Label
  /-- Field of `Balanced` with type `Index → Lens`. See `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Layer.one`, `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Layer.parent`. -/
  lens : Index → Lens
  loc (i D d N) : Localized d (lens i D N) ε (label i).a (label i).b (label i).c
  bit (D) (d : Spot D) (N) {b : Kaleid.Air D} : b*b = b → b ∈ sector →
    ∑ i, d.op (lens i D N b b (3-2*b)) = d.op b

attribute [instance] Balanced.fintype

/-- Predicate for resolution used in `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.table`, `ArithmeticIntersections.Measurements.Entropy.Film.Stencil.next_row`. -/
def Offers (P : Params O) (C g : ℝ) (impl : Lens → Prop) : Prop :=
  (∃ K, IsCenter P K (exp (-g)) ∧ impl K) ∧
  (∃ B : Balanced (exp (-g)),
    (Fintype.card B.Index : ℝ) ≤ exp (C*g) ∧ (∀ i, impl (B.lens i)))

/-- Resolution for bounded inputs. -/
def BoundedResolution : Prop :=
  ∀ {O : Type} [CommRing O] (P : Params O),
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃g⦄, 100 ≤ g →
      ∀ {Ω : Type} (R : Rig P Ω), Offers P C g (BoundedImpl R C g)

/-- Resolution, arbitrary input widths. -/
def Resolution : Prop :=
  ∀ {O : Type} [CommRing O] (P : Params O),
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃g⦄, 100 ≤ g →
      ∀ {Ω : Type} (R : Rig P Ω), Offers P C g (Implements R C g)

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
