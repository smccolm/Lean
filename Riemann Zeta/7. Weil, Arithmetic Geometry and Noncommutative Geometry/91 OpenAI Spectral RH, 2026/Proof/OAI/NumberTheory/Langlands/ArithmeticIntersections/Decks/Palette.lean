-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Stereo
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn

/-!
# Old decks: Palette

Part of P1 realization:F:comparison.

The second layer of old decks. In contrast to the pricing layer
(where each whole deck has one port and is manipulated by splicing
of entries), here the legs can have different ports, treating input
(`Inks`) and output (`Dyes`) separately.

`Tuned d e Z s` is key. For input:

* The legs of d are like a scored set of generators. Upon shifting
  each leg by z times its score locally, they print a desired lattice
  (`Print`). This is the bass/support profile. The legs of e do
  similarly, giving the plain/measured profile, and in addition are
  independent (rank conservation, `Trust`).
* Each leg of d factors through a leg of e at a controlled HN cost
  based on scores (all global integral arrows).

For output it's dual (cogenerators).

Subsequent files use this to get old-packet soundness and construct
such palettes from split flags.
-/

@[expose] public section

noncomputable section

/-! ## Palettes of legs -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

section
variable {R : Arith}

section
variable {I : Type} [Finite I]

lemma good_bipro [Full R] [R.BsClosed] {A : I → R.B}
    (h : ∀ i, Bundle.BoundedSlopes (A i)) : Bundle.BoundedSlopes (bipro A) := by
  let X (i : I) : R.Bs := ⟨_, h i⟩
  obtain ⟨a, b, hb⟩ := bs_boundedSlopes (bipro X)
  exact ⟨a, b, hb.iso (R.obj.iso (R.bs.incl.biproIso X))⟩

lemma rank_bipro (A : I → R.B) :
    Bundle.rank (bipro A) = ∑ᶠ i, Bundle.rank (A i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact (R.rank_iso (R.gen.biproIso A)).trans ((len R.G).apply_bipro _)
end

/-- Collection of scored bounded bundles. -/
structure Palette (R : Arith) where
  /-- Field of `Palette` with type `Type`. See `ArithmeticIntersections.Decks.Palette.safe`, `ArithmeticIntersections.Decks.Palette.total`. -/
  I : Type
  [finite : Finite I]
  /-- Field of `Palette` with type `I → R.Bundle`. See `ArithmeticIntersections.Decks.Dyes.Print.pack`, `ArithmeticIntersections.Decks.Inks.Print.pack`. -/
  P : I → R.Bundle
  /-- Field of `Palette` with type `I → ℝ`. See `ArithmeticIntersections.Decks.Palette.bound_bwd`, `ArithmeticIntersections.Decks.Palette.bound_fwd`. -/
  score : I → ℝ
  good : ∀ i, (P i).BoundedSlopes

attribute [instance] Palette.finite

/-- In palette, `raw` denotes `(d.P i).inB`. See `ArithmeticIntersections.Decks.Palette.safe`, `ArithmeticIntersections.Decks.Palette.total`. -/
abbrev Palette.raw (d : Palette R) (i) := (d.P i).inB
/-- In palette, `moved` denotes `((d.P i).shift v (z * d.score i)).inB`. See `ArithmeticIntersections.Decks.Palette.bound_hom`, `ArithmeticIntersections.Decks.Palette.bound_inv`. -/
abbrev Palette.moved (d : Palette R) (v : R.Place) (z : ℝ) (i) :=
  ((d.P i).shift v (z * d.score i)).inB
/-- In palette, `Trust` denotes `(∑ᶠ i, (d.P i).rank) = A.rank`. See `ArithmeticIntersections.Decks.Palette.Trust.act`, `ArithmeticIntersections.Decks.Palette.Trust.sum`. -/
def Palette.Trust (d : Palette R) (A : R.Bundle) : Prop :=
  (∑ᶠ i, (d.P i).rank) = A.rank

variable {A : R.Bundle} {v : R.Place}

/-- Data for palette with fields `leg`. See `ArithmeticIntersections.Decks.Inks.Crew.link`, `ArithmeticIntersections.Decks.Inks.Print.act`. -/
structure Inks (A : R.Bundle) extends Palette R where
  /-- Field of `Inks` with type `∀ i, Mor (P i).inB A.inB`. See `ArithmeticIntersections.Decks.Inks.Print.pack`, `ArithmeticIntersections.Decks.Inks.act`. -/
  leg : ∀ i, Mor (P i).inB A.inB

/-- Data for palette with fields `leg`. See `ArithmeticIntersections.Decks.Dyes.Crew.link`, `ArithmeticIntersections.Decks.Dyes.Print.act`. -/
structure Dyes (A : R.Bundle) extends Palette R where
  /-- Field of `Dyes` with type `∀ i, Mor A.inB (P i).inB`. See `ArithmeticIntersections.Decks.Dyes.Print.pack`, `ArithmeticIntersections.Decks.Dyes.act`. -/
  leg : ∀ i, Mor A.inB (P i).inB

/-- Mapping out after absorbing score into leg. -/
structure Inks.Print (d : Inks A) (z : ℝ) (x : v.Lat A) : Prop where
  joint {X : R.G} (g : Mor A.gen X) :
    (∀ i, R.gen.map (d.leg i) ≫ₐ g = 0) → g = 0
  test {X : R.G} (N : Form X) (g : Mor A.gen X) :
    x.form.Integral N g ↔ ∀ i,
      ((d.P i).form.shift v (z*d.score i)).Integral N (R.gen.map (d.leg i) ≫ₐ g)

/-- Conditions for palette with fields `joint`, `test`. See `ArithmeticIntersections.Decks.Dyes.Print.act`, `ArithmeticIntersections.Decks.Dyes.Print.sum`. -/
structure Dyes.Print (d : Dyes A) (z : ℝ) (x : v.Lat A) : Prop where
  joint {X : R.G} (g : Mor X A.gen) :
    (∀ i, g ≫ₐ R.gen.map (d.leg i) = 0) → g = 0
  test {X : R.G} (N : Form X) (g : Mor X A.gen) :
    N.Integral x.form g ↔ ∀ i,
      N.Integral ((d.P i).form.shift v (z*d.score i)) (g ≫ₐ R.gen.map (d.leg i))

variable [Coherent R]

/-- Predicate for palette used in `ArithmeticIntersections.Decks.Inks.Factor.splice`, `ArithmeticIntersections.Decks.Keys.factorInks`. -/
def Inks.Factor (d e : Inks A) (Z : ℝ) : Prop :=
  ∀ i, ∃ j, ∃ g : Mor (d.P i).inB (e.P j).inB,
    d.leg i = g ≫ₐ e.leg j ∧
    (R.gen.map g).push ⊤ ≤ (e.P j).hn.ge (Z*(d.score i-e.score j))

/-- Predicate for palette used in `ArithmeticIntersections.Decks.Dyes.Factor.splice`, `ArithmeticIntersections.Decks.Keys.factorDyes`. -/
def Dyes.Factor (d e : Dyes A) (Z : ℝ) : Prop :=
  ∀ i, ∃ j, ∃ g : Mor (e.P j).inB (d.P i).inB,
    d.leg i = e.leg j ≫ₐ g ∧
    (R.gen.map g).push ((e.P j).hn.ge (Z*(d.score i-e.score j))) ≤ ⊥

end

variable {B : Base} [Coherent B.R] {A : B.R.Bundle}

/-- Conditions for palette with fields `factor`, `bass`. See `ArithmeticIntersections.Decks.Inks.Tuned.act`, `ArithmeticIntersections.Decks.Inks.Tuned.sum`. -/
structure Inks.Tuned (d e : Inks A) (Z : ℝ) (s : Stereo A) : Prop where
  factor : d.Factor e Z
  bass (p) {z} : 0 ≤ z → d.Print z (s.bass p z)
  plain (p) {z} : 0 ≤ z → e.Print z (s.plain p z)
  trust : e.Trust A

/-- Conditions for palette with fields `factor`, `bass`. See `ArithmeticIntersections.Decks.Dyes.Tuned.act`, `ArithmeticIntersections.Decks.Dyes.Tuned.sum`. -/
structure Dyes.Tuned (d e : Dyes A) (Z : ℝ) (s : Stereo A) : Prop where
  factor : d.Factor e Z
  bass (p) {z} : 0 ≤ z → d.Print z (s.bass p z)
  plain (p) {z} : 0 ≤ z → e.Print z (s.plain p z)
  trust : e.Trust A
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
