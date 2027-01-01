-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FixedScene
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# Placement of a literal matrix

An interface in the proof of sensor comparison. Given a literal matrix,
made with coefficients in a fixed Galois field, exponential size bounds
and archimedean *bills*, we may draw on readings at measured primes to
cover a reading at a supporting prime. Layout changes (placements) are
allowed. We require integrality at all finite primes other than measured
ones; also at the supporting prime even if measured.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

open OC Literal Filter
open Tensor (Format)

variable {N I L S : Type} {s : Scale}

/-- Samples with a common oscillator frame. -/
structure Framed (f : Oscillator.Frame s) (N : Type) where
  /-- Field of `Framed` with type `Nat.Primes → Type`. See `ArithmeticIntersections.Measurements.PF.Engine.Split.blend`, `ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.blend`. -/
  sample : Nat.Primes → Type
  /-- Field of `Framed` with type `∀ p : Nat.Primes, sample p → FixedScene f p N`. See `ArithmeticIntersections.Measurements.PF.Engine.Split.blend`, `ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.raw_blend`. -/
  fixed : ∀ p : Nat.Primes, sample p → FixedScene f p N
  /-- Field of `Framed` with type `∀ p : Nat.Primes, sample p → (AlgClosure ℚ →+* QpBar p)`. See `ArithmeticIntersections.Measurements.PF.Framed.embed`, `ArithmeticIntersections.Measurements.PF.Framed.samples`. -/
  emb : ∀ p : Nat.Primes, sample p → (AlgClosure ℚ →+* QpBar p)
  /-- Field of `Framed` with type `∀ p, Mean (sample p)`. See `ArithmeticIntersections.Measurements.PF.Framed.samples`. -/
  mean : ∀ p, Mean (sample p)

variable {f : Oscillator.Frame s}

/-- Construction for placement used in `ArithmeticIntersections.Measurements.PF.Engine.Plan.cap_le`, `ArithmeticIntersections.Measurements.PF.Engine.Plan.raw_eq`. -/
abbrev Framed.samples (X : Framed f N) : Samples N :=
  { X with loc := fun p i => (X.fixed p i).toLocalScene }

/-- Three kinds of scores: input, output and tags. -/
structure Bill (A B : Bundle s) (F : Format S I) where
  /-- Field of `Bill` with type `∀ j, Scores (A.wire j)`. See `ArithmeticIntersections.Measurements.PF.Register.Palette.input`, `ArithmeticIntersections.Measurements.PF.Bill.inputScore`. -/
  inp : ∀ j, Scores (A.wire j)
  /-- Field of `Bill` with type `∀ j, Scores (B.wire j)`. See `ArithmeticIntersections.Measurements.PF.Register.Palette.output`, `ArithmeticIntersections.Measurements.PF.Bill.outputScore`. -/
  outp : ∀ j, Scores (B.wire j)
  /-- Field of `Bill` with type `I → ℝ`. See `ArithmeticIntersections.Measurements.PF.Bill.total`, `ArithmeticIntersections.Measurements.PF.Placement.tag`. -/
  score : I → ℝ
  ok : F.LocalSum score

/-- Data for placement with fields `tin`, `tout`. See `ArithmeticIntersections.Measurements.PF.Credits.valid`, `ArithmeticIntersections.Measurements.PF.Engine.Split.blend`. -/
structure Placement (A B : Bundle s) (F : Format S I) extends Bill A B F where
  /-- Field of `Placement` with type `ℝ`. See `ArithmeticIntersections.Measurements.PF.Register.Mark.paid_fmt`, `ArithmeticIntersections.Measurements.PF.Register.Mark.paid_upper`. -/
  tin : ℝ
  /-- Field of `Placement` with type `ℝ`. See `ArithmeticIntersections.Measurements.PF.Register.Mark.paid_fmt`, `ArithmeticIntersections.Measurements.PF.Register.Mark.paid_upper`. -/
  tout : ℝ
  /-- Field of `Placement` with type `S → Plane`. See `ArithmeticIntersections.Measurements.PF.Placement.tag`, `ArithmeticIntersections.Measurements.PF.Engine.Split.right`. -/
  coord : S → Plane

variable {A B : Bundle s} {F : Format S I}

/-- In placement, `inputScore` denotes `(A.rescore w.inp).score k a`. See `ArithmeticIntersections.Measurements.PF.Register.Palette.input`, `ArithmeticIntersections.Measurements.PF.Register.Mark.paid_upper`. -/
def Bill.inputScore (w : Bill A B F) (k) (a : A.Row k) : ℝ :=
  (A.rescore w.inp).score k a
/-- In placement, `outputScore` denotes `(B.rescore w.outp).score k b`. See `ArithmeticIntersections.Measurements.PF.Register.Palette.output`, `ArithmeticIntersections.Measurements.PF.Register.Mark.paid_upper`. -/
def Bill.outputScore (w : Bill A B F) (k) (b : B.Row k) : ℝ :=
  (B.rescore w.outp).score k b
/-- In placement, `total` denotes `w.inputScore k a + w.outputScore k b + w.score i`. See `ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.arch`, `ArithmeticIntersections.Measurements.PF.Register.Palette.lower`. -/
def Bill.total (w : Bill A B F) (i : I) (k) (b : B.Row k) (a : A.Row k) : ℝ :=
  w.inputScore k a + w.outputScore k b + w.score i

namespace Placement
variable (P : Placement A B F)

/-- In placement, `input` denotes `A.place (fun _ => P.tin) P.inp`. See `ArithmeticIntersections.Measurements.PF.Credits.valid`, `ArithmeticIntersections.Measurements.PF.Placement.read`. -/
abbrev input := A.place (fun _ => P.tin) P.inp
/-- In placement, `output` denotes `B.place (fun _ => P.tout) P.outp`. See `ArithmeticIntersections.Measurements.PF.Credits.valid`, `ArithmeticIntersections.Measurements.PF.Placement.read`. -/
abbrev output := B.place (fun _ => P.tout) P.outp

/-- Construction for placement used in `ArithmeticIntersections.Measurements.PF.Credits.valid`, `ArithmeticIntersections.Measurements.PF.Register.Mark.erase`. -/
abbrev tag [Finite I] (a : Apt N) : Tag N where
  Val := I
  fmt := F.map (a.site ∘ P.coord)
  score := P.score
  ok := P.ok.map _

/-- In placement, `forward` denotes `P.tin ≤ P.tout`. See `ArithmeticIntersections.Measurements.PF.Credits.valid`, `ArithmeticIntersections.Measurements.PF.Register.Mark.paid_upper`. -/
def forward : Prop := P.tin ≤ P.tout

/-- In placement, `read` denotes `c.reader.read P.input P.output (P.tag a) x`. See `ArithmeticIntersections.Measurements.PF.Framed.read`. -/
def read [Finite I] [Finite L] {p : ℕ} [Fact p.Prime]
    (c : FixedScene f p N) (a : Apt N) (x : L → I → Block (QpBar p) A B) :
    Probe c.D.data L :=
  c.reader.read P.input P.output (P.tag a) x

end Placement

namespace Framed

/-- In placement, `embed` denotes `(X.emb p i).comp K.emb`. See `ArithmeticIntersections.Measurements.PF.Register.Mark.paid_upper`, `ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.behind_upper`. -/
abbrev embed (X : Framed f N) (K : GField) (p : Nat.Primes) (i : X.sample p) :
    K →+* QpBar p :=
  (X.emb p i).comp K.emb

/-- In placement, `read` denotes `fun p i => P.read (X.fixed p i) a (fun l j k b a => X.embed K p i (x l j k b a))`. See `ArithmeticIntersections.Measurements.PF.Engine.Split.blend`, `ArithmeticIntersections.Measurements.PF.Register.Mark.paid_upper`. -/
def read [Finite I] [Finite L] (X : Framed f N) (K : GField) (a : Apt N)
    (P : Placement A B F) (x : L → I → Block K A B) :
    X.samples.Pack L :=
  fun p i => P.read (X.fixed p i) a
    (fun l j k b a => X.embed K p i (x l j k b a))

end Framed

/-- Budgets for literal transfer from measured primes (in `E`) to support at `p₀`. -/
structure Credits (f : Oscillator.Frame s) (E : Finset Nat.Primes) (p₀ : Nat.Primes)
    (K : GField) (x : L → I → Block K A B) (w : (K →+* ℂ) → Bill A B F) : Prop where
  grade : A.grade = B.grade
  integral : ∀ (p : Nat.Primes), p ∉ E ∨ p = p₀ →
    ∀ (σ : K →+* QpBar p) l i k b a, ‖σ (x l i k b a)‖ ≤ 1
  growth : ∀ (p : Nat.Primes) (σ : K →+* QpBar p),
    ∃ C : ℝ, ∀ᶠ k in s.U, ∀ l i b a, ‖σ (x l i k b a)‖ ≤ Real.exp (C * s.K k)
  arch : ∀ (σ : K →+* ℂ), ∀ᶠ k in s.U, ∀ l i b a, ‖σ (x l i k b a)‖ ≤
    Real.exp ((w σ).total i k b a * f.k k)

/-- Conditions for placement with fields including `forward`, `measured`. See `ArithmeticIntersections.Measurements.PF.Engine.Split.balance`, `ArithmeticIntersections.Measurements.PF.Register.Mark.layout`. -/
structure Balance (r : Account) (K : GField)
    (x : L → I → Block K A B) (w : (K →+* ℂ) → Bill A B F)
    (P : Placement A B F) (Q : Nat.Primes → Placement A B F) : Prop where
  forward : P.forward
  measured : ∀ p ∈ r.E, (Q p).forward
  tin : r.rate * P.tin = ∑ p ∈ r.E, (Q p).tin
  tout : r.rate * P.tout = ∑ p ∈ r.E, (Q p).tout
  coord (j) : r.rate • P.coord j = ∑ p ∈ r.E, (Q p).coord j
  total : ∀ᶠ k in s.U, ∀ l i b a, x l i k b a ≠ 0 →
    r.rate * P.total i k b a + Meters.favg (fun σ => (w σ).total i k b a) ≤
      ∑ p ∈ r.E, (Q p).total i k b a

/-- Literal transfer property of a regulator on framed samples. -/
structure Transfer (X : Framed f N) (R : Regulator X.samples) : Prop where
  draw {I L S : Type} [Finite I] [Finite L] {A B : Bundle s} {F : Format S I}
      {r : Account} {p₀ : Nat.Primes} (i : X.sample p₀) (a : Apt N)
      {K : GField} {x : L → I → Block K A B} {w : (K →+* ℂ) → Bill A B F} {P Q} :
    Credits f r.E p₀ K x w → Balance r K x w P Q →
    X.read K a P x p₀ i ≤ R.draw r (X.samples.mix fun p => X.read K a (Q p) x) p₀ i

lemma eventually_embed (K : GField) (p : ℕ) [Fact p.Prime] (σ : K →+* QpBar p) :
    ∀ᶠ H in stages p, ∀ y, σ y ∈ H := by
  let z := Module.finBasis ℚ K
  have h : ∀ᶠ H in stages p, ∀ j, σ (z j) ∈ H :=
    eventually_all.mpr (fun _ => stages_eventually_mem ..)
  filter_upwards [h] with H hh
  intro y
  rw [← z.sum_repr y, map_sum]
  apply sum_mem
  intro j _
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact H.toSubfield.mul_mem (SubfieldClass.ratCast_mem H.toSubfield _) (hh j)

lemma Credits.valid [Finite I] {E p₀} {K : GField} {x : L → I → Block K A B} {w}
    (h : Credits f E p₀ K x (w : _ → Bill A B F)) (p : Nat.Primes)
    (σ : K →+* QpBar p) (a : Apt N) {P : Placement A B F} (hp : P.forward) :
    Valid (localBudget f p) P.input P.output (P.tag a)
      (fun l i k b a => σ (x l i k b a)) where
  grade := h.grade
  runs l i := by
    refine .forward ⟨h.grade, ?_⟩ (fun _ _ => hp)
    constructor
    · filter_upwards [eventually_embed K p σ] with H hh
      apply Eventually.of_forall
      rintro k _ ⟨b,a,rfl⟩
      exact hh _
    · obtain ⟨C, hc⟩ := h.growth p σ
      use C
      filter_upwards [hc] with k hk
      rintro _ ⟨b,a,rfl⟩
      rw [Grade, neg_mul, neg_neg]
      exact hk ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
