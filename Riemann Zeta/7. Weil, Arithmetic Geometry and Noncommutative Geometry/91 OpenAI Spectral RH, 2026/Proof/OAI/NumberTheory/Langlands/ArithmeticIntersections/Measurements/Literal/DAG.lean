-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Law

/-!
# DAGs of literal tensors

API for building literal process certificates and cost bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC

variable {s : Scale}

/-- External ports incident to events, internal directed edges between
events (each a wire taking the output to an input). Scores and times
`out*`, `in*` refer to the corresponding *event*, not the wire, i.e. out
is at the producing end. The wire itself should be priced with opposite scores. -/
structure DAG (A B : Bundle s) (E I : Type) where
  /-- Field of `DAG` with type `A.Slot → E`. See `ArithmeticIntersections.Measurements.Literal.DAG.input`, `ArithmeticIntersections.Measurements.Literal.DAG.inputs`. -/
  consume : A.Slot → E
  /-- Field of `DAG` with type `B.Slot → E`. See `ArithmeticIntersections.Measurements.Literal.DAG.output`, `ArithmeticIntersections.Measurements.Literal.DAG.outputs`. -/
  produce : B.Slot → E
  /-- Field of `DAG` with type `I → E`. See `ArithmeticIntersections.Measurements.Literal.DAG.output`, `ArithmeticIntersections.Measurements.Literal.DAG.outputs`. -/
  src : I → E
  /-- Field of `DAG` with type `I → E`. See `ArithmeticIntersections.Measurements.Literal.DAG.input`, `ArithmeticIntersections.Measurements.Literal.DAG.inputs`. -/
  dst : I → E
  /-- Field of `DAG` with type `I → Space s`. See `ArithmeticIntersections.Measurements.Literal.DAG.ins`, `ArithmeticIntersections.Measurements.Literal.DAG.outs`. -/
  wire : I → Space s
  /-- Field of `DAG` with type `I → ℝ`. See `ArithmeticIntersections.Measurements.Literal.DAG.outs`. -/
  outTime : I → ℝ
  /-- Field of `DAG` with type `I → ℝ`. See `ArithmeticIntersections.Measurements.Literal.DAG.ins`. -/
  inTime : I → ℝ
  /-- Field of `DAG` with type `∀ i, Scores (wire i)`. See `ArithmeticIntersections.Measurements.Literal.DAG.outs`. -/
  outScores : ∀ i, Scores (wire i)
  /-- Field of `DAG` with type `∀ i, Scores (wire i)`. See `ArithmeticIntersections.Measurements.Literal.DAG.ins`. -/
  inScores : ∀ i, Scores (wire i)

namespace DAG

variable {A B : Bundle s} {E I : Type} (d : DAG A B E I)

/-- Conditions for dag with fields `edge`, `time`. -/
structure Forward [LT E] : Prop where
  edge : ∀ i, d.src i < d.dst i
  time : ∀ i, d.outTime i ≤ d.inTime i

/-- In dag, `Labels` denotes `∀ i, (d.wire i).basis k`. See `ArithmeticIntersections.Measurements.Literal.DAG.input`, `ArithmeticIntersections.Measurements.Literal.DAG.output`. -/
abbrev Labels (k : s.ι) := ∀ i, (d.wire i).basis k

variable [Finite I]

/-- In dag, `ins` denotes `.split d.wire d.inTime d.inScores`. See `ArithmeticIntersections.Measurements.Literal.DAG.input`, `ArithmeticIntersections.Measurements.Literal.DAG.inputs`. -/
abbrev ins : Bundle s := .split d.wire d.inTime d.inScores
/-- In dag, `outs` denotes `.split d.wire d.outTime d.outScores`. See `ArithmeticIntersections.Measurements.Literal.DAG.output`, `ArithmeticIntersections.Measurements.Literal.DAG.outputs`. -/
abbrev outs : Bundle s := .split d.wire d.outTime d.outScores

/-- In dag, `inputs` denotes `A.sub (fun i => d.consume i = e) ⊗ᵦ d.ins.sub (fun i => d.dst i = e)`. See `ArithmeticIntersections.Measurements.Literal.DAG.Nodes`, `ArithmeticIntersections.Measurements.Literal.DAG.Valid`. -/
abbrev inputs (e : E) :=
  A.sub (fun i => d.consume i = e) ⊗ᵦ d.ins.sub (fun i => d.dst i = e)

/-- In dag, `outputs` denotes `B.sub (fun i => d.produce i = e) ⊗ᵦ d.outs.sub (fun i => d.src i = e)`. See `ArithmeticIntersections.Measurements.Literal.DAG.Nodes`, `ArithmeticIntersections.Measurements.Literal.DAG.Valid`. -/
abbrev outputs (e : E) :=
  B.sub (fun i => d.produce i = e) ⊗ᵦ d.outs.sub (fun i => d.src i = e)

/-- In dag, `input` denotes `(fun i => A.tuple k a i.1, fun i => z i.1)`. See `ArithmeticIntersections.Measurements.Literal.DAG.contract`. -/
abbrev input (e : E) (k) (a : A.Row k) (z : d.Labels k) : (d.inputs e).Row k :=
  (fun i => A.tuple k a i.1, fun i => z i.1)

/-- In dag, `output` denotes `(fun i => B.tuple k b i.1, fun i => z i.1)`. See `ArithmeticIntersections.Measurements.Literal.DAG.contract`. -/
abbrev output (e : E) (k) (b : B.Row k) (z : d.Labels k) : (d.outputs e).Row k :=
  (fun i => B.tuple k b i.1, fun i => z i.1)

/-- In dag, `Nodes` denotes `∀ e, Block F (d.inputs e) (d.outputs e)`. See `ArithmeticIntersections.Measurements.Literal.DAG.Valid`, `ArithmeticIntersections.Measurements.Literal.DAG.contract`. -/
abbrev Nodes (F : Type) := ∀ e, Block F (d.inputs e) (d.outputs e)

variable {F : Type} [CommRing F]

/-- Contract an assignment. -/
def contract (f : d.Nodes F) : Block F A B :=
  fun k b a => ∑ᶠ z : d.Labels k,
    ∏ᶠ e, f e k (d.output e k b z) (d.input e k a z)

/-- In dag, `Valid` denotes `∀ e, Runs p (d.inputs e) (d.outputs e) (f e)`. -/
def Valid (p : Budget s F) (f : d.Nodes F) : Prop :=
  ∀ e, Runs p (d.inputs e) (d.outputs e) (f e)

end DAG

/-- Build break: the DAG contraction lemmas, universally quantified.

* Contracting a forward DAG yields a Runs certificate.
* Given a wiring pair separated by a cut, we get the memory factorization
  as well. Only the returned ports need be separated at the cut; the
  given local matrices have no factorization requirements.
* Cost of the contraction (with small tags at one event) is bounded by
  the costs of the nodes and the wires connecting them.
-/
class DAGTheorem : Prop where
  runs {s : Scale} {F} [CommRing F] {p : Budget s F} {A B E I}
    [LinearOrder E] [Finite E] [Finite I] (d : DAG A B E I) (h : d.Forward)
    (f : d.Nodes F) (hf : d.Valid p f) : Runs p A B (d.contract f)
  returns {s : Scale} {F} [CommRing F] {p : Budget s F} {A B E I A' B' Z}
    [LinearOrder E] [Finite E] [Finite I] (d : DAG A B E I) (h : d.Forward)
    (f : d.Nodes F) (hf : d.Valid p f)
    (i : Route (A' ⊗ᵦ Z.opp) A) (j : Route (B' ⊗ᵦ Z) B)
    (cut : ∀ x y, d.produce (j.slot.symm (.inr x)) < d.consume (i.slot.symm (.inr y))) :
    Returns p A' B' Z (fun k b a => d.contract f k (j.row k b) (i.row k a))

  price {s : Scale} {F N D} [CommRing F] {r : Reader s F N D}
    {p} (law : r.Law p) {A B E I}
    [LinearOrder E] [Finite E] [Finite I] (d : DAG A B E I) (h : d.Forward)
    (grade : A.grade = B.grade) (T : Tag N)
    (f : T.Val → d.Nodes F) (hf : ∀ t, d.Valid p (f t)) (e₀ : E)
    (indep : ∀ e ≠ e₀, ∀ t u, f t e = f u e)
    (c : E → ℝ) (b : I → ℝ)
    (special : r.price (d.inputs e₀) (d.outputs e₀) T (fun t => f t e₀) ≤ c e₀)
    (others : ∀ e ≠ e₀, ∀ t, r.cost (d.inputs e) (d.outputs e) (f t e) ≤ c e)
    (edges : ∀ i, r.wire (d.wire i) (d.outTime i) (d.inTime i)
      (-d.outScores i) (-d.inScores i) ≤ b i) :
    r.price A B T (fun t => d.contract (f t)) ≤ ↑((∑ᶠ e, c e) + (∑ᶠ i, b i))

  runs_feedback {s : Scale} {F} [CommRing F] {p : Budget s F} {A B E I A' B' Z}
    [LinearOrder E] [Finite E] [Finite I] (d : DAG A B E I) (h : d.Forward)
    (f : d.Nodes F) (hf : d.Valid p f)
    (i : Route (A' ⊗ᵦ Z.opp) A) (j : Route (B' ⊗ᵦ Z) B)
    (cut : ∀ x y, d.produce (j.slot.symm (.inr x)) < d.consume (i.slot.symm (.inr y))) :
    Runs p A' B'
      (fun k b a => ∑ᶠ z, d.contract f k (j.row k (b,z)) (i.row k (a,z)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
