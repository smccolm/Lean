-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ED.Mix.Template
public import OAI.NumberTheory.Langlands.ED.Mix.MixKernel

/-! # Mixed intersection cut with event -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- In pipe, `Probe` denotes `RelA X.gen X.gen`. See `ED.Mix.Port.diag`, `ED.Mix.relDiag_gr`. -/
abbrev Probe (X : R.Bundle) := RelA X.gen X.gen

/-- Construction for pipe used in `ED.Mix.diagonal`, `ED.Mix.Port.diag`. -/
def relDiag (I : Type) [Fintype I] (X : R.Bundle) (p : Probe X) : Probe (copies I X) :=
  ∑ i : I,
    (R.gen.map (bipro.proj (fun _ => X.inB) i)).asRel ≫ᵣ p ≫ᵣ
      (R.gen.map (bipro.incl (fun _ => X.inB) i)).asRel

variable [Division] {d e : Type} [Fintype d] [Fintype e]

/-- Data for pipe with fields `X`, `Y`. See `ED.Mix.Panel.Laws.sound`, `ED.Mix.Device.Link.connect`. -/
structure Pipe (L : Shape d e) (R : Arith) where
  /-- Field of `Pipe` with type `RelDiagram d R`. See `ED.Mix.Panel.Laws.sound`, `ED.Mix.Pipe.m`. -/
  X : RelDiagram d R
  /-- Field of `Pipe` with type `RelDiagram e R`. See `ED.Mix.Panel.Laws.sound`, `ED.Mix.Pipe.m`. -/
  Y : RelDiagram e R
  /-- Field of `Pipe` with type `Probe ((X 0).tensor (Y 0))`. See `ED.Mix.Panel.Laws.sound`, `ED.Mix.Pipe.cut`. -/
  p : Probe ((X 0).tensor (Y 0))
  /-- Field of `Pipe` with type `Probe ((X (up L.left)).tensor (Y 0))`. See `ED.Mix.Panel.Laws.sound`, `ED.Mix.Pipe.cut`. -/
  c : Probe ((X (up L.left)).tensor (Y 0))

namespace Pipe

variable {L : Shape d e} (D : Pipe L R) (T : Pattern L)

/-- In pipe, `s` denotes `(D.X 0).tensor (D.Y 0)`. See `ED.Mix.Pipe.cut_plain`, `ED.Mix.Panel.first_graph`. -/
abbrev s := (D.X 0).tensor (D.Y 0)
/-- In pipe, `m` denotes `(D.X (up L.left)).tensor (D.Y 0)`. See `ED.Mix.Pipe.cut`, `ED.Mix.Pipe.first`. -/
abbrev m := (D.X (up L.left)).tensor (D.Y 0)
/-- In pipe, `t` denotes `(D.X (up L.left)).tensor (D.Y (up L.right))`. See `ED.Mix.Pipe.cut_plain`, `ED.Mix.Panel.second_graph`. -/
abbrev t := (D.X (up L.left)).tensor (D.Y (up L.right))
/-- In pipe, `middle` denotes `copies T.N D.m`. See `ED.Mix.Pipe.cut_plain`, `ED.Mix.Test.cut_plain`. -/
abbrev middle := copies T.N D.m

/-- In pipe, `first` denotes `relMatrix D.s D.m fun k j => (tRight _).relMap (D.X.rel (T.f k j))`. See `ED.Mix.Pipe.cut_plain`, `ED.Mix.Panel.first_graph`. -/
def first : RelA (copies Bool D.s).gen (D.middle T).gen :=
  relMatrix D.s D.m fun k j => (tRight _).relMap (D.X.rel (T.f k j))

/-- In pipe, `second` denotes `relMatrix D.m D.t fun i k => (tLeft _).relMap (D.Y.rel (T.g i k))`. See `ED.Mix.Pipe.cut_plain`, `ED.Mix.Panel.second_graph`. -/
def second : RelA (D.middle T).gen (copies Bool D.t).gen :=
  relMatrix D.m D.t fun i k => (tLeft _).relMap (D.Y.rel (T.g i k))

/-- In pipe, `cut` denotes `(relDiag Bool D.s D.p ≫ᵣ D.first T).range ⊓ (relDiag T.N D.m D.c).ker ⊓ (D.second T).ker`. See `ED.Mix.Pipe.cut_plain`, `ED.Mix.Test.cut_plain`. -/
def cut : (D.middle T).Cut :=
  (relDiag Bool D.s D.p ≫ᵣ D.first T).range ⊓ (relDiag T.N D.m D.c).ker ⊓ (D.second T).ker

/-- In pipe, `plain` denotes `⟨X, Y, (aid _).asRel, 0⟩`. See `ED.Mix.Pipe.cut_plain`, `ED.Mix.Test.sound`. -/
@[instance_reducible]
def plain (L : Shape d e) (X : RelDiagram d R) (Y : RelDiagram e R) : Pipe L R :=
  ⟨X, Y, (aid _).asRel, 0⟩

end Pipe

end OAI.NumberTheory.Langlands.ED.Mix
