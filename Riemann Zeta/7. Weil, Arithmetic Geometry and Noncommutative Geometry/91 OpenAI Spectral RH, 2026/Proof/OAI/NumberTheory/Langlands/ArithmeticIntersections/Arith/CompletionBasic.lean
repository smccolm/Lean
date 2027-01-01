-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Over
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id

/-!
# Arithmetic with completed forms

Paper 1, `amb:completion`. Completion data consists of another arithmetic over
the same generics with an arithmetic map over identity. The validity predicate
says all cut degrees persist, old forms are dense and the new form spaces are
complete.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith)

/-- Data for completion basic with fields `over`, `inclusion`. See `ArithmeticIntersections.Arith.FormCompletion.lists`, `ArithmeticIntersections.Arith.FormCompletion.fm_old`. -/
structure FormCompletion where
  /-- Field of `FormCompletion` with type `R.toGen.Over`. See `ArithmeticIntersections.Arith.FormCompletion.S`, `ArithmeticIntersections.Arith.FormCompletion.incl`. -/
  over : R.toGen.Over
  /-- Field of `FormCompletion` with type `MapOver R over.toArith (.id _)`. See `ArithmeticIntersections.Arith.FormCompletion.incl`. -/
  inclusion : MapOver R over.toArith (.id _)

namespace FormCompletion

variable {R} (Q : R.FormCompletion)

/-- New arithmetic. -/
abbrev S : Arith := Q.over.toArith

/-- Arithmetic inclusion, over identity on generics. -/
abbrev incl : Map R Q.S := Q.inclusion.map

/-- Take a form into the completion. -/
@[expose]
def form {X : R.G} (L : Form X) : Form (R := Q.S) X := Q.incl.form L

/-- Conditions for completion basic with fields `cutExact`, `dense`. See `ArithmeticIntersections.Arith.FormCompletion.fm_old`, `ArithmeticIntersections.Arith.FormCompletion.pass_law`. -/
structure Valid : Prop where
  cutExact : Q.incl.CutExact
  dense (X : R.G) : DenseRange (Q.form (X := X))
  complete : Q.S.FormComplete

instance : Nonempty R.FormCompletion :=
  ⟨⟨R.over, (Map.id R).over⟩⟩

end FormCompletion

/-- A chosen completion (valid when possible). -/
def formCompletion : R.FormCompletion :=
  Classical.epsilon FormCompletion.Valid

theorem valid_formCompletion_of_exists (h : ∃ Q : R.FormCompletion, Q.Valid) :
    R.formCompletion.Valid :=
  Classical.epsilon_spec h

/-- Basic completion theorem. -/
class HaveFormCompletion : Prop where
  valid (R : Arith) : R.formCompletion.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
