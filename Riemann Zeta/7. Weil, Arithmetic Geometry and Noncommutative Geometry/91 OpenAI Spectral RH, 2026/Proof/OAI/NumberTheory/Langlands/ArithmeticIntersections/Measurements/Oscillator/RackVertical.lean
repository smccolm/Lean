-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackTransport

/-!
# Vertical translation of the panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {L : Type}

/-- In rack vertical, `retimeBundle` denotes `A.place (f ∘ A.time) A.scores`. See `ArithmeticIntersections.Measurements.Oscillator.retimePair`, `ArithmeticIntersections.Measurements.Oscillator.Panel.retime`. -/
abbrev retimeBundle (A : Bundle s) (f : ℝ → ℝ) : Bundle s :=
  A.place (f ∘ A.time) A.scores

/-- Construction for rack vertical in terms of `OC.Scale`, `ArithmeticIntersections.Measurements.Literal.Bundle`. -/
def retimePair (A B : Bundle s) (f : ℝ → ℝ) :
    Iso (retimeBundle (A ⊗ᵦ B) f) (retimeBundle A f ⊗ᵦ retimeBundle B f) where
  slot := .refl _
  wire _ _ := .refl _
  row _ := .refl _
  grade _ := rfl
  time := Sum.rec (fun _ => rfl) (fun _ => rfl)
  reads _ _ _ := rfl
  score _ _ := rfl

namespace Panel

variable (G : Panel s p L) {M : Osc p L}

/-- In rack vertical, `retime` denotes `⟨f G.time, retimeBundle G.src f, retimeBundle G.dst f, G.val⟩`. See `ArithmeticIntersections.Measurements.Oscillator.Panel.vertical`, `ArithmeticIntersections.Measurements.Oscillator.Rack.retime`. -/
abbrev retime (f : ℝ → ℝ) : Panel s p L :=
  ⟨f G.time, retimeBundle G.src f, retimeBundle G.dst f, G.val⟩

/-- In rack vertical, `vertical` denotes `G.retime (· + u)`. See `ArithmeticIntersections.Measurements.Oscillator.Panel.Legal.vertical`. -/
abbrev vertical (u : ℝ) := G.retime (· + u)

lemma Legal.vertical {G : Panel s p L} (h : G.Legal M) (u : ℝ) :
    (G.vertical u).Legal (M.shift u) where
  src j := congrArg (· + u) (h.src j)
  dst j := congrArg (· + u) (h.dst j)
  grade := h.grade
  here l i y x := (Osc.shift_here ..).mpr (h.here l i y x)
  tame := h.tame

end Panel

namespace Rack

variable (R : Rack s p L)

/-- In rack vertical, `retime` denotes `R.map (·.retime f)`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.vertical`, `ArithmeticIntersections.Measurements.Oscillator.Stamp.retime`. -/
abbrev retime (f : ℝ → ℝ) := R.map (·.retime f)
/-- In rack vertical, `vertical` denotes `R.retime (· + u)`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.vertical_add`, `ArithmeticIntersections.Measurements.Oscillator.Rack.vertical_zero`. -/
abbrev vertical (u : ℝ) := R.retime (· + u)

lemma Legal.vertical {M : Osc p L} {R : Rack s p L} (h : R.Legal M) (u : ℝ) :
    (R.vertical u).Legal (M.shift u) :=
  fun j => (h j).vertical u

lemma vertical_zero : R.vertical 0 = R := by
  have hf : ((· + 0) : ℝ → ℝ) = id := funext add_zero
  rw [vertical, hf]
  rfl

lemma vertical_add (u v : ℝ) : R.vertical (u + v) = (R.vertical u).vertical v := by
  have hf : (· + (u + v)) = (· + u + v) := funext fun _ => (add_assoc ..).symm
  rw [vertical, hf]
  rfl

end Rack
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
