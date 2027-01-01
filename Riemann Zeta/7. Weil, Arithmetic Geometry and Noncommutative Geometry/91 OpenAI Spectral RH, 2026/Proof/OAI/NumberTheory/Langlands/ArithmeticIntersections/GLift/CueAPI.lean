-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Cue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good

/-! Access to cue inequalities. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
open Arith EN

/-- Conditions for cue api with fields `cues`, `cuesAt`. See `ArithmeticIntersections.GLift.cueAPI`, `ArithmeticIntersections.GLift.CueAPI.proved`. -/
class CueAPI : Prop where
  cues {K : LabelKit} {R : Arith} [HaveSun] [Full R] {N : Sky K R}
    (G : GLift N) [G.Good] : G.Cues
  cuesAt {K : LabelKit} {R : Arith} [HaveSun] [Full R] {N : Sky K R}
    (G : GLift N) [G.Good] : G.CuesAt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
