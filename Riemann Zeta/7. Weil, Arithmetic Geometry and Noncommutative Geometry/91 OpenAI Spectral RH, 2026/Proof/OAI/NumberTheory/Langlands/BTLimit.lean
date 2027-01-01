-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.BT.Frame
public import OAI.NumberTheory.Langlands.RankLimit

/-!
# Ultralimits of bounded points in BT lattices (definitions)

Built from rank limits on windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {I : Type*} {X : I → Type*} {Y : Type*}
  [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
  [Lattice Y] [Ranked Y] [BT Y]

/-- Data for btlimit with fields `win`, `layer_win`. See `BTLimit.mono`, `BTLimit.nonneg`. -/
structure BTLimit (U : UFrame I) (o : ∀ i, X i) (c : I → ℝ) (p : Y) where
  /-- Field of `BTLimit` with type `PosReal) : RankLimit U (fun i => BTWin (o i) w) c (BTWin p w)`. See `BTLimit.lim_make`, `BTLimit.view_lim`. -/
  win (w : PosReal) : RankLimit U (fun i => BTWin (o i) w) c (BTWin p w)
  layer_win {w a v} (h : Fits w a v) (x) :
    BTWin.layer a v (win w x) = win v (fun i => BTWin.layer a v (x i))

open Filter BT

/-- In btlimit, `StdBound` denotes `∃ f : Frame, ∀ᶠ i in U.f, f.Has (o i) (x i)`. See `BT.StdBound.inf`, `BT.StdBound.sup`. -/
def BT.StdBound (U : UFrame I) (o x : ∀ i, X i) : Prop :=
  ∃ f : Frame, ∀ᶠ i in U.f, f.Has (o i) (x i)

namespace BTLimit

variable {U : UFrame I} {o : ∀ i, X i} {p : Y} {c : I → ℝ} (t : BTLimit U o c p)

/-- Predicate for btlimit used in `BTLimit.has_reads`, `BTLimit.reads_lim`. -/
def Reads (x : ∀ i, X i) (y : Y) : Prop :=
  ∀ f : Frame, (∀ᶠ i in U.f, f.Has (o i) (x i)) →
    y = f.make (t.win f.w (fun i => f.view (o i) (x i)))

/-- Construction for btlimit used in `BTLimit.mono`, `BTLimit.has_lim`. -/
def lim (x : ∀ i, X i) : Y :=
  letI : Inhabited Y := ⟨p⟩
  Classical.epsilon (t.Reads x)

end BTLimit
end OAI.NumberTheory.Langlands
