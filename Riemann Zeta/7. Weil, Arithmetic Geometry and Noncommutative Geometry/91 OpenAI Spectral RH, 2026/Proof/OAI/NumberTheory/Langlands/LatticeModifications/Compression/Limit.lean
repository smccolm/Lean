-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Stage.Finite
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Act

/-!
# Real interpolation of compression

Definitions via limits (`comp:grid`, `comp:real`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Filter

variable {ι B : Type}

/-- Coordinates normalized to blur units. -/
def scaled (σ : ι → ℝ) (x : V ι) : V ι := fun i => x i / σ i

/-- A linear map is close to the identity in scaled axes. Sup-to-sup norm. -/
def NearId [Fintype ι] (σ : ι → ℝ) (L : V ι → V ι) (ε : ℝ) : Prop :=
  ∀ x, ‖scaled σ (L x - x)‖ ≤ ε * ‖scaled σ x‖

/-- Small box error. -/
def Box.Good (b : Box ι) (ε : ℝ) : Prop :=
  ∀ i, 1 ≤ ε * (b i).bins.val ∧ 1 ≤ ε * (b i).depth.val

/-- Approximation data. -/
structure Trial (ι B : Type) (M : Lab finiteKit) where
  /-- Field of `Trial` with type `V ι ≃ₗ[ℝ] V ι`. See `LatticeModifications.Compression.Trial.Good.portrait`, `LatticeModifications.Compression.Trial.Good.round_close`. -/
  change : V ι ≃ₗ[ℝ] V ι
  /-- Field of `Trial` with type `M → G ι B`. See `LatticeModifications.Compression.Trial.pi`, `LatticeModifications.Compression.Trial.msg`. -/
  coord : M → G ι B
  /-- Field of `Trial` with type `Stage ι B`. See `LatticeModifications.Compression.Trial.input_pi`, `LatticeModifications.Compression.Trial.round_mem`. -/
  stage : Stage ι B

variable [Fintype ι] [AddCommGroup B] {M : Lab finiteKit} {D : ALab finiteKit}
variable {H : Geo finiteKit}


namespace Trial

/-- Construction for limit used in `LatticeModifications.Compression.Trial.Good.vol`, `LatticeModifications.Compression.Trial.msg_valid`. -/
def msg (t : Trial ι B M) (w : Msg ι B M) : Msg ι B M :=
  { w with m := t.coord }

/-- In limit, `mark` denotes `J.push t.change (.refl B)`. See `LatticeModifications.Compression.Trial.mark_pi`, `LatticeModifications.Compression.Trial.Good.vol`. -/
def mark (t : Trial ι B M) (J : Mark ι B D) : Mark ι B D :=
  J.push t.change (.refl B)

/-- Conditions for limit with fields including `change`, `coord`. See `LatticeModifications.Compression.Trial.Good.pi`, `LatticeModifications.Compression.Trial.Good.pad`. -/
structure Good (t : Trial ι B M) (w : Msg ι B M) (J : Mark ι B D) (ε : ℝ) : Prop where
  change : NearId w.σ t.change ε
  coord (v : M) : ‖scaled w.σ ((t.coord v).1 - t.change (w.m v).1)‖ ≤ ε
  tag (v : M) : (t.coord v).2 = (w.m v).2
  valid : t.stage.Valid (t.msg w) (t.mark J)
  box : t.stage.b.Good ε

/-- In limit, `input` denotes `t.stage.input (t.msg w) (t.mark J) T x`. See `LatticeModifications.Compression.Trial.input_pi`, `LatticeModifications.Compression.Trial.stay_input`. -/
def input (t : Trial ι B M) (w : Msg ι B M) (J : Mark ι B D)
    (T : ℝ) (x : State H D.lab) :=
  t.stage.input (t.msg w) (t.mark J) T x

end Trial

/-- Approximation filter (not requiring full boxes). -/
def trials (w : Msg ι B M) (J : Mark ι B D) : Filter (Trial ι B M) :=
  ⨅ ε : ℝ, ⨅ (_ : 0 < ε), principal {t | t.Good w J ε}

/-- Compressed row output. Digit state x needs caps [0,T]. -/
def compress (w : Msg ι B M) (J : Mark ι B D) (T : ℝ)
    (x : State H D.lab) : State H M :=
  limUnder (trials w J) fun t => extract T (t.input w J T x)


/-- Activation deficit of the row. Absolute length units
(so at repetition rate w₀, divide by w₀ T for the relative deficit δ). -/
def cost (w : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : ℝ :=
  limUnder (trials w J) fun t => deficit T (t.input w J T x)

/-- Reduced coordinate of the row. Absolute metric units (√w₀ T R). -/
def red (w : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : ℝ :=
  limUnder (trials w J) fun t => reduced T (t.input w J T x)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
