-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Data.PNat.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ML
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Compression data

Data for the limit in Paper 4 `comp:row`, `comp:real`. A row will consist
of:

* `Msg ι B M` — what we install: coordinates of blur, choice of ordinary or
  smooth thermal experiment (smooth on at most one axis), message coordinate.
* `Mark ι B D` — the marked lattice to test, with a digit.
* Duration `T`, digit state on `D` (caps `[0,T]`).

We needn't specify a translated thermal index; those translated experiments
are obtained exactly by changing the message (by an integer number of signed
steps in blur units).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

/-- Scale for smooth thermal: small parameter δ=1/d and step η=1/(dq). -/
@[ext]
structure Scale where
  /-- Field of `Scale` with type `ℕ+`. See `LatticeModifications.Compression.Scale.beat_eq`, `LatticeModifications.Compression.Shot.lower`. -/
  d : ℕ+
  /-- Field of `Scale` with type `ℕ+`. See `LatticeModifications.Compression.Cell.at_step`, `LatticeModifications.Compression.Scale.α`. -/
  q : ℕ+

/-- In data, `η` denotes `1 / ((s.d.val : ℝ) * s.q.val)`. See `LatticeModifications.Compression.Scale.beat_eq`, `LatticeModifications.Compression.Scale.radius_beat`. -/
def Scale.η (s : Scale) : ℝ := 1 / ((s.d.val : ℝ) * s.q.val)

/-- Optional smoothing data. -/
@[ext]
structure Smooth (ι : Type) (M : Lab finiteKit) where
  /-- Field of `Smooth` with type `ι`. See `LatticeModifications.Compression.Smooth.Fair.pull`, `LatticeModifications.Compression.Box.apart_W`. -/
  axis : ι
  /-- Field of `Smooth` with type `Scale`. See `LatticeModifications.Compression.Smooth.Fair.pull`, `LatticeModifications.Compression.Probe.step`. -/
  scale : Scale
  /-- Field of `Smooth` with type `M → Bool`. See `LatticeModifications.Compression.Smooth.fair_iff`, `LatticeModifications.Compression.Smooth.Fair.pull`. -/
  bit : M → Bool

/-- A message on a fixed label M, and specification for its thermal experiment. -/
@[ext]
structure Msg (ι B : Type) (M : Lab finiteKit) where
  /-- Field of `Msg` with type `ι → ℝ`. See `LatticeModifications.Compression.Msg.pi_σ`, `LatticeModifications.Compression.Msg.peels_of_fine`. -/
  σ : ι → ℝ
  /-- Field of `Msg` with type `Option (Smooth ι M)`. See `LatticeModifications.Compression.Msg.pi_smooth`, `LatticeModifications.Compression.Msg.peels_of_fine`. -/
  smooth : Option (Smooth ι M)
  /-- Field of `Msg` with type `M → G ι B`. See `LatticeModifications.Compression.Msg.pi_m`, `LatticeModifications.Compression.Msg.peels_of_fine`. -/
  m : M → G ι B

/-- The marked lattice with digit. -/
structure Mark (ι B : Type) [AddCommGroup B] (D : ALab finiteKit) where
  /-- Field of `Mark` with type `ML ι B`. See `LatticeModifications.Compression.Mark.pi_J`, `LatticeModifications.Compression.Mark.J0_le`. -/
  J : ML ι B
  /-- Field of `Mark` with type `J →+ D`. See `LatticeModifications.Compression.Mark.mem_J0`, `LatticeModifications.Compression.Mark.pi_digit`. -/
  digit : J →+ D

variable {ι ι' B B' : Type} {M M' : Lab finiteKit} {D : ALab finiteKit}

/-- The sign, positive for true. -/
def Smooth.sign (s : Smooth ι M) (v : M) : ℤ := if s.bit v then 1 else -1

/-- In data, `Fair` denotes `Nat.card {v : M // s.bit v = true} = Nat.card {v : M // s.bit v = false}`. See `LatticeModifications.Compression.Smooth.fair_iff`, `LatticeModifications.Compression.Smooth.Fair.pull`. -/
def Smooth.Fair (s : Smooth ι M) : Prop :=
  Nat.card {v : M // s.bit v = true} = Nat.card {v : M // s.bit v = false}

/-- Conditions for data with fields `pos`, `fair`. See `LatticeModifications.Compression.Msg.Valid.pi`, `LatticeModifications.Compression.Msg.Valid.pad`. -/
structure Msg.Valid (w : Msg ι B M) : Prop where
  pos : ∀ i, 0 < w.σ i
  fair : ∀ s, w.smooth = some s → s.Fair

/-- Construction for data used in `LatticeModifications.Compression.Msg.Valid.pull_gate`, `LatticeModifications.Compression.Msg.Valid.pull_unif`. -/
def Msg.pull (w : Msg ι B M) (f : M' → M) : Msg ι B M' where
  σ := w.σ
  smooth := w.smooth.map fun s => ⟨s.axis, s.scale, s.bit ∘ f⟩
  m := w.m ∘ f

variable [AddCommGroup B] [AddCommGroup B']

/-- Conditions for data with fields `lattice`, `surj`. See `LatticeModifications.Compression.Mark.Valid.pi`, `LatticeModifications.Compression.Mark.Valid.push`. -/
structure Mark.Valid (J : Mark ι B D) : Prop where
  lattice : IsML J.J
  surj : Function.Surjective J.digit

/-- Period sublattice. -/
def Mark.J0 (J : Mark ι B D) : ML ι B :=
  J.digit.ker.map J.J.subtype

/-- Linear change of coordinates acting on the marked lattice. -/
def Mark.push (J : Mark ι B D) (L : V ι ≃ₗ[ℝ] V ι') (e : B ≃+ B') :
    Mark ι' B' D where
  J := J.J.push L e
  digit := J.digit.comp (J.J.moveEquiv L e).symm.toAddMonoidHom


@[simp] lemma Mark.push_digit (J : Mark ι B D) (L : V ι ≃ₗ[ℝ] V ι') (e : B ≃+ B') (x : J.J) :
    (J.push L e).digit (J.J.moveEquiv L e x) = J.digit x :=
  congrArg J.digit (AddEquiv.symm_apply_apply ..)

/-- Linear change of coordinates on the message, keeping axes of blur and blurs unchanged. -/
def Msg.push (w : Msg ι B M) (L : V ι ≃ₗ[ℝ] V ι) (e : B ≃+ B') :
    Msg ι B' M := ⟨w.σ, w.smooth, move L e ∘ w.m⟩

/-- Append a shift depending on an independent factor. -/
def Msg.pad (w : Msg ι B M) (P : Lab finiteKit) (f : P → G ι B) :
    Msg ι B (M.prod P) :=
  { w.pull Prod.fst with m := fun v => w.m v.1 + f v.2 }

/-- Volume term in `comp:cal`. -/
def volumeTerm [Fintype ι] (w : Msg ι B M) (J : ML ι B) : ℝ :=
  Real.log (J.vol / ∏ i, w.σ i)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
