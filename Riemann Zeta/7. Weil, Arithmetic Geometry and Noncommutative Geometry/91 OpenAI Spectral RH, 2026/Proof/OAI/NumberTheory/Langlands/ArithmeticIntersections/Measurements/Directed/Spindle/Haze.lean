-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Vapor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.World

/-! # The generic deck recipe with the full Gaussian space -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open CategoryTheory.Langlands

variable {I : Type} {c : Clock I}
variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {k : Kit C} {F : Frame c D} {M : Motor k F}

variable (h : F.Valid)

/-- In haze, `haze` denotes `⟨g, Vapor.read⟩`. See `ArithmeticIntersections.Measurements.Directed.Spindle.haze_law`, `ArithmeticIntersections.Measurements.Directed.Spindle.haze_wire`. -/
def haze (g : Pigment M) : Ink M (Vapor h) :=
  ⟨g, Vapor.read⟩

/-- Construction for haze used in `ArithmeticIntersections.Measurements.Directed.Spindle.haze_cone`, `ArithmeticIntersections.Measurements.Directed.Spindle.haze_wire`. -/
def Vapor.gap : Pricing.Gap (Vapor h) where
  d a b := a.read.d b.read
  nonneg _ _ := Assignment.d_nonneg ..
  symm _ _ := Assignment.d_comm ..
  self _ := Assignment.d_self ..

variable [PairAPI.{0}]

theorem haze_cone {x y : Assignment F} (p : Assignment.Wedge x y) :
    Eucone (Vapor.gap h).d p.S (Vapor.encode h ∘ p.put) := by
  refine ⟨p.zero_mem, p.add_mem, p.smul_mem, ?_, ?_⟩
  · simp [p.put_zero, Vapor.encode_zero]
  · intro a b ha hb
    change (Vapor.read _).d (Vapor.read _) = _
    simp [Vapor.read_encode h (p.gaussian ha), Vapor.read_encode h (p.gaussian hb),
      p.d_put ha hb]

variable [SingAPI D] (g : Pigment M) (o : Observation I C)

theorem haze_wire [QLinear C] (l : M.Law) :
    ((haze h g).deck o).WireLaw c.timer k (Vapor.gap h).d :=
  Ink.wire_law _ l h Vapor.gaussian (fun _ _ ↦ rfl)

omit [PairAPI.{0}] in
theorem haze_law [QLinear C] (l : M.Law) (mass : ∀ X, len D (M.obj X) = X.mass)
    (obs : o.Law c.timer k) (scan : (haze h g).Scan o) :
    ((haze h g).deck o).Law c.timer k :=
  Ink.deck_law _ l mass obs (fun a ↦ a.gaussian.choose_spec.toCharge) scan

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
