-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request
public import OAI.ArithmeticGeometry.Langlands.AinfOrder.BranchDefs
public import OAI.ArithmeticGeometry.Langlands.LetterDefs

/-!
# Contacts and returns

Definitions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open AinfOrder
variable {p : ℕ} [Fact p.Prime]

/-- In root, `Thick` denotes `boxBracket p δ ∣ y`. See `ArithmeticIntersections.Mixed.Thick.mono`, `ArithmeticIntersections.Mixed.thick_zero`. -/
def Thick (δ : ℚ) (y : AinfC p) : Prop := boxBracket p δ ∣ y

/-- In root, `IsRoot` denotes `∃ δ : ℚ, 0 < δ ∧ Thick δ y`. See `ArithmeticIntersections.Mixed.Scope.thick`, `ArithmeticIntersections.Mixed.isRoot_zero`. -/
def IsRoot (y : AinfC p) : Prop := ∃ δ : ℚ, 0 < δ ∧ Thick δ y

variable {F : GField} (r : Request F) (ι : F →+* Cp p)

/-- In root, `σ` denotes `ι.comp (h⁻¹).toAlgHom.toRingHom`. See `ArithmeticIntersections.Mixed.twig`, `ArithmeticIntersections.Mixed.Request.At`. -/
def σ (h : F.G) : F →+* Cp p := ι.comp (h⁻¹).toAlgHom.toRingHom
/-- In root, `twig` denotes `branch p (σ ι h) (-k)`. See `ArithmeticIntersections.Mixed.Request.Hits`. -/
def twig (k : ℤ) (h : F.G) : AinfOrder p F := branch p (σ ι h) (-k)

namespace Request

/-- In root, `At` denotes `Uniform (σ ι r.g) r.π e`. See `ArithmeticIntersections.Mixed.Request.Local`. -/
def At (e : ℕ) : Prop := Uniform (σ ι r.g) r.π e
/-- In root, `Local` denotes `∃ e, r.At ι e`. -/
def Local : Prop := ∃ e, r.At ι e

/-- In root, `sheet` denotes `AinfOrder.sheet p (σ ι r.g) 0`. See `ArithmeticIntersections.Mixed.Request.letter_sub`, `ArithmeticIntersections.Mixed.Request.Return`. -/
def sheet : Set (AinfOrder p F) := AinfOrder.sheet p (σ ι r.g) 0

/-- In root, `letter` denotes `motion p (r.sheet ι) r.π y`. See `ArithmeticIntersections.Mixed.Request.letter_sub`, `ArithmeticIntersections.Mixed.Request.Hits`. -/
def letter (y : AinfC p) : AinfOrder p F := motion p (r.sheet ι) r.π y

/-- In root, `Close` denotes `boxSlice p (r.letter ι y) d = boxSlice p (r.letter ι y') d`. See `ArithmeticIntersections.Mixed.Request.Close.hits`, `ArithmeticIntersections.Mixed.Request.Close.mono`. -/
def Close (y y' : AinfC p) (d : ℚ) : Prop :=
  boxSlice p (r.letter ι y) d = boxSlice p (r.letter ι y') d

/-- In root, `Hits` denotes `boxSlice p (r.letter ι y) d = boxSlice p (twig ι k h) d`. See `ArithmeticIntersections.Mixed.Request.Hits.mono`, `ArithmeticIntersections.Mixed.Request.Close.hits`. -/
def Hits (k : ℤ) (h : F.G) (y : AinfC p) (d : ℚ) : Prop :=
  boxSlice p (r.letter ι y) d = boxSlice p (twig ι k h) d

/-- In root, `Return` denotes `r.sheet ι = AinfOrder.sheet p (σ ι h) (-k)`. See `ArithmeticIntersections.Mixed.Request.return_self`. -/
def Return (k : ℤ) (h : F.G) : Prop :=
  r.sheet ι = AinfOrder.sheet p (σ ι h) (-k)

end Request
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
