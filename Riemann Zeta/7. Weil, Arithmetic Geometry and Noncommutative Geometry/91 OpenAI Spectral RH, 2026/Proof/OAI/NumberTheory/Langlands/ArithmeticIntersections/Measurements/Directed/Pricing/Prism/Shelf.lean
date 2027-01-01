-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.WireLaw
public import OAI.NumberTheory.Langlands.Shape

/-!
# The rack of register baths for D:curve.

A `Letter` is a nonempty finite alphabet, with its log dimension.
For finite register set ι with alphabets d, take n² copies. Each register
is a box with energy equal to n² times its log dimension; the external
product is the `shelf`. Apply any rational matrix on the product alphabet
of words to this shelf, by its `index` equivalence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Prism

/-- A register alphabet, caching the log dimension for definitional convenience. -/
structure Letter where
  /-- Field of `Letter` with type `Type`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.full`. -/
  sym : Type
  fin : Finite sym
  nonempty : Nonempty sym
  /-- Field of `Letter` with type `ℝ`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.spend`. -/
  size : ℝ
  size_eq : size = log (Nat.card sym)

attribute [instance] Letter.fin Letter.nonempty

/-- In shelf, `letter` denotes `⟨α, inferInstance,inferInstance, _, rfl⟩`. -/
abbrev letter (α : Type) [Finite α] [Nonempty α] : Letter :=
  ⟨α, inferInstance,inferInstance, _, rfl⟩

/-- Construction for shelf in terms of `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.Letter`. -/
abbrev bit : Letter :=
  ⟨Bool, inferInstance,inferInstance, log 2, by simp [Nat.card_eq_fintype_card]⟩

variable {I ι : Type} (t : Timer I)

/-- In shelf, `day` denotes `Fin (t.n i ^ 2)`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.full`. -/
abbrev day (i : I) := Fin (t.n i ^ 2)

/-- In shelf, `full` denotes `day t i → a.sym`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.emp`, `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.post`. -/
abbrev full (a : Letter) (i : I) := day t i → a.sym

/-- In shelf, `battery` denotes `Box.model (full t a i)`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.roll`, `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.shelf`. -/
abbrev battery (a : Letter) (i : I) := Box.model (full t a i)

/-- In shelf, `spend` denotes `((t.n i ^ 2 : ℕ) : ℝ) * a.size`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.shelf`. -/
abbrev spend (a : Letter) (i : I) := ((t.n i ^ 2 : ℕ) : ℝ) * a.size

/-- In shelf, `tape` denotes `∀ j, full t (d j) i`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.roll_obj`, `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.emp`. -/
abbrev tape (d : ι → Letter) (i : I) := ∀ j, full t (d j) i

/-- Construction for shelf used in `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.roll`. -/
abbrev emp (d : Shape.one.pos → Letter) (i) :
    Box.Model (tape t d i) :=
  ⟨.one, ⟨(fun _ j => nomatch j),fun _ => (), fun _ => rfl,
    fun _ => funext fun j => nomatch j⟩⟩

/-- Construction for shelf used in `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.roll_obj`, `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.showTape`. -/
abbrev roll (s : Shape) : ∀ (d : s.pos → Letter) (i : I), Box.Model (tape t d i) :=
  Shape.rec (motive := fun s => ∀ (d : s.pos → Letter) i, Box.Model (tape t d i))
    (emp t)
    (fun d i => (battery t (d ()) i).reindex
      (Equiv.piUnique (fun j : Unit => full t (d j) i)).symm)
    (fun a b l r d i => ((l (d ∘ Sum.inl) i).prod (r (d ∘ Sum.inr) i)).reindex
      (Equiv.sumPiEquivProdPi (fun j : a.pos ⊕ b.pos => full t (d j) i)).symm)
    s

variable {V H : Type}

/-- The external product of register baths, with assigned charges. -/
abbrev shelf (s : Shape) (d : s.pos → Letter) (x : s.pos → H) :
    Rack I V H :=
  s.fold .one Rack.pair fun j => .hor (fun i => (battery t (d j) i).box) (spend t (d j)) (x j)

section
variable (C : Ac.{0}) [Tensor C]

lemma roll_obj (s : Shape) (d : s.pos → Letter) (x : s.pos → H) (i) :
    (roll t s d i).box.obj C = (shelf t s d x).obj i := by
  induction s with
  | one => rfl
  | leaf => rfl
  | pair _ _ l r =>
    exact congrArg₂ (· ⊗ₒ ·)
      (l (d ∘ Sum.inl) (x ∘ Sum.inl)) (r (d ∘ Sum.inr) (x ∘ Sum.inr))

variable [QLinear C]

/-- In shelf, `relocate` denotes `h ▸ id`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.showTape`. -/
abbrev relocate {A B : C} (h : A = B) : Mor A A → Mor B B := h ▸ id

/-- Construction for shelf used in `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.showOn`. -/
abbrev showTape (s : Shape) (d : s.pos → Letter) (x : s.pos → H) (i : I)
    (f : Matrix (tape t d i) (tape t d i) ℚ) :
    Mor ((shelf (V := C) t s d x).obj i) ((shelf t s d x).obj i) :=
  relocate C (roll_obj t C s d x i) ((roll t s d i).mat C (roll t s d i) f)
end

variable {s : Shape} (e : s.pos ≃ ι) (d : ι → Letter)

/-- Tape equivalence when registers labeled by ι. -/
abbrev post (i) : tape t (d ∘ e) i ≃ tape t d i :=
  Equiv.piCongrLeft (fun j => full t (d j) i) e

/-- In shelf, `showOn` denotes `showTape t C s (d ∘ e) (x ∘ e) i (f.submatrix (post t e d i) (post t e d i))`. -/
abbrev showOn (x : ι → H) (C : Ac.{0}) [Tensor C] [QLinear C] (i : I)
    (f : Matrix (tape t d i) (tape t d i) ℚ) :=
  showTape t C s (d ∘ e) (x ∘ e) i (f.submatrix (post t e d i) (post t e d i))

end Prism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
