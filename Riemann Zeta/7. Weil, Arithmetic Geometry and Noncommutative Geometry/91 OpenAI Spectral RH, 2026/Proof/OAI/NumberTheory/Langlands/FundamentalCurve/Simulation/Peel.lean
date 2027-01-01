-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Lab
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Peeling principle: statement

Abstract contradiction mechanism for fc:orb:clarity,
using binary polarization instead of binomial amplification.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation
open scoped Ac Tensor Topology
open Filter

variable {C D : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
  (i : TFun C D) {I : C → Type}

/-- Operations on names. -/
structure Ops (I : C → Type) where
  /-- Field of `Ops` with type `Sb X → I X`. See `FundamentalCurve.Quill.Reel.old`, `FundamentalCurve.Quill.Reel.left`. -/
  old {X} : Sb X → I X
  /-- Field of `Ops` with type `Mor X Y → I X → I Y`. See `FundamentalCurve.Quill.Reel.push`, `FundamentalCurve.Quill.face_size`. -/
  push {X Y} : Mor X Y → I X → I Y
  /-- Field of `Ops` with type `I X → I X → I X`. See `FundamentalCurve.Quill.Reel.plus`, `FundamentalCurve.Simulation.PeelProof.either`. -/
  plus {X} : I X → I X → I X
  /-- Field of `Ops` with type `I X → I Y → I (X ⊗ₒ Y)`. See `FundamentalCurve.Quill.Reel.bass`, `FundamentalCurve.Quill.Reel.tandem`. -/
  both {X Y} : I X → I Y → I (X ⊗ₒ Y)
  both_push {X Y X' Y'} (f : Mor X X') (g : Mor Y Y') (a : I X) (b : I Y) :
    both (push f a) (push g b) = push (f ⊗ₐ g) (both a b)
  push_id {X} (a : I X) : push (aid _) a = a

/-- Conditions for peel with fields `exact`, `size`. See `FundamentalCurve.Simulation.PeelProof.sub_rank`, `FundamentalCurve.Simulation.PeelProof.can_mimic`. -/
structure Compared : Prop where
  exact : i.toAF.Exact
  size (X) : len D (i X) = len C X

variable (o : Ops I)

/-- True semantics without spectator. -/
structure Truth where
  /-- Field of `Truth` with type `I X → Sb (i X)`. See `FundamentalCurve.Quill.doff`, `FundamentalCurve.Quill.fray`. -/
  cut {X} : I X → Sb (i X)
  old {X} (U : Sb X) : cut (o.old U) = i.toAF.sub U
  push {X Y} (f : Mor X Y) (a : I X) : cut (o.push f a) = (i.map f).push (cut a)
  plus {X} (a b : I X) : cut (o.plus a b) = cut a ⊔ cut b
  both {X Y} (a : I X) (b : I Y) :
    cut (o.both a b) = (i.mul X Y).hom.push ((cut a).tensor (cut b))

/-- In peel, `size` denotes `fun {_} a => rk (t.cut a)`. See `FundamentalCurve.Quill.face_size`, `FundamentalCurve.Quill.true_size`. -/
def Truth.size {i : TFun C D} {o : Ops I} (t : Truth i o) : Size I := fun {_} a => rk (t.cut a)

/-- Sizes from some concrete independent world (e.g. any nearby point). -/
def Possible (s : Size I) : Prop :=
  ∃ (D : Ac.{0}) (_ : Abel D) (_ : Tensor D) (_ : Measured D) (_ : TensorMeasured D)
    (i : TFun C D) (t : Truth i o), Compared i ∧ (∀ {X} (x : I X), s x = t.size x)

/-- In peel, `pairRead` denotes `(H ◁ₐ (i.mul X Y).inv).push`. See `FundamentalCurve.Simulation.PeelProof.read_id`, `FundamentalCurve.Simulation.PeelProof.bench_either`. -/
def pairRead (H : D) {X Y : C} : Sb (H ⊗ₒ i (X ⊗ₒ Y)) → Sb (H ⊗ₒ (i X ⊗ₒ i Y)) :=
  (H ◁ₐ (i.mul X Y).inv).push

/-- In peel, `leftCyl` denotes `(tAssoc ..).hom.push ((tRight Y).sub u)`. See `FundamentalCurve.Simulation.PeelProof.home_both`, `FundamentalCurve.Simulation.PeelProof.left_push`. -/
def leftCyl {H X : D} (u : Sb (H ⊗ₒ X)) (Y : D) : Sb (H ⊗ₒ (X ⊗ₒ Y)) :=
  (tAssoc ..).hom.push ((tRight Y).sub u)

/-- In peel, `rightCyl` denotes `(H ◁ₐ (tBraid Y X).hom).push (leftCyl v X)`. See `FundamentalCurve.Simulation.PeelProof.home_both`, `FundamentalCurve.Simulation.PeelProof.right_push`. -/
def rightCyl {H Y : D} (X : D) (v : Sb (H ⊗ₒ Y)) : Sb (H ⊗ₒ (X ⊗ₒ Y)) :=
  (H ◁ₐ (tBraid Y X).hom).push (leftCyl v X)

/-- Weaker semantics with spectator. -/
structure Bench where
  /-- Field of `Bench` with type `D`. See `FundamentalCurve.Quill.Stroke.goods`, `FundamentalCurve.Simulation.PeelProof.exhaust`. -/
  H : D
  /-- Field of `Bench` with type `I X → Sb (H ⊗ₒ i X)`. See `FundamentalCurve.Simulation.PeelProof.home_both`, `FundamentalCurve.Simulation.PeelProof.Probe.apply`. -/
  cut {X} : I X → Sb (H ⊗ₒ i X)
  old {X} (U : Sb X) : cut (o.old U) = (tLeft H).sub (i.toAF.sub U)
  push {X Y} (f : Mor X Y) (a : I X) : cut (o.push f a) = (H ◁ₐ i.map f).push (cut a)
  plus {X} (a b : I X) : cut (o.plus a b) = cut a ⊔ cut b
  left {X} (a : I X) (Y) :
    pairRead i H (cut (o.both a (o.old (⊤ : Sb Y)))) = leftCyl (cut a) (i Y)
  right {Y} (X) (b : I Y) :
    pairRead i H (cut (o.both (o.old (⊤ : Sb X)) b)) = rightCyl (i X) (cut b)
  both {X Y} (a : I X) (b : I Y) :
    pairRead i H (cut (o.both a b)) ≤ leftCyl (cut a) (i Y) ⊓ rightCyl (i X) (cut b)

/-- In peel, `Home` denotes `Bench (TFun.id C) o`. See `FundamentalCurve.Simulation.PeelProof.home_both`, `FundamentalCurve.Simulation.PeelProof.Probe.apply`. -/
abbrev Home := Bench (TFun.id C) o

/-- Sizes approximated by home (not necessarily independent) benches. -/
def Approaches (s : Size I) : Prop :=
  ∃ (A : Type) (l : Filter A) (B : A → Home o),
    l.NeBot ∧ (∀ᶠ a in l, 0 < len C (B a).H) ∧
    ∀ {X} (x : I X), Tendsto (fun a => rk ((B a).cut x) / len C (B a).H) l (𝓝 (s x))

variable {i o}

/-- In peel, `delivered` denotes `((i.mul B.H X).inv ≫ₐ f ▷ₐ i X).push (i.toAF.sub (B.cut x))`. See `FundamentalCurve.Simulation.PeelProof.Probe.apply`, `FundamentalCurve.Simulation.PeelProof.delivered_drop`. -/
def delivered (B : Home o) (j : Bench i o) (f : Mor (i B.H) j.H)
    {X} (x : I X) : Sb (j.H ⊗ₒ i X) :=
  ((i.mul B.H X).inv ≫ₐ f ▷ₐ i X).push (i.toAF.sub (B.cut x))

/-- Home benches nearly surject onto j, with finite budget. -/
def Delivered (j : Bench i o) : Prop :=
  ∃ (B : ℕ → Home o) (f : ∀ n, Mor (i (B n).H) j.H) (M : ℝ),
    (∀ᶠ n in atTop, len C (B n).H ≤ M) ∧
    ∀ {X} (x : I X),
      (∀ᶠ n in atTop, delivered (B n) j (f n) x ≤ j.cut x) ∧
        Tendsto (fun n => rk (delivered (B n) j (f n) x)) atTop (𝓝 (rk (j.cut x)))

/-- Names nearly full in a region fill the right factor in the bench. -/
def Fills (j : Bench i o) (region : Set (Size I)) : Prop :=
  ∀ {X} (x : I X) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {Y} (y : I Y), (∀ s ∈ region, (1-δ) * len C Y ≤ s y) →
      (rk (j.cut x)-ε) * len C Y ≤ rk (j.cut (o.both x y))

/-- Under any old quotient of the right size, the response of x in the
region is at least p. -/
def Seen (t : Truth i o) (region : Set (Size I)) {X} (x : I X) (p : ℝ) : Prop :=
  ∀ (U : Sb X), rk U = rk (t.cut x) → ∀ s ∈ region,
    p * len C U.quot ≤ s (o.push U.proj x)

/-- In these circumstances, projecting along the true answer in the bench
cannot give a tiny response. -/
class Peel : Prop where
  bound {C D : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
      [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
      {i : TFun C D} {I : C → Type} {o : Ops I}
      {region : Set (Size I)} (t : Truth i o) (j : Bench i o)
      {X} {x : I X} {p : ℝ} :
    CanSimulate C → Compared i → Approaches o t.size →
    Delivered j → Fills j region →
    (∀ s ∈ region, Possible o s) →
    Seen t region x p → 0 < p → p ≤ 1 →
    p * len D j.H * len D (t.cut x).quot / 4 ≤
      rk ((j.H ◁ₐ (t.cut x).proj).push (j.cut x))

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation
