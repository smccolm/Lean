-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Print

/-!
# K recipes: syntax of records, sensors and scale frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Literal

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false


/-- A finite set of scales with a strict partial order (earlier = faster to infinity). -/
structure Frame where
  /-- Field of `Frame` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Frame.pick`, `ArithmeticIntersections.Measurements.Entropy.Literal.Frame.Total`. -/
  C : Type
  [finite : Finite C]
  /-- Field of `Frame` with type `C → C → Prop`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Frame.pick`, `ArithmeticIntersections.Measurements.Entropy.Literal.Frame.Total`. -/
  lt : C → C → Prop
  irrefl : ∀ c, ¬ lt c c
  trans {a b c} : lt a b → lt b c → lt a c
  /-- Always for finite posets; imposed for convenience. -/
  ranked : ∃ ρ : C → ℕ, ∀ a b, lt a b → ρ a < ρ b

attribute [instance] Frame.finite

namespace Frame

/-- In syntax, `Realizes` denotes `∀ a b, A.lt a b → ρ a < ρ b`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Frame.realizes_pick`, `ArithmeticIntersections.Measurements.Entropy.Literal.File.Back`. -/
def Realizes (A : Frame) (ρ : A.C → ℕ) : Prop :=
  ∀ a b, A.lt a b → ρ a < ρ b

/-- In syntax, `pick` denotes `A.ranked.choose`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Frame.realizes_pick`, `ArithmeticIntersections.Measurements.Entropy.Literal.File.deficit`. -/
def pick (A : Frame) : A.C → ℕ :=
  A.ranked.choose

lemma realizes_pick (A : Frame) : A.Realizes A.pick :=
  A.ranked.choose_spec

/-- In syntax, `Total` denotes `∀ a b, a ≠ b → A.lt a b ∨ A.lt b a`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Frame.total_seq`, `ArithmeticIntersections.Measurements.Entropy.Literal.Frame.Total.before`. -/
def Total (A : Frame) : Prop := ∀ a b, a ≠ b → A.lt a b ∨ A.lt b a

/-- Construction for syntax used in `ArithmeticIntersections.Measurements.Entropy.Literal.Frame.total_seq`. -/
abbrev seq (n : ℕ) : Frame where
  C := Fin n
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  ranked := ⟨Fin.val, fun _ _ => id⟩

lemma total_seq (n) : (seq n).Total :=
  fun _ _ e => lt_or_gt_of_ne (α := Fin n) e

/-- Series composition of frames. -/
def thenRel (A B : Frame) : A.C ⊕ B.C → A.C ⊕ B.C → Prop
  | .inl a, .inl b => A.lt a b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => B.lt a b


/-- Construction for syntax used in `ArithmeticIntersections.Measurements.Entropy.Literal.Frame.Total.before`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.frame`. -/
abbrev before (A B : Frame) : Frame where
  C := A.C ⊕ B.C
  lt := thenRel A B
  irrefl := by
    rintro (x|x)
    exact A.irrefl _
    exact B.irrefl _
  trans := by
    rintro (a|a) (b|b) (c|c) <;> simp only [thenRel]
    · exact A.trans
    case inr.inr.inr => exact B.trans
    all_goals simp
  ranked := by
    obtain ⟨m,hm⟩ := Finite.exists_le A.pick
    refine ⟨Sum.elim A.pick (fun c => m + 1 + B.pick c), ?_⟩
    rintro (x|x) (y|y) h
    · exact A.realizes_pick _ _ h
    · exact Nat.lt_of_le_of_lt (hm x) (Nat.lt_add_right _ (Nat.lt_succ_self m))
    · exact False.elim h
    · exact Nat.add_lt_add_left (B.realizes_pick _ _ h) _

lemma Total.before {A B} (a : Total A) (b : Total B) : (A.before B).Total := by
  rintro (x|x) (y|y) e
  · exact a _ _ (ne_of_apply_ne _ e)
  · exact .inl trivial
  · exact .inr trivial
  · exact b _ _ (ne_of_apply_ne _ e)

/-- Disjoint parallel composition. -/
inductive Parallel {I : Type} (A : I → Frame) : (Σ i, (A i).C) → (Σ i, (A i).C) → Prop
| earlier (i) {a b} : (A i).lt a b → Parallel A ⟨i,a⟩ ⟨i,b⟩


/-- Construction for syntax used in `ArithmeticIntersections.Measurements.Entropy.Literal.Step.base`. -/
abbrev parallel {I : Type} [Finite I] (A : I → Frame) : Frame where
  C := Σ i, (A i).C
  lt := Parallel A
  irrefl := by
    rintro _ ⟨i,h⟩
    exact (A i).irrefl _ h
  trans := by
    rintro _ _ _ ⟨i,h⟩ ⟨_,k⟩
    exact .earlier i ((A i).trans h k)
  ranked := by
    refine ⟨fun x => (A x.1).pick x.2, ?_⟩
    rintro _ _ ⟨i,h⟩
    exact (A i).realizes_pick _ _ h

end Frame

/-- Linear homogeneous in scale slots. -/
abbrev Dial (C : Type) := (C → ℝ) →ₗ[ℝ] ℝ

variable {C D E : Type}

namespace Dial

/-- In syntax, `tick` denotes `LinearMap.proj c`. -/
def tick (c : C) : Dial C := LinearMap.proj c

/-- Construction for syntax used in `ArithmeticIntersections.Measurements.Entropy.Literal.Dial.wire_apply`, `ArithmeticIntersections.Measurements.Entropy.Literal.Dial.clock`. -/
def wire (f : C → D) (x : Dial C) : Dial D where
  toFun t := x (t ∘ f)
  map_add' _ _ := x.map_add ..
  map_smul' _ _ := x.map_smul ..

@[simp] lemma wire_apply (f : C → D) (x : Dial C) (t) :
    wire f x t = x (t ∘ f) := rfl

/-- Construction for syntax used in `ArithmeticIntersections.Measurements.Entropy.Literal.Dial.read`. -/
def clock [Finite C] (ρ : C → ℕ) (x : Dial C) : Clock :=
  ⟨wire ρ x, by
    obtain ⟨n,hn⟩ := Finite.exists_le ρ
    filter_upwards [eventually_gt_atTop n] with m hm s t e
    exact congrArg x (funext fun i => e _ ((hn i).trans_lt hm))⟩

@[simp] lemma read [Finite C] (ρ : C → ℕ) (x : Dial C) (σ) :
    (clock ρ x).read σ = x (σ ∘ ρ) := rfl

end Dial

variable [VerticalSystem]

/-- An anchored tent sensor (axis site supplied by the record).
Alphabet X may be just the possible record symbols. -/
structure Pennant (V : Venue) (C L : Type) where
  /-- Field of `Pennant` with type `Apt V.N`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.map`, `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.tent`. -/
  ap : Apt V.N
  /-- Field of `Pennant` with type `Pole`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.map`, `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.tent`. -/
  pole : Pole
  /-- Field of `Pennant` with type `Band`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.map`, `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.cost`. -/
  band : Band
  /-- Field of `Pennant` with type `C`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.map`, `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.board`. -/
  tick : C
  /-- Field of `Pennant` with type `Palette`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.map`, `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.tent`. -/
  P : Palette
  allowed : P.F ∈ V.fields
  /-- Field of `Pennant` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.map`, `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.tent`. -/
  X : Type
  [finite : Finite X]
  /-- Field of `Pennant` with type `L → X`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.map`, `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.tent`. -/
  anchor : L → X
  /-- Field of `Pennant` with type `X → 𝓞 P.F`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.map`, `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.tent`. -/
  value : X → 𝓞 P.F
  /-- Field of `Pennant` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.map`, `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.cost`. -/
  W : ℝ
  nonneg : 0 ≤ W
  small (e : P.F →+* ℂ) (x) : ‖e (value x)‖ ≤ exp W

attribute [instance] Pennant.finite

/-- A record and its anchored sensors.
Axial iff x = 0. -/
structure Rod (V : Venue) (C L : Type) where
  /-- Field of `Rod` with type `Apt V.N`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.send`, `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.site`. -/
  ap : Apt V.N
  /-- Field of `Rod` with type `Dial C`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.send`, `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.site`. -/
  x : Dial C
  /-- Field of `Rod` with type `Dial C`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.send`, `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.site`. -/
  y : Dial C
  /-- Field of `Rod` with type `Code L`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.send`, `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.board`. -/
  code : Code L
  /-- Field of `Rod` with type `List (Pennant V C L)`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.cost`, `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.send`. -/
  flags : List (Pennant V C L)
  agrees : ∀ s ∈ flags, x = 0 ∧ info s.anchor = code

/-- In syntax, `Quiver` denotes `Multiset (Rod V C L)`. See `ArithmeticIntersections.Measurements.Entropy.Literal.File.Back`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.file`. -/
abbrev Quiver (V : Venue) (C L : Type) := Multiset (Rod V C L)

variable {V : Venue} {L M N : Type}

namespace Pennant

/-- In syntax, `cost` denotes `(1/s.band.a - 1/s.band.b)*s.W + 2*log 7/s.band.a`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.cost`. -/
def cost (s : Pennant V C L) :=
  (1/s.band.a - 1/s.band.b)*s.W + 2*log 7/s.band.a

/-- Construction for syntax used in `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.send`. -/
def map (f : C → D) (g : M → L) (s : Pennant V C L) : Pennant V D M :=
  { s with tick := f s.tick, anchor := s.anchor ∘ g }

/-- Forgetful to an ordinary tent. -/
def tent (n : ℕ) (d : Clock) (s : Pennant V C L) : Ordinary.Tent V L :=
  ⟨s.ap,s.pole,s.band,d,n,s.P,s.allowed,s.X,s.anchor,s.value,s.W,s.nonneg,s.small⟩

end Pennant

namespace Rod

/-- Construction for syntax used in `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.post`. -/
def bare (ap : Apt V.N) (x y : Dial C) (code : Code L) : Rod V C L :=
  ⟨ap,x,y,code,[],by simp⟩

/-- In syntax, `post` denotes `bare V.ap 0 y code`. -/
def post (y : Dial C) (code : Code L) : Rod V C L :=
  bare V.ap 0 y code

/-- In syntax, `cost` denotes `(r.flags.map Pennant.cost).sum`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Quiver.cost`. -/
def cost (r : Rod V C L) := (r.flags.map Pennant.cost).sum

/-- Combined scale rewire, label pull and vertical lift. -/
def send (f : C → D) (g : M → L) (d : Dial D) (r : Rod V C L) : Rod V D M where
  ap := r.ap
  x := Dial.wire f r.x
  y := Dial.wire f r.y + d
  code := r.code.pull g
  flags := r.flags.map (Pennant.map f g)
  agrees := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    obtain ⟨e,h⟩ := r.agrees a ha
    rw [e,← h]
    exact ⟨rfl,rfl⟩

variable (r : Rod V C L)

/-- In syntax, `site` denotes `r.ap.site ⟨r.x σ,r.y σ⟩`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.board`. -/
def site (σ : C → ℝ) := r.ap.site ⟨r.x σ,r.y σ⟩


/-- Construction for syntax used in `ArithmeticIntersections.Measurements.Entropy.Literal.Quiver.board`. -/
def board [Finite L] (σ : C → ℝ) : Pad V L :=
  record (r.site σ) r.code ⊔
  ((Multiset.ofList r.flags).map fun s =>
    ((s.tent 0 0).raw (σ s.tick)).vert (r.y σ)).sup

end Rod

namespace Quiver

/-- In syntax, `cost` denotes `(q.map Rod.cost).sum`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.file`. -/
def cost (q : Quiver V C L) := (q.map Rod.cost).sum

/-- In syntax, `send` denotes `q.map (Rod.send f g d)`. -/
def send (f : C → D) (g : M → L) (d : Dial D) (q : Quiver V C L) : Quiver V D M :=
  q.map (Rod.send f g d)

variable (q : Quiver V C L)

/-- In syntax, `board` denotes `(q.map fun r => r.board σ).sup`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Quiver.moved`, `ArithmeticIntersections.Measurements.Entropy.Literal.File.pad`. -/
def board [Finite L] (σ : C → ℝ) : Pad V L :=
  (q.map fun r => r.board σ).sup

/-- In syntax, `Reads` denotes `∀ r ∈ q, r.code ≤ x`. -/
def Reads (x : Code L) := ∀ r ∈ q, r.code ≤ x

/-- In syntax, `Separates` denotes `∀ a b : L, (∀ r ∈ q, r.code.rel a b) → a = b`. -/
def Separates :=
  ∀ a b : L, (∀ r ∈ q, r.code.rel a b) → a = b

/-- Coincident axial holdings are identities, not just
coincidences in one realization. -/
def Holds (y : Dial C) (x : Code L) : Prop :=
  ∀ a b : L, (∀ r ∈ q, r.x = 0 → r.y = y → r.code.rel a b) → x.rel a b

open scoped Classical in
/-- Signed response experiment. Use with a member r on axis with no flags.
Displacement z in vertical coordinate. -/
def moved [Finite L] (r : Rod V C L) (σ : C → ℝ) (z : ℝ) : Pad V L :=
  board (q - {r}) σ ⊔ axis r.code (r.y σ + z)


end Quiver

/-- Raw state, with the sum of its attached caps.
Certification by generation rules will be required. -/
structure File (V : Venue) where
  /-- Field of `File` with type `Frame`. See `ArithmeticIntersections.Measurements.Entropy.Literal.File.pad`, `ArithmeticIntersections.Measurements.Entropy.Literal.File.Back`. -/
  A : Frame
  /-- Field of `File` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Literal.File.pad`, `ArithmeticIntersections.Measurements.Entropy.Literal.File.Back`. -/
  L : Type
  [finite : Finite L]
  [nonempty : Nonempty L]
  /-- Field of `File` with type `Quiver V A.C L`. See `ArithmeticIntersections.Measurements.Entropy.Literal.File.pad`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.file`. -/
  q : Quiver V A.C L
  /-- Field of `File` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Literal.File.phi`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.file`. -/
  cap : ℝ

attribute [instance] File.finite File.nonempty

/-- Raw stock. -/
structure Bundle (V : Venue) where
  /-- Field of `Bundle` with type `File V`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.pr`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.base`. -/
  file : File V
  /-- Field of `Bundle` with type `Rod V file.A.C file.L`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.ports`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.offset`. -/
  port : Rod V file.A.C file.L
  mem : port ∈ file.q
  axial : port.x = 0

/-- A recipe with given inputs and output scales faster-part
prescribed as their disjoint parallel composition.
Output label type can be chosen, with product bijection `proj`. -/
structure Step {I : Type} (u : I → Bundle V) where
  /-- Field of `Step` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.pr`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.file`. -/
  L : Type
  [finite : Finite L]
  [nonempty : Nonempty L]
  /-- Field of `Step` with type `L ≃ ∀ i, (u i).file.L`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.pr`. -/
  proj : L ≃ ∀ i, (u i).file.L
  /-- Field of `Step` with type `Frame`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.file`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.slot`. -/
  tail : Frame
  total : tail.Total
  /-- Field of `Step` with type `I → Dial tail.C`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.offset`. -/
  pos : I → Dial tail.C
  /-- Field of `Step` with type `Quiver V tail.C L`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.file`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.outputs`. -/
  added : Quiver V tail.C L
  reads : added.Reads (⨆ i, (u i).port.code.pull (fun x => proj x i))

attribute [instance] Step.finite Step.nonempty

namespace Step

variable {I : Type} [Finite I] {u : I → Bundle V} (s : Step u)

/-- In syntax, `base` denotes `Frame.parallel fun i => (u i).file.A`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.slot`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.extra`. -/
abbrev base (u : I → Bundle V) : Frame :=
  Frame.parallel fun i => (u i).file.A

/-- In syntax, `frame` denotes `(base u).before s.tail`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.file`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.pass`. -/
abbrev frame := (base u).before s.tail

/-- In syntax, `pr` denotes `s.proj x i`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.pass`. -/
def pr (i) (x : s.L) : (u i).file.L := s.proj x i

/-- In syntax, `slot` denotes `Sum.inl ⟨i,c⟩`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.pass`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.offset`. -/
def slot (i : I) (c : (u i).file.A.C) : s.frame.C := Sum.inl ⟨i,c⟩

/-- In syntax, `extra` denotes `Sum.inr c`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.write`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.offset`. -/
def extra (c : s.tail.C) : s.frame.C := Sum.inr c


/-- In syntax, `offset` denotes `Dial.wire s.extra (s.pos i) - Dial.wire (s.slot i) (u i).port.y`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.pass`. -/
def offset (i) :=
  Dial.wire s.extra (s.pos i) - Dial.wire (s.slot i) (u i).port.y

/-- In syntax, `pass` denotes `Rod.send (s.slot i) (s.pr i) (s.offset i)`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.file`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.ports`. -/
def pass (i) : Rod V (u i).file.A.C (u i).file.L → Rod V s.frame.C s.L :=
  Rod.send (s.slot i) (s.pr i) (s.offset i)

/-- In syntax, `write` denotes `Rod.send s.extra id 0`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.outputs`. -/
def write : Rod V s.tail.C s.L → Rod V s.frame.C s.L :=
  Rod.send s.extra id 0

/-- In syntax, `ports` denotes `∑ᶠ i, ({s.pass i (u i).port} : Quiver V _ _)`. -/
def ports : Quiver V s.frame.C s.L :=
  ∑ᶠ i, ({s.pass i (u i).port} : Quiver V _ _)

/-- In syntax, `outputs` denotes `s.added.map s.write`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.file`. -/
def outputs : Quiver V s.frame.C s.L := s.added.map s.write

/-- Construction for syntax in terms of `ArithmeticIntersections.Measurements.VerticalSystem`, `ArithmeticIntersections.Measurements.Entropy.Desk.Venue`. -/
abbrev file : File V where
  A := s.frame
  L := s.L
  q := (∑ᶠ i, (u i).file.q.map (s.pass i)) + s.outputs
  cap := (∑ᶠ i, (u i).file.cap) + s.added.cost

end Step

/-- Admissible states for a given set of special initializations.
Generation witnesses supply all cap markings. States/stocks are presented
with actual names, record alphabets are up to bijective recoding (`Code`).
The chosen label and scale presentation of generated files is enough:
recipes always include renaming the scale slots of the input states to
disjoint slots. -/
inductive Generated (special : File V → Prop) : File V → Prop
| ordinary (F : File V) : F.A.Total → F.q.Separates → F.cap = F.q.cost → Generated special F
| special (F) : special F → Generated special F
| step {I : Type} [Finite I] (u : I → Bundle V) (s : Step u) :
    (∀ i, Generated special (u i).file) → Generated special s.file


namespace File
variable (F : File V)

/-- At resolution ρ. -/
def pad (ρ : F.A.C → ℕ) (σ : Scale) : Pad V F.L :=
  F.q.board (σ ∘ ρ)

/-- In syntax, `deficit` denotes `limUnder through (fun σ => (F.pad F.A.pick σ).loss p)`. See `ArithmeticIntersections.Measurements.Entropy.Literal.File.phi`. -/
def deficit (p : Nat.Primes) :=
  limUnder through (fun σ => (F.pad F.A.pick σ).loss p)

/-- In syntax, `phi` denotes `F.cap - ∑' p, F.deficit p`. -/
def phi := F.cap - ∑' p, F.deficit p

/-- Axial motion response. -/
structure Response (r : Rod V F.A.C F.L) (o : Pole) (e : ℝ) : Prop where
  mem : r ∈ F.q
  axial : r.x = 0
  free : r.flags = []
  tends (ρ) : F.A.Realizes ρ → ∀ d : ℝ,
    Tendsto (fun σ => (F.q.moved r (σ ∘ ρ) (d * o.sign)).rate - (F.pad ρ σ).rate)
      through (𝓝 (d*e))

/-- Back witness chosen for all realizations (alternative reading allowed:
`rigid = false`). -/
def Back (rigid : Bool) (W : Quiver V F.A.C F.L) (r : Rod V F.A.C F.L) (o : Pole) : Prop :=
  let good ρ y := W.Holds y r.code ∧
    Tendsto (fun σ => (r.y (σ ∘ ρ) - y (σ ∘ ρ)) * o.sign) through atTop
  (∀ ρ, F.A.Realizes ρ → ∃ y, good ρ y) ∧
    (rigid = true → ∃ y, ∀ ρ, F.A.Realizes ρ → good ρ y)

end File

/-- Interface to ordinary sensor price results for these files. -/
class Kit (V : Venue) : Prop where
  shape {C L : Type} [Finite L] [Nonempty L] (q : Quiver V C L) : Desk.Shape q.board
  nice {C L : Type} [Finite L] [Nonempty L] {q : Quiver V C L} (h : q.Separates) (σ) :
    (q.board σ).Nice
  loss_le {C L : Type} [Finite L] [Nonempty L] {q : Quiver V C L} (h : q.Separates) (σ p) :
    (q.board σ).loss p ≤ q.cost
  sum_loss {C L : Type} [Finite L] [Nonempty L] {q : Quiver V C L} (h : q.Separates)
    (σ) (S : Finset Nat.Primes) :
    ∑ p ∈ S, (q.board σ).loss p ≤ q.cost
  idle {C L : Type} [Finite L] [Nonempty L] {q : Quiver V C L} {x} (h : q.Reads x) :
    q.board 0 ≤ axis x 0

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
