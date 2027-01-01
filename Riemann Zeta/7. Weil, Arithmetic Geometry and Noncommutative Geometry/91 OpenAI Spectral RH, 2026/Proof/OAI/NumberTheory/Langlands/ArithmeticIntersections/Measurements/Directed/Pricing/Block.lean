-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.World
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BoxAlg
import OAI.Probability.Langlands.Call

/-!
# Wire blocks

Preliminary operations on horizontal baths. A block is a family of
boxes with an energy assignment. A flow between blocks declares the rate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Probability.Langlands

open Filter Real
open scoped Ac Topology

/-- Data for block with fields `box`, `energy`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Hot.cool`, `ArithmeticIntersections.Measurements.Directed.Pricing.Hot.mass`. -/
structure Block (I : Type) where
  /-- Field of `Block` with type `I → Box`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Block.card_shape`, `ArithmeticIntersections.Measurements.Directed.Pricing.code_block`. -/
  box : I → Box
  /-- Field of `Block` with type `I → ℝ`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Prism.step`, `ArithmeticIntersections.Measurements.Directed.Pricing.code_block`. -/
  energy : I → ℝ

variable {I : Type}

namespace Block

/-- In block, `obj` denotes `(X.box i).obj C`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.cut`, `ArithmeticIntersections.Measurements.Directed.Pricing.World.clean_pure`. -/
abbrev obj (C : Ac.{0}) [Tensor C] (X : Block I) (i : I) :=
  (X.box i).obj C

/-- In block, `rack` denotes `.hor X.box X.energy h`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Hot.mass`, `ArithmeticIntersections.Measurements.Directed.Pricing.deposit_link`. -/
abbrev rack {V H : Type} (X : Block I) (h : H) : Rack I V H :=
  .hor X.box X.energy h

/-- In block, `Valid` denotes `WireSize t X.box X.energy`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Block.valid_one`, `ArithmeticIntersections.Measurements.Directed.Pricing.Block.Valid.prod`. -/
abbrev Valid (t : Timer I) (X : Block I) :=
  WireSize t X.box X.energy

/-- In block, `one` denotes `⟨fun _ => .one,0⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Block.valid_one`, `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.one`. -/
abbrev one : Block I :=
  ⟨fun _ => .one,0⟩

/-- In block, `prod` denotes `⟨fun i => (X.box i).prod (Y.box i), X.energy + Y.energy⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Block.Valid.prod`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.clean3`. -/
abbrev prod (X Y : Block I) : Block I :=
  ⟨fun i => (X.box i).prod (Y.box i), X.energy + Y.energy⟩

lemma Valid.prod {t : Timer I} {X Y} (a : Valid t X) (b : Valid t Y) :
    (X.prod Y).Valid t :=
  WireSize.prod a b

lemma valid_one (t : Timer I) : Valid t one := wireSize_one t

end Block

/-- Data for block with fields `src`, `tgt`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.Valid.prod`, `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.Mat`. -/
structure Flow (I : Type) where
  /-- Field of `Flow` with type `Block I`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.cut`, `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.Mat`. -/
  src : Block I
  /-- Field of `Flow` with type `Block I`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.cut`, `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.Mat`. -/
  tgt : Block I
  /-- Field of `Flow` with type `ℝ`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.prod`, `ArithmeticIntersections.Measurements.Directed.Pricing.Gate.offer`. -/
  rate : ℝ

namespace Flow

/-- Conditions for block with fields `src`, `tgt`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.valid_one`, `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.Valid.prod`. -/
structure Valid (t : Timer I) (F : Flow I) : Prop where
  src : F.src.Valid t
  tgt : F.tgt.Valid t
  rate : Rate t (F.tgt.energy - F.src.energy) F.rate

/-- In block, `one` denotes `⟨.one,.one,0⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.valid_one`. -/
abbrev one : Flow I :=
  ⟨.one,.one,0⟩

/-- In block, `prod` denotes `⟨F.src.prod G.src, F.tgt.prod G.tgt, F.rate+G.rate⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.Valid.prod`. -/
abbrev prod (F G : Flow I) : Flow I :=
  ⟨F.src.prod G.src, F.tgt.prod G.tgt, F.rate+G.rate⟩

/-- In block, `Mat` denotes `Matrix (F.tgt.box i).Ix (F.src.box i).Ix ℚ`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Flow.map`, `ArithmeticIntersections.Measurements.Directed.Pricing.Gate.Reads`. -/
abbrev Mat (F : Flow I) (i : I) :=
  Matrix (F.tgt.box i).Ix (F.src.box i).Ix ℚ

/-- In block, `map` denotes `(F.src.box i).mat C (F.tgt.box i) M`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Gate.offer`, `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.late`. -/
abbrev map (C : Ac.{0}) [Tensor C] [QLinear C] (F : Flow I) (i : I) (M : F.Mat i) :
    Mor (F.src.obj C i) (F.tgt.obj C i) :=
  (F.src.box i).mat C (F.tgt.box i) M

lemma valid_one (t : Timer I) : Valid t one :=
  ⟨Block.valid_one t, Block.valid_one t, by
    change Rate t (0-0) 0
    rw [sub_self]
    exact rate_zero t⟩

lemma Valid.prod {t : Timer I} {F G} (a : Valid t F) (b : Valid t G) :
    (F.prod G).Valid t :=
  ⟨a.src.prod b.src, a.tgt.prod b.tgt,by
    change Rate t (F.tgt.energy + G.tgt.energy - (F.src.energy + G.src.energy)) _
    rw [add_sub_add_comm]
    exact a.rate.add b.rate⟩

end Flow

/-! ## Horizontal links -/

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable (w : World I C H)

/-- Vanishing criterion on vertical baths. -/
lemma World.call_eq_zero {A B : Rack I C H} {f} (s : w.Safe A B f)
    (a : A.Flat) (b : B.Flat) {x}
    (h : ∀ᶠ j in w.b.obs.fl,
      let i := w.b.obs.proj j
      callPayoff ((w.b.obs.read j).law (A.dress i) (B.dress i) (f i)) (w.t.N i*x) = 0) :
    w.b.call A B f x = 0 := by
  apply tendsto_nhds_unique (w.law.scan s a b x)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with j hj
  exact (mul_eq_zero_of_right _ hj).symm

lemma World.clean_flat {A B : Rack I C H} {f} (s : w.Safe A B f)
    (a : A.Flat) (b : B.Flat)
    (h : ∀ᶠ j in w.b.obs.fl,
      let i := w.b.obs.proj j
      (w.b.obs.read j).clean (A.dress i) (B.dress i) (f i)) :
    w.b.clean A B f :=
  w.call_eq_zero s a b (by simpa only [mul_zero])

variable {X Y : Block I}

lemma World.clean_pure (a : X.Valid w.t) (b : Y.Valid w.t) (e : X.energy = Y.energy)
    (x : H) (f : Arr (X.obj C) (Y.obj C))
    (h : ∀ i, Box.Pure (X.box i) (Y.box i) (f i)) :
    w.b.clean (X.rack x) (Y.rack x) f := by
  -- WireLaw wants literally the same energy
  obtain ⟨_,_⟩ := X; obtain ⟨_,_⟩ := Y
  cases e
  choose m hm using h
  rw [← funext hm]
  exact w.wire.matrix a b m x

namespace Link

/-- Construction for block used in `ArithmeticIntersections.Measurements.Directed.Pricing.Overt.fuse`. -/
def fuse (a : X.Valid w.t) (b : Y.Valid w.t) (x : H) :
    Link w ((X.rack x).pair (Y.rack x)) ((X.prod Y).rack x) :=
  make ⟨a,b⟩ (a.prod b) rfl (fun _ => .refl _)
    (fun _ => ⟨w.k.free_id _,w.k.free_id _⟩) (w.law.fuse_wire a b x)

/-- Construction for block used in `ArithmeticIntersections.Measurements.Directed.Pricing.Link.wireUnit`. -/
def flatUnit : Link w .one (Block.one.rack 0) where
  iso _ := .refl _
  safe := ⟨trivial, Block.valid_one _,rfl,temp_id ..⟩
  safe_inv := ⟨Block.valid_one _, trivial,rfl,temp_id ..⟩
  clean := by
    constructor
    · exact w.clean_flat ⟨trivial, Block.valid_one _,rfl,temp_id ..⟩ trivial rfl
        (.of_forall fun j => ((w.law.observation.reads j).fuse_one 0).1)
    · exact w.clean_flat ⟨Block.valid_one _, trivial,rfl,temp_id ..⟩ rfl trivial
        (.of_forall fun j => ((w.law.observation.reads j).fuse_one 0).2)

lemma zeroDuration_clean (a : X.Valid w.t) (d : w.t.duration X.energy = 0) (x y : H) :
    w.b.clean (X.rack x) (X.rack y) (fun _ => aid _) := by
  unfold Deck.clean Block.rack
  rw [w.wire.change a, d, zero_mul, Real.toNNReal_zero,
    ProbabilityTheory.gaussianReal_zero_var, callPayoff_dirac, sub_self, max_self, mul_zero]

/-- Construction for block used in `ArithmeticIntersections.Measurements.Directed.Pricing.Link.wireUnit`. -/
def zeroDuration (a : X.Valid w.t) (d : w.t.duration X.energy = 0) (x y : H) :
    Link w (X.rack x) (X.rack y) :=
  make a a rfl (fun _ => .refl _) (fun _ => ⟨w.k.free_id _,w.k.free_id _⟩)
    ⟨zeroDuration_clean w a d x y,zeroDuration_clean w a d y x⟩

/-- Construction for block in terms of `Ac`, `Tensor`. -/
def wireUnit (x : H) : Link w .one (Block.one.rack x) :=
  (flatUnit w).trans (zeroDuration w (Block.valid_one _)
    (Tendsto.limUnder_eq (rate_zero w.t).tiny) 0 x)

end Link

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
