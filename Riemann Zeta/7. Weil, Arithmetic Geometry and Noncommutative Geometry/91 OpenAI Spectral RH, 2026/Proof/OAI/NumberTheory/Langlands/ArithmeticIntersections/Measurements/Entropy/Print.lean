-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Signal

/-!
# Syntax of ordinary K states
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

/-- Data for print with fields `a`, `b`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Band.tent`. -/
structure Band where
  /-- Field of `Band` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Band.tent`, `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.cost`. -/
  a : ℝ
  /-- Field of `Band` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Band.tent`, `ArithmeticIntersections.Measurements.Entropy.Literal.Pennant.cost`. -/
  b : ℝ
  ha : 0 < a
  lt : a < b

/-- In print, `tent` denotes `min (o.v q - B.a) (B.b - o.v q)`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.raw`. -/
def Band.tent (B : Band) (o : Pole) (q : Plane) :=
  min (o.v q - B.a) (B.b - o.v q)

end Desk

namespace Ordinary

open Filter NumberField Thin Desk PF
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem]

/-- A record with position linear in two clocks. -/
structure Slat (V : Venue) (L : Type) where
  /-- Field of `Slat` with type `Apt V.N`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.lift`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.pull`. -/
  ap : Apt V.N
  /-- Field of `Slat` with type `Clock`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.lift`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.pull`. -/
  x : Clock
  /-- Field of `Slat` with type `Clock`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.lift`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.pull`. -/
  y : Clock
  /-- Field of `Slat` with type `Code L`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.printed`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.lift`. -/
  c : Code L

/-- An ordinary order-one tent sensor. Anchor symbol e.g. just
the value of the reading (in its finite range), with any originally bigger anchor
also included as a record. -/
structure Tent (V : Venue) (L : Type) where
  /-- Field of `Tent` with type `Apt V.N`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.raw`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift`. -/
  ap : Apt V.N
  /-- Field of `Tent` with type `Pole`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.raw`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift`. -/
  pole : Pole
  /-- Field of `Tent` with type `Band`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.raw`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift`. -/
  band : Band
  /-- Field of `Tent` with type `Clock`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.pull`. -/
  atClock : Clock
  /-- Field of `Tent` with type `ℕ`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.pull`. -/
  scale : ℕ
  /-- Field of `Tent` with type `Palette`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.raw`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift`. -/
  P : Palette
  allowed : P.F ∈ V.fields
  /-- Field of `Tent` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.raw`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift`. -/
  X : Type
  [finite : Finite X]
  /-- Field of `Tent` with type `L → X`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.raw`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift`. -/
  anchor : L → X
  /-- Field of `Tent` with type `X → 𝓞 P.F`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.raw`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift`. -/
  value : X → 𝓞 P.F
  /-- Field of `Tent` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.pull`. -/
  W : ℝ
  nonneg : 0 ≤ W
  small (e : P.F →+* ℂ) (x) : ‖e (value x)‖ ≤ exp W

attribute [instance] Tent.finite

/-- Data for print with fields `records`, `tents`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.join_eq`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.lift_eq`. -/
structure Picture (V : Venue) (L : Type) where
  /-- Field of `Picture` with type `List (Slat V L)`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.join`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.lift`. -/
  records : List (Slat V L)
  /-- Field of `Picture` with type `List (Tent V L)`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.join`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.lift`. -/
  tents : List (Tent V L)

/-- Data for print with fields `separates`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Printed`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Background.toPicture`. -/
structure Background (V : Venue) (L : Type) extends Picture V L where
  separates (a b : L) : (∀ r ∈ records, r.c.rel a b) → a = b


variable {V : Venue} {L M : Type} [Finite L] [Finite M]

namespace Slat
variable (r : Slat V L)

/-- In print, `place` denotes `⟨r.x.read σ,r.y.read σ⟩`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.site`. -/
def place (σ : Scale) : Plane := ⟨r.x.read σ,r.y.read σ⟩

/-- In print, `site` denotes `r.ap.site (r.place σ)`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.post_site`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.board`. -/
def site (σ : Scale) := r.ap.site (r.place σ)

/-- In print, `board` denotes `record (r.site σ) r.c`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.sketch`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.lift_eq`. -/
def board (σ : Scale) : Pad V L := record (r.site σ) r.c

/-- Construction for print used in `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.lift_eq`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.lift`. -/
def lift (t : Clock) : Slat V L := { r with y := r.y + t }

/-- Construction for print used in `ArithmeticIntersections.Measurements.Entropy.Ordinary.Slat.pull_eq`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.pull`. -/
def pull (f : M → L) : Slat V M := { r with c := r.c.pull f }

lemma lift_eq (t σ) :
    (r.lift t).board σ = (r.board σ).vert (t.read σ) := by
  rw [board,board,vert_record]; rfl

lemma pull_eq (f : M → L) (σ) :
    (r.pull f).board σ = (r.board σ).pull f := (pull_record ..).symm

end Slat

namespace Tent
variable (s : Tent V L)

/-- Construction for print used in `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.board`, `ArithmeticIntersections.Measurements.Entropy.Literal.Rod.board`. -/
def raw (t : ℝ) : Pad V L :=
  fun p i => ((V.cross.loc p i).test s.ap 0
    (Reading.arith (s.P.emb V.cross p i) 1 s.value)
    (fun q => t⁺ * s.band.tent s.pole q)).pull s.anchor

/-- At the given vertical clock, the W test in this apartment,
profile = positive part of size times the tent, order one,
embedding at second sample with chosen color.
The test includes record of anchor. -/
def board (σ : Scale) : Pad V L :=
  (s.raw (σ s.scale)).vert (s.atClock.read σ)

/-- Construction for print used in `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.lift_eq`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.lift`. -/
def lift (t : Clock) : Tent V L := { s with atClock := s.atClock + t }

/-- Construction for print used in `ArithmeticIntersections.Measurements.Entropy.Ordinary.Tent.pull_eq`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.pull`. -/
def pull (f : M → L) : Tent V M := { s with anchor := s.anchor ∘ f }

lemma lift_eq (t σ) :
    (s.lift t).board σ = (s.board σ).vert (t.read σ) := (Pad.vert_vert ..).symm

lemma pull_eq (f : M → L) (σ) :
    (s.pull f).board σ = (s.board σ).pull f := by
  rw [board,board, ← Pad.vert_pull]
  refine congrArg (Pad.vert · _) (funext fun _ => funext fun _ => ?_)
  exact State.pull_comp f s.anchor _

end Tent

/-- In print, `draw` denotes `l.foldr (fun x b => f x ⊔ b) ⊥`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.draw_map`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.draw_append`. -/
def draw {X : Type*} (f : X → Scale → Pad V L) (l : List X) :=
  l.foldr (fun x b => f x ⊔ b) ⊥

lemma draw_append {X : Type*} (f : X → Scale → Pad V L) (l l') :
    draw f (l ++ l') = draw f l ⊔ draw f l' := by
  induction l with
  | nil => simp [draw]
  | cons x l ih =>
    change f x ⊔ draw f (l ++ l') = (f x ⊔ draw f l) ⊔ _
    rw [ih,sup_assoc]

lemma draw_map {X Y : Type*} {f : X → Scale → Pad V L} {g : Y → Scale → Pad V M}
    {k : X → Y} {l : List X} {σ : Scale} {w : Pad V L → Pad V M}
    (action : ∀ x, g (k x) σ = w (f x σ)) (zero : w ⊥ = ⊥)
    (add : ∀ a b, w (a ⊔ b) = w a ⊔ w b) :
    draw g (l.map k) σ = w (draw f l σ) := by
  induction l with
  | nil => exact zero.symm
  | cons x l ih =>
    change g (k x) σ ⊔ draw g (l.map k) σ = w (f x σ ⊔ draw f l σ)
    rw [action,ih,add]

namespace Picture
variable (p : Picture V L)

/-- In print, `board` denotes `draw Slat.board p.records ⊔ draw Tent.board p.tents`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.join_eq`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.lift_eq`. -/
def board := draw Slat.board p.records ⊔ draw Tent.board p.tents

/-- In print, `join` denotes `⟨p.records ++ q.records, p.tents ++ q.tents⟩`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.join_eq`. -/
def join (q : Picture V L) : Picture V L :=
  ⟨p.records ++ q.records, p.tents ++ q.tents⟩

/-- In print, `lift` denotes `⟨p.records.map (·.lift t), p.tents.map (·.lift t)⟩`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.lift_eq`. -/
def lift (t : Clock) : Picture V L :=
  ⟨p.records.map (·.lift t), p.tents.map (·.lift t)⟩

/-- In print, `pull` denotes `⟨p.records.map (·.pull f), p.tents.map (·.pull f)⟩`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Picture.pull_eq`. -/
def pull (f : M → L) : Picture V M :=
  ⟨p.records.map (·.pull f), p.tents.map (·.pull f)⟩

lemma join_eq (q) : (p.join q).board = p.board ⊔ q.board := by
  simp only [board,join,draw_append]
  ac_rfl

lemma lift_eq (t σ) :
    (p.lift t).board σ = (p.board σ).vert (t.read σ) := by
  simp only [board, lift, Pi.sup_apply, Pad.vert_sup]
  congr 1
  · exact draw_map (w := (Pad.vert · (t.read σ))) (fun _ => Slat.lift_eq ..) (by simp) (by simp)
  · exact draw_map (w := (Pad.vert · (t.read σ))) (fun _ => Tent.lift_eq ..) (by simp) (by simp)

lemma pull_eq (f : M → L) (σ) :
    (p.pull f).board σ = (p.board σ).pull f := by
  simp only [board, pull, Pi.sup_apply, Pad.pull_sup]
  congr 1
  · exact draw_map (w := (Pad.pull · f)) (fun _ => Slat.pull_eq ..) (by simp) (by simp)
  · exact draw_map (w := (Pad.pull · f)) (fun _ => Tent.pull_eq ..) (by simp) (by simp)

end Picture

/-- In print, `Sketch` denotes `∃ p : Picture V L, p.board = A`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Sketch.sup`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.sketch_bot`. -/
def Sketch (A : Scale → Pad V L) := ∃ p : Picture V L, p.board = A

/-- In print, `Printed` denotes `∃ g : Background V L, g.board = A`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.Printed.sup`, `ArithmeticIntersections.Measurements.Entropy.Ordinary.printed_bot`. -/
def Printed (A : Scale → Pad V L) := ∃ g : Background V L, g.board = A

lemma sketch_bot : Sketch (⊥ : Scale → Pad V L) :=
  ⟨⟨[],[]⟩,sup_idem _⟩

lemma Slat.sketch (r : Slat V L) : Sketch r.board :=
  ⟨⟨[r],[]⟩,by simp [Picture.board,draw]⟩

lemma Tent.sketch (s : Tent V L) : Sketch s.board :=
  ⟨⟨[],[s]⟩,by simp [Picture.board,draw]⟩

variable {A B : Scale → Pad V L}

lemma Sketch.sup (h : Sketch A) (k : Sketch B) : Sketch (A ⊔ B) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := k
  exact ⟨_, p.join_eq q⟩

lemma Sketch.lift (h : Sketch A) (c : Clock) :
    Sketch (fun σ => (A σ).vert (c.read σ)) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨_, funext (p.lift_eq c)⟩

lemma Sketch.iSup {I : Type*} [Finite I] {f : I → Scale → Pad V L}
    (h : ∀ i, Sketch (f i)) : Sketch (⨆ i, f i) := by
  classical
  let := Fintype.ofFinite I
  have k (s : Finset I) : Sketch (s.sup f) := by
    induction s using Finset.induction_on with
    | empty => exact sketch_bot
    | insert i s _ ih =>
      rw [Finset.sup_insert]
      exact (h i).sup ih
  simpa [Finset.sup_eq_iSup] using k Finset.univ

lemma printed_bot [Subsingleton L] : Printed (⊥ : Scale → Pad V L) :=
  ⟨⟨⟨[],[]⟩,fun _ _ _ => Subsingleton.elim ..⟩,sup_idem _⟩

lemma Slat.printed (r : Slat V L) (h : r.c = info id) : Printed r.board := by
  refine ⟨⟨⟨[r],[]⟩,?_⟩,by simp [Picture.board,draw]⟩
  intro a b k
  have e := k r (List.mem_singleton_self r)
  rw [h] at e
  exact e

namespace Printed

lemma sup (h : Printed A) (k : Sketch B) : Printed (A ⊔ B) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := k
  exact ⟨⟨_,fun a b hh => p.separates a b (fun _ m => hh _ (List.mem_append_left _ m))⟩,
    p.join_eq q⟩

lemma lift (h : Printed A) (c : Clock) :
    Printed (fun σ => (A σ).vert (c.read σ)) := by
  obtain ⟨p,rfl⟩ := h
  refine ⟨⟨_,?_⟩, funext (p.lift_eq c)⟩
  intro a b k
  exact p.separates a b (fun r m => k (r.lift c) (List.mem_map_of_mem m))

lemma both {Z : Scale → Pad V M} (h : Printed A) (k : Printed Z) :
    Printed (fun σ => (A σ).both (Z σ)) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := k
  refine ⟨⟨(p.pull Prod.fst).join (q.pull Prod.snd),?_⟩,?_⟩
  · intro a b u
    exact Prod.ext
      (p.separates _ _ fun _ m => u _ (List.mem_append_left _ (List.mem_map_of_mem m)))
      (q.separates _ _ fun _ m => u _ (List.mem_append_right _ (List.mem_map_of_mem m)))
  · funext
    simp [Picture.join_eq,Picture.pull_eq,Pad.both]

end Printed

/-- Record on the axis at a clock. -/
def post (t : Clock) (x : Code L) : Slat V L := ⟨V.ap,0,t,x⟩

omit [Finite L] in
lemma post_site (t) (x : Code L) (σ) :
    (post (V := V) t x).site σ = (0,t.read σ) := by
  simp [post,Slat.site,Slat.place,Apt.site]

lemma post_board (t) (x : Code L) :
    (post (V := V) t x).board = fun σ => axis x (t.read σ) := by
  funext σ
  rw [Slat.board,post_site]; rfl

lemma sketch_axis (t : Clock) (x : Code L) :
    Sketch (fun σ => axis (V := V) x (t.read σ)) := by
  rw [← post_board]
  exact Slat.sketch _

lemma sketch_send (b : Post) (x : Code L) :
    Sketch (fun σ => b.send (V := V) x σ 0) := by
  simp only [Post.send,Post.time_zero]
  exact sketch_axis ..


/-- In print, `ray` denotes `⟨a,z.re • Clock.tick n,z.im • Clock.tick n,x⟩`. See `ArithmeticIntersections.Measurements.Entropy.Ordinary.ray_board`. -/
def ray (a : Apt V.N) (n : ℕ) (z : Plane) (x : Code L) : Slat V L :=
  ⟨a,z.re • Clock.tick n,z.im • Clock.tick n,x⟩

lemma ray_board (a : Apt V.N) (n z) (x : Code L) :
    (ray (V := V) a n z x).board = fun σ => record (a.site (σ n • z)) x := by
  funext σ
  simp only [Slat.board,ray,Slat.site]
  congr 2
  apply Complex.ext <;> simp [Slat.place,mul_comm]

end Ordinary

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
