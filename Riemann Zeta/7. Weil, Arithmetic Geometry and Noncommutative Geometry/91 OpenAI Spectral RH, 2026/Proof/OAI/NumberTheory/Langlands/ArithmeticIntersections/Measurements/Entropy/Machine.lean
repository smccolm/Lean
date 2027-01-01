-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Direction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Frame.Box
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Build

/-!
# The side planner

Plans use full-aperture pads, allocated freshly during
planning, with one batch of sides. Thus there is no need for repeatedly promoting
during R.

In use: plan; enrich desk by pads in the plan (all other pads interpreted by default);
place all sides; use the payload guarantees in every subsequent desk.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Plan

open Film
open Real (log exp)

variable {O : Type} [CommRing O]

/-- A side position. -/
structure Cut where
  /-- Field of `Cut` with type `Chart`. See `ArithmeticIntersections.Measurements.Entropy.Atelier.dyed`, `ArithmeticIntersections.Measurements.Entropy.Atelier.reef`. -/
  chart : Chart
  /-- Points to excluded side. -/
  dir : Pole
  /-- In units of M. -/
  r : ℝ

/-- In machine, `rev` denotes `⟨c.chart,c.dir.rev,c.r⟩`. See `ArithmeticIntersections.Measurements.Entropy.Atelier.keep_rev`. -/
def Cut.rev (c : Cut) : Cut := ⟨c.chart,c.dir.rev,c.r⟩

/-- In machine, `edge` denotes `⟨c.dir,M*c.r⟩`. See `ArithmeticIntersections.Measurements.Entropy.Plan.light`, `ArithmeticIntersections.Measurements.Entropy.Plan.excess`. -/
def Cut.edge (c : Cut) (M : ℝ) : Edge := ⟨c.dir,M*c.r⟩

/-- Construction for machine used in `ArithmeticIntersections.Measurements.Entropy.Plan.Side.Check`. -/
def Cut.facet (c : Cut) {D : Kaleid.Tube} : Subring (Kaleid.Air D) :=
  match c.dir with
  | .plus => below c.chart c.r
  | .minus => above c.chart c.r

/-- In machine, `points` denotes `Fintype.card b.Index * log (2*n+1)`. See `ArithmeticIntersections.Measurements.Entropy.Plan.log_clip`, `ArithmeticIntersections.Measurements.Entropy.Plan.log_tile`. -/
def points (b : Frame O) (n : ℕ) : ℝ :=
  Fintype.card b.Index * log (2*n+1)

lemma log_tile (b : Frame O) (n : ℕ) :
    log (Fintype.card (b.Letter (2*n+1))) = points b n := by
  rw [b.log_card_letter, points]; push_cast; rfl

variable {P : Params O} {A : Type}

/-- Fresh pad names. -/
abbrev Key := ℕ × ℕ

/-- In machine, `Pad` denotes `P.box.Letter (2*k.1+1)`. See `ArithmeticIntersections.Measurements.Entropy.Plan.pad`, `ArithmeticIntersections.Measurements.Entropy.Plan.Base`. -/
abbrev Pad (P : Params O) (k : Key) := P.box.Letter (2*k.1+1)

/-- In machine, `Base` denotes `A × ((k : Key) → Pad P k)`. See `ArithmeticIntersections.Measurements.Entropy.Plan.build`, `ArithmeticIntersections.Measurements.Entropy.Plan.pad_bound`. -/
abbrev Base (P : Params O) (A : Type) := A × ((k : Key) → Pad P k)

/-- In machine, `pad` denotes `fun w => (w.2 k).val - P.box.repeatDigit k.1`. See `ArithmeticIntersections.Measurements.Entropy.Plan.build`, `ArithmeticIntersections.Measurements.Entropy.Plan.pad_bound`. -/
def pad (k : Key) : Base P A → O :=
  fun w => (w.2 k).val - P.box.repeatDigit k.1

lemma pad_bound (k : Key) : P.box.Bound (pad (P := P) (A := A) k) k.1 :=
  fun w => (Frame.small_translate _).mpr (w.2 k).property

lemma fresh (s : Finset Key) (n : ℕ) : ∃ i, (n,i) ∉ s := by
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset (s.image Prod.snd)
  exact ⟨i,fun h => hi (Finset.mem_image.mpr ⟨_,h,rfl⟩)⟩

/-- Data for machine with fields `cut`, `radius`. See `ArithmeticIntersections.Measurements.Entropy.Plan.build`, `ArithmeticIntersections.Measurements.Entropy.Atelier.walls`. -/
structure Side (P : Params O) (A : Type) where
  /-- Field of `Side` with type `Cut`. See `ArithmeticIntersections.Measurements.Entropy.Atelier.walls`, `ArithmeticIntersections.Measurements.Entropy.Plan.Side.fee`. -/
  cut : Cut
  /-- Field of `Side` with type `ℕ`. See `ArithmeticIntersections.Measurements.Entropy.Plan.Side.fee`. -/
  radius : ℕ
  /-- Field of `Side` with type `Base P A → O`. See `ArithmeticIntersections.Measurements.Entropy.Atelier.walls`, `ArithmeticIntersections.Measurements.Entropy.Plan.Side.Check`. -/
  x : Base P A → O
  bound : P.box.Bound x radius

/-- In machine, `fee` denotes `(s.cut.edge M).mass * points P.box s.radius`. See `ArithmeticIntersections.Measurements.Entropy.Plan.build`, `ArithmeticIntersections.Measurements.Entropy.Atelier.walls`. -/
def Side.fee (M : ℝ) (s : Side P A) : ℝ :=
  (s.cut.edge M).mass * points P.box s.radius

/-- In machine, `Check` denotes `t.ev s.x ∈ s.cut.facet`. See `ArithmeticIntersections.Measurements.Entropy.Plan.build`, `ArithmeticIntersections.Measurements.Entropy.Plan.Move`. -/
def Side.Check (s : Side P A) (t : Test P (Base P A)) : Prop :=
  t.ev s.x ∈ s.cut.facet

/-! ## Plans -/

/-- In machine, `credit` denotes `∑ k ∈ s, points P.box k.1`. See `ArithmeticIntersections.Measurements.Entropy.Plan.build`, `ArithmeticIntersections.Measurements.Entropy.Plan.Move`. -/
def credit (P : Params O) (s : Finset Key) : ℝ :=
  ∑ k ∈ s, points P.box k.1

variable {M : ℝ}

/-- Plan of cost at most c. -/
def Move (hm : 1 ≤ M) (s s' : Finset Key) (c : ℝ)
    (post : Test P (Base P A) → Prop → Prop) : Prop :=
  s ⊆ s' ∧ ∃ l : Multiset (Side P A),
    (l.map (Side.fee M)).sum + credit P s ≤ credit P s' + c * (Cone.broad hm).arch ∧
    ∀ t, (∀ i ∈ l, i.Check t) →
      ∃ Q, post t Q ∧ (Q → ∀ k ∈ s' \ s, t.Quiet (pad k))


/-- Construction for machine used in `ArithmeticIntersections.Measurements.Entropy.Plan.build`, `ArithmeticIntersections.Measurements.Entropy.Film.Rig.machine`. -/
def machine (P : Params O) (A : Type) (hm : 1 ≤ M) : Machine (Test P (Base P A)) where
  State := Finset Key
  Move := Move hm
  nil s := ⟨le_rfl,0,by simp,fun _ _ => ⟨True,trivial,by simp⟩⟩
  mono := by
    rintro s s' c c' p p' ⟨h,l,f,k⟩ hc hp
    refine ⟨h,l,f.trans (by gcongr; exact (Cone.arch_pos _).le),fun t ht => ?_⟩
    obtain ⟨Q,q,a⟩ := k t ht
    obtain ⟨R,r,b⟩ := hp t Q q
    exact ⟨R,r,fun h => a (b h)⟩
  seq := by
    rintro s m s' c c' p p' ⟨h,l,f,a⟩ ⟨h',l',f',a'⟩
    refine ⟨h.trans h',l+l',?_,fun t ht => ?_⟩
    · rw [Multiset.map_add, Multiset.sum_add]; linarith
    obtain ⟨Q,q,b⟩ := a t (fun i hi => ht i (Multiset.mem_add.mpr (Or.inl hi)))
    obtain ⟨R,r,b'⟩ := a' t (fun i hi => ht i (Multiset.mem_add.mpr (Or.inr hi)))
    refine ⟨Q ∧ R,⟨_,_,q,r,rfl⟩,fun h k hk => ?_⟩
    rw [Finset.mem_sdiff] at hk
    by_cases hm : k ∈ m
    · exact b h.1 _ (by simp [hm,hk])
    · exact b' h.2 _ (by simp [hm,hk])

set_option backward.isDefEq.respectTransparency.types false in
lemma build {hm : 1 ≤ M} {X : Type} {c : ℝ} {ok : X → Prop}
    {post : X → Test P (Base P A) → Prop → Prop}
    (h : Build (machine P A hm) c ok post) :
    ∃ x, ok x ∧ ∃ (s : Finset Key) (l : Multiset (Side P A)),
      (l.map (Side.fee M)).sum ≤ credit P s + c * (Cone.broad hm).arch ∧
      ∀ t, (∀ i ∈ l, i.Check t) →
        ∃ Q, post x t Q ∧ (Q → ∀ k ∈ s, t.Quiet (pad k)) := by
  obtain ⟨x,hx,s,-,l,f,k⟩ := h (∅ : Finset Key)
  exact ⟨x,hx,s,l,by simpa [credit] using f,by simpa using k⟩

end Plan

namespace Film
open Plan
variable {O : Type} [CommRing O]

/-- Specifies a planner, abstracting its ambient label space. -/
inductive Rig (P : Params O) : Type → Type 1
  | make (A : Type) {M : ℝ} (big : 1 ≤ M) : Rig P (Base P A)

/-- Construction for machine used in `ArithmeticIntersections.Measurements.Entropy.Film.Tree.tree`, `ArithmeticIntersections.Measurements.Entropy.Film.Tree.single`. -/
def Rig.machine {P : Params O} {Ω} : Rig P Ω → Machine (Test P Ω)
  | .make A big => Plan.machine P A big

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
