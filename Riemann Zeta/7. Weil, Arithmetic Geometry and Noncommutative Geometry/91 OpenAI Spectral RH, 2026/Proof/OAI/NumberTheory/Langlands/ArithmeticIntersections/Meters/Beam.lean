-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Timber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Fire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Game

/-!
# A modulated beam with a heated side record
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Filter MeasureTheory Real Epoch Cuts
open scoped Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {X D : Type} [Finite X] [Finite D]

/-- Data for beam with fields including `t`, `side`. See `ArithmeticIntersections.Meters.Beam.play`, `ArithmeticIntersections.Meters.Beam.clear`. -/
structure Beam (p : ℕ) [Fact p.Prime] (X D : Type) [Finite X] where
  /-- Field of `Beam` with type `Timber`. See `ArithmeticIntersections.Meters.Beam.play`, `ArithmeticIntersections.Meters.Beam.price`. -/
  t : Timber
  /-- Field of `Beam` with type `X → D`. See `ArithmeticIntersections.Meters.Beam.clip`, `ArithmeticIntersections.Meters.Beam.game`. -/
  side : X → D
  /-- Field of `Beam` with type `ℕ → Measurements.Reading p X`. See `ArithmeticIntersections.Meters.Beam.clip_mode`, `ArithmeticIntersections.Meters.Beam.clip`. -/
  read : ℕ → Measurements.Reading p X
  /-- Field of `Beam` with type `ℝ`. See `ArithmeticIntersections.Meters.Beam.energy`, `ArithmeticIntersections.Meters.Beam.balance`. -/
  weight : ℝ
  wt (s) : (read s).weight = weight
  ok (s) : (read s).Valid
  valid (s) : (⟨1,t.a,t.M,side,read s⟩ : Game p X D).Valid

namespace Beam

/-- Data for beam with fields `m`, `h`. See `ArithmeticIntersections.Meters.Beam.play`, `ArithmeticIntersections.Meters.Beam.clear`. -/
structure Mode where
  /-- Field of `Mode` with type `ℝ`. See `ArithmeticIntersections.Meters.Beam.play`, `ArithmeticIntersections.Meters.Beam.price`. -/
  m : ℝ
  /-- Field of `Mode` with type `ℝ`. See `ArithmeticIntersections.Meters.Beam.play`, `ArithmeticIntersections.Meters.Beam.price`. -/
  h : ℝ
  /-- Field of `Mode` with type `ℝ`. See `ArithmeticIntersections.Meters.Beam.play`, `ArithmeticIntersections.Meters.Beam.price`. -/
  n : ℝ

/-- In beam, `mode` denotes `⟨m,h,m⟩`. See `ArithmeticIntersections.Meters.Beam.ok_mode`, `ArithmeticIntersections.Meters.Beam.clip_mode`. -/
def mode (m h : ℝ) : Mode := ⟨m,h,m⟩
/-- In beam, `Ok` denotes `0 ≤ u.m ∧ 0 ≤ u.h ∧ u.m ≤ u.n`. See `ArithmeticIntersections.Meters.Beam.play`, `ArithmeticIntersections.Meters.Beam.clear`. -/
def Mode.Ok (u : Mode) := 0 ≤ u.m ∧ 0 ≤ u.h ∧ u.m ≤ u.n

lemma ok_mode {m h} (hm : 0 ≤ m) (hh : 0 ≤ h) : (mode m h).Ok := ⟨hm,hh,le_rfl⟩

variable (b : Beam p X D)

/-- In beam, `game` denotes `⟨1,b.t.a,b.t.M,b.side,b.read s⟩`. See `ArithmeticIntersections.Meters.Beam.play`, `ArithmeticIntersections.Meters.Beam.rect_eq`. -/
def game (s : ℕ) : Game p X D := ⟨1,b.t.a,b.t.M,b.side,b.read s⟩

variable {N : Type} [Nontrivial N] [VerticalSystem] (r : Epoch p N)


/-- Construction for beam used in `ArithmeticIntersections.Meters.Beam.play`, `ArithmeticIntersections.Meters.Beam.clear`. -/
def clip (u : Mode) : r.Clip (fun _ => X) :=
  fun s => putRead (r.c s) r.ap (b.read s) (b.t.crest.σ s) b.t.a b.t.b 0 u.m u.h ⊔
    (r.c s).D.record (r.ap.atTime 0 u.n) b.side

lemma clip_mode (m h s) :
    b.clip r (mode m h) s =
    putRead (r.c s) r.ap (b.read s) (b.t.crest.σ s) b.t.a b.t.b 0 m h :=
  sup_eq_left.mpr (le_trans ((r.c s).D.record_le _ (fun _ _ e => congrArg b.side e))
    (le_sup_right.trans le_sup_left))

/-- In beam, `stream` denotes `Line.lift f q.re + H*q.im`. See `ArithmeticIntersections.Meters.Beam.play`, `ArithmeticIntersections.Meters.Beam.current`. -/
def stream (f : ℝ → ℝ) (H : ℝ) (q : Plane) :=
  Line.lift f q.re + H*q.im

omit [Finite D] [VerticalSystem] in
lemma current (m h s H q) :
    peak (b.t.crest.σ s) b.t.a b.t.b m h q + H*q.im = stream (b.t.profile m h s) H q := by
  unfold stream Line.lift Timber.profile Timber.L peak
  rw [mul_add (max _ _),mul_left_comm (max _ _) h,latch_r]
  rw [mul_comm m]
  rfl

variable [TestAPI]

lemma play (s) {u} (hu : Mode.Ok u) (H) :
    (b.game s).Play (r.c s) r.ap ((r.c s).D.vertState H (b.clip r u s))
      (stream (fun _ => u.m) H) (stream (b.t.profile u.m u.h s) H) (stream (fun _ => u.n) H) := by
  have h := (b.game s).play_putRead (r.c s) r.ap (b.valid s) rfl (b.t.crest.σ s)
    le_rfl b.t.le H hu.1 hu.2.1
  rw [clip,OrderIso.map_sup,vert_putRead _ _ (b.ok s),zero_add,Scene.vert_record]
  rw [show higher H (r.ap.atTime 0 u.n) = r.ap.site ⟨u.n,H⟩ by
    simp [higher,Apt.atTime,Apt.site]]
  refine (h.spectator _).congr (fun _ => by rw [mul_comm u.m]; rfl) (b.current _ _ _ _) ?_
  intro q
  have hnm := hu.2.2
  have hn := hu.1.trans hnm
  change max (u.m * max q.re 0 + _) _ = max q.re 0 * u.n + _
  simp [Complex.inner]
  rcases le_total 0 q.re with hq|hq
  · rw [max_eq_left hq,max_eq_right] <;> nlinarith
  rw [max_eq_right hq,max_eq_left] <;> nlinarith

lemma link_play (s) {u v} (hu : Mode.Ok u) (hv : Mode.Ok v) (H) :
    (b.game s).Play (r.c s) r.ap (both (r.c s) H (b.clip r u s) (b.clip r v s))
      (Line.rect (fun _ => u.m) (fun _ => v.m) H)
      (Line.rect (b.t.profile u.m u.h s) (b.t.profile v.m v.h s) H)
      (Line.rect (fun _ => u.n) (fun _ => v.n) H) := by
  have h := b.play r s hu 0
  rw [show (r.c s).D.vertState 0 _ = _ from State.ext ((r.c s).D.vert_zero _)] at h
  refine (h.sup (b.play r s hv H)).congr ?_ ?_ ?_ <;>
    intro q <;> simp [stream,Line.rect]

end Beam
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
