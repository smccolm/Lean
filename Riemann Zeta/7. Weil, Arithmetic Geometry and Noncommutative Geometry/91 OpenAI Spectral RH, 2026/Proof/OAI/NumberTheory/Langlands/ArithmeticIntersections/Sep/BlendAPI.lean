-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Blend
public import OAI.NumberTheory.Langlands.LMS.MaxAPI
public import OAI.NumberTheory.Langlands.LMS.Family

/-!
# Successive-scale synchronization (statement)

Output of synchronization from `Flow`: generic system and specialization, with
distance estimates via germs and quotes respecting transferred budget at a single
place of weight `w`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open LMS Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] (S : Step → LMS C)

/-- Tracks generic points by germs at the origin in a sequence of systems.
Rescaled distance bounds pass along the germs.
-/
structure Trace (G : LMS C) where
  /-- Field of `Trace` with type `(∀ i, ℝ → S i A) → G A → Prop`. See `ArithmeticIntersections.Sep.Trace.unique`, `ArithmeticIntersections.Sep.Trace.adheres`. -/
  gives {A} : (∀ i, ℝ → S i A) → G A → Prop
  zero (A) : gives (fun _ _ => 0) (0 : G A)
  act {A B} {x} {p : G A} : gives x p → ∀ e : A.Iso B,
    gives (fun i t => (S i).act e (x i t)) (G.act e p)
  shift {A} {x} {p : G A} : gives x p → ∀ r,
    gives (fun i t => BT.shift (x i t) (t * r)) (BT.shift p r)
  sum {A B} {x y} {p : G A} {q : G B} : gives x p → gives y q → ∀ h : A.Same B,
    gives (fun i t => (S i).sum h (x i t) (y i t)) (G.sum h p q)
  mul {A B} {x y} {p : G A} {q : G B} : gives x p → gives y q →
    gives (fun i t => (S i).mul (x i t) (y i t)) (G.mul p q)
  sup {A} {x y} {p q : G A} : gives x p → gives y q → gives (x ⊔ y) (p ⊔ q)
  inf {A} {x y} {p q : G A} : gives x p → gives y q → gives (x ⊓ y) (p ⊓ q)
  proj {A B} (h : Row.Same A B) {x} {p : G h.sum} : gives x p →
    gives (fun i t => (S i).proj h (x i t)) (G.proj h p)
  /-- Field of `Trace` with type `Filter (ℕ × ℝ)`. See `ArithmeticIntersections.Sep.Trace.pos`, `ArithmeticIntersections.Sep.Trace.converge`. -/
  lim : Filter (ℕ × ℝ)
  [neBot : lim.NeBot]
  small : Tendsto Prod.snd lim (𝓝[>] 0)
  metric {A} {x y} {p q : G A} : gives x p → gives y q →
    Tendsto (fun z => dist (x (.geo z.1) z.2) (y (.geo z.1) z.2) / z.2) lim (𝓝 (dist p q))

attribute [instance] Trace.neBot

variable {S} {w : ℝ}

/-- Data for blend api with fields including `G`, `L`. See `ArithmeticIntersections.Sep.Flow.Result.image`, `ArithmeticIntersections.Sep.Flow.Result.realize`. -/
structure Flow.Result (F : Flow S w) where
  /-- Field of `Result` with type `LMS C`. See `ArithmeticIntersections.Sep.Flow.Result.image`. -/
  G : LMS C
  /-- Field of `Result` with type `LMS C`. See `ArithmeticIntersections.Sep.Flow.Result.image`, `ArithmeticIntersections.Sep.Flow.Result.realize`. -/
  L : LMS C
  /-- Field of `Result` with type `G.Solar L`. See `ArithmeticIntersections.Sep.Flow.Result.image`. -/
  R : G.Solar L
  cone : G.Cone
  pure : G.Pure
  /-- Field of `Result` with type `Quotes G`. See `ArithmeticIntersections.Sep.Flow.Result.image`. -/
  q : Quotes G
  budget : q.Balanced (fun _ : Unit => w) (fun _ => R)
  gen : G.Generates fun x => ∃ c, q.cap x c
  /-- Field of `Result` with type `Trace S G`. -/
  tr : Trace S G
  realized {A} {x} {c} (hx : F.cap (A := A) x c) : ∃ p, tr.gives x p ∧ q.cap p c
  local_eq {A} {x y} {p q : G A} {c d} (hx : F.cap x c) (hy : F.cap y d)
      (hx' : tr.gives x p) (hy' : tr.gives y q)
      {a : ℝ} (ha : 0 ≤ a)
      (h : ∀ᶠ i : ℕ in atTop, x (.loc i) (Step.rate i * a) = y (.loc i) (Step.rate i * a)) :
      R (dilate a p) = R (dilate a q)

/-- Conditions for blend api with fields `result`. See `ArithmeticIntersections.Sep.syncAPI`. -/
class SyncAPI : Prop where
  result {C : Ac.{0}} [Tensor C] [Rows C] {S : Step → LMS C} {w : ℝ} (F : Flow S w) :
    Nonempty F.Result

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
