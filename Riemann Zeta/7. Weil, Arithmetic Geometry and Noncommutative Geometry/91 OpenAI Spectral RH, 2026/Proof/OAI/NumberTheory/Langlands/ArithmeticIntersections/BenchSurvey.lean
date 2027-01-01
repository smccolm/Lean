-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Jet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Rect

/-!
# Band survey

The input from scalar bands and toric coordinates. Each payload scale uses
a possibly larger number field. Recognition is for tests based on a fixed
field (`F`), so that the ultralimit and restriction compare directly to
one first slab. Scalar bands use the same field throughout.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Search Pave First Filter

variable {o : OrdFrame} {T : PlaceTower} {F : GField}

/-- A search location at one payload scale, based on `F`. -/
structure Plot (M : Machine o T) (F : GField) (m : o.Axes) (W : o.Width) (g n : ℕ) where
  /-- Field of `Plot` with type `GField`. See `ArithmeticIntersections.Plot.empty`, `ArithmeticIntersections.Plot.range`. -/
  K : GField
  inc : F ≤ K
  /-- Field of `Plot` with type `M.Album inc`. See `ArithmeticIntersections.Plot.up`. -/
  album : M.Album inc
  /-- Field of `Plot` with type `Type`. See `ArithmeticIntersections.Plot.range`, `ArithmeticIntersections.Plot.Season.file`. -/
  site : Type
  /-- Field of `Plot` with type `F.G → Bench g n site (M.Slab K m W)`. See `ArithmeticIntersections.Plot.Season.file`, `ArithmeticIntersections.Plot.Pilot.onward`. -/
  b : F.G → Bench g n site (M.Slab K m W)

variable {g n : ℕ} {M : Machine o T} {m : o.Axes} {W : o.Width}

namespace Plot

variable (P : Plot M F m W g n)

/-- In bench survey, `L` denotes `M.Slab P.K m W`. See `ArithmeticIntersections.Plot.empty`, `ArithmeticIntersections.Plot.range`. -/
abbrev L := M.Slab P.K m W

/-- In bench survey, `up` denotes `((P.album.copy m W).map M.gen).up`. See `ArithmeticIntersections.First.Machine.simple_up`, `ArithmeticIntersections.First.Machine.simple_copy`. -/
def up : RankHom (M.Slab F m W) P.L := ((P.album.copy m W).map M.gen).up

/-- In bench survey, `reg` denotes `(P.b c).P`. See `ArithmeticIntersections.First.Machine.simple_rect`, `ArithmeticIntersections.Plot.simplex`. -/
abbrev reg (c : F.G) := (P.b c).P

/-- In bench survey, `simplex` denotes `(P.reg c).simplex d s r`. See `ArithmeticIntersections.Plot.range`, `ArithmeticIntersections.Plot.Pilot.flight`. -/
def simplex (c : F.G) (d : Block) (s : Fin g → P.site) (r : Fin g → ℝ) : Score P.L :=
  (P.reg c).simplex d s r

/-- Predicate for bench survey used in `ArithmeticIntersections.First.Machine.pitch`. -/
def Pitch (k : ℕ) (incl : F ≤ T.K k) : Prop :=
  ∀ c (d : Block), d.Good (W.w * F.d) → ∀ s r, 0 ≤ r →
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ v : FinPlace (T.K k) in cofinite, c * GField.res incl (v.arFrob ℚ) = 1 →
      ∃ s', (c = 1 → (P.b 1).Marked s → (P.b 1).Marked s') ∧
        M.Match k v (d.h * Real.exp d.x * logPrime v.p) ε (P.simplex c d s r)
          (P.simplex 1 {d with x := d.x + logPrime v.p} s' r)

/-- Conditions for bench survey with fields `bench`, `rect`. See `ArithmeticIntersections.Plot.Valid.postcard`. -/
structure Valid : Prop where
  bench (c) : (P.b c).Valid (W.w * F.d)
  rect (c) (d : Block) : d.Weak (W.w * F.d) →
    (P.reg c).rect d = P.up (M.slot F m W (d.profile c))
  priced (c) (d : Block) : d.Good (W.w * F.d) → ∀ s r, 0 ≤ r →
    ∃ t, M.Priced (P.simplex c d s r) t
  pitch : ∃ k incl, P.Pitch k incl

/-- Predicate for bench survey used in `ArithmeticIntersections.First.Machine.budget`. -/
def Budget (p : Cfg g n) : Prop :=
  ∀ X s, (P.b 1).Marked s → ∀ k,
    M.Priced ((P.b 1).spike p (W.w * F.d) X s k)
      (W.w * Real.exp X * (1 + tolerance n))

/-- In bench survey, `Extra` denotes `(P.b 1).JetFuel p (W.w * F.d) r V`. -/
def Extra (p : Cfg g n) (r : ℝ) (V : Ax g → ℝ) : Prop :=
  (P.b 1).JetFuel p (W.w * F.d) r V

end Plot

/-- A band-search survey, based on `F`. -/
abbrev Survey (M : Machine o T) (F : GField) (m : o.Axes) (W : o.Width) (g : ℕ) :=
  ∀ n, Plot M F m W g n

namespace Survey

/-- Payload scales go through the natural numbers. -/
abbrev fuel (g : ℕ) : Setup ℕ :=
  ⟨UFrame.omega, g, id, 1, tendsto_id'.mpr UFrame.omega_le_atTop, one_pos⟩

variable (P : Survey M F m W g)

/-- Conditions for bench survey with fields `plot`, `budget`. See `ArithmeticIntersections.Survey.Valid.ramp`, `ArithmeticIntersections.Survey.Valid.admits`. -/
structure Valid : Prop where
  plot : ∀ᶠ n in UFrame.omega.f, (P n).Valid
  budget : ∀ᶠ w in (fuel g).W.f, (P w.2).Budget ((fuel g).cfg w)
  extra (V : Ax g → ℝ) (r : ℝ) : (∀ i, 0 < V i) → 0 < r →
    ∀ᶠ w in (fuel g).W.f, (P w.2).Extra ((fuel g).cfg w) r V

/-- A test recovered from the survey. -/
def Tested (f : Score (M.Slab F m W)) : Prop :=
  ∃ c d r, d.Good (W.w * F.d) ∧ 0 ≤ r ∧
    ∀ᶠ n in UFrame.omega.f, ∃ s, (P n).up.mapScore f = (P n).simplex c d s r

end Survey
end OAI.NumberTheory.Langlands.ArithmeticIntersections
