-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Ink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.SheetAPI

/-!
# Moving literal matrices

An analytic recognition criterion. We work in Cp but sample over finite
extensions. For uniform manipulation it is convenient to separate the
underlying parameter space (`Pool`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open BLine Filter Literal
open scoped Topology

/-- Block of arbitrary positive rank. -/
@[instance_reducible]
def Block.length (r : PosReal) : Block where
  strip l := .width ⌊(r : ℝ) * l⌋₊
  rank := r
  tends := by
    apply ((tendsto_nat_floor_mul_div_atTop r.prop.le).comp tendsto_natCast_atTop_atTop).congr
    intro l
    change _ = (Fintype.card (Fin _) : ℝ) / l
    rw [Fintype.card_fin]
    rfl

/-- In fountain, `Ground` denotes `Tilt p (Cp p)`. See `ArithmeticIntersections.Reel.Request.Good.mono`, `ArithmeticIntersections.Reel.Request.good_blur`. -/
abbrev Ground (p : ℕ) [Fact p.Prime] := Tilt p (Cp p)

variable {p : ℕ} [Fact p.Prime]

/-- In fountain, `StudyOf` denotes `Study (Ground p)`. See `ArithmeticIntersections.Reel.Request.Good.mono`, `ArithmeticIntersections.Reel.Fountain.Good.mono`. -/
abbrev StudyOf (p : ℕ) [Fact p.Prime] := Study (Ground p)
/-- In fountain, `Region` denotes `Set (BLine (Ground p))`. See `ArithmeticIntersections.Reel.Request.Good.mono`, `ArithmeticIntersections.Reel.Fountain.Good.mono`. -/
abbrev Region (p : ℕ) [Fact p.Prime] := Set (BLine (Ground p))

/-- Space of parameters observed on classical points. Use a raw distance
instead of a pseudo-metric space instance. -/
structure Pool (p : ℕ) [Fact p.Prime] where
  /-- Field of `Pool` with type `Type`. See `ArithmeticIntersections.Reel.Request.good_frame`, `ArithmeticIntersections.Reel.Request.bound_frame`. -/
  Space : Type
  /-- Field of `Pool` with type `Space → Space → ℝ`. See `ArithmeticIntersections.Reel.Fountain.Thin.factor`, `ArithmeticIntersections.Reel.Fountain.Thin.columns`. -/
  sep : Space → Space → ℝ
  /-- Field of `Pool` with type `Ground p → Space`. See `ArithmeticIntersections.Reel.Request.blur`, `ArithmeticIntersections.Reel.Fountain.Realizable`. -/
  obs : Ground p → Space
  /-- Field of `Pool` with type `Set Space`. -/
  valid : Set Space
  /-- Field of `Pool` with type `Set Space`. See `ArithmeticIntersections.Reel.Request.good_frame`, `ArithmeticIntersections.Reel.Request.bound_frame`. -/
  blue : Set Space
  /-- Field of `Pool` with type `Finset (Ground p → Ground p)`. See `ArithmeticIntersections.Reel.Fountain.Realizable`. -/
  germs : Finset (Ground p → Ground p)
  /-- Field of `Pool` with type `ℝ`. See `ArithmeticIntersections.Reel.Fountain.Realizable`. -/
  radius : ℝ

variable {X Y : Block} {S : StudyOf p} {U V : Region p}

namespace Pool

/-- Quality without reference to the region. -/
structure Clear (P : Pool p) : Prop where
  self (x) : P.sep x x = 0
  symm (x y) : P.sep x y = P.sep y x
  triangle (x y z) : P.sep x z ≤ max (P.sep x y) (P.sep y z)
  subset : P.blue ⊆ P.valid
  dense {x} : x ∈ P.valid → ∀ ε, 0 < ε → ∃ y ∈ P.blue, P.sep y x ≤ ε
  pos : 0 < P.radius

/-- Conditions for fountain with fields `valid`, `continuous`. See `ArithmeticIntersections.Reel.Fountain.Good.toOn`. -/
structure On (P : Pool p) (S : StudyOf p) (U : Region p) : Prop where
  valid {z} : pt z ∈ U → P.obs z ∈ P.valid
  continuous {z} : pt z ∈ U → ∀ ε, 0 < ε → ∀ᶠ x in 𝓝 z, P.sep (P.obs x) (P.obs z) ≤ ε
  germs : ∀ f ∈ P.germs, S.RegOn U f

/-- Given a sheet on which sampling must happen near `x`, try to follow a
chosen parameter `y`. All approximations are insensitive to sufficiently
small changes of sheet coordinates. -/
structure Traces (P : Pool p) {A : S.Star} (x : SheetDom A) (δ : ℝ) (y : P.Space) (η : ℝ)
    (L : Sheet A) (t : SheetDom A → P.Space) : Prop where
  valid (v) : t v ∈ P.valid
  close (v) : P.sep (t v) (P.obs v) ≤ δ
  center : P.sep (t x) y ≤ η
  respects : ∃ ρ, 0 < ρ ∧ ∀ v w, L.sep v w ≤ ρ → P.sep (t v) (t w) ≤ η

end Pool

namespace Ink

/-- In fountain, `Over` denotes `∀ l i j, M l i j ∈ E`. See `ArithmeticIntersections.Reel.Ink.Blue`. -/
def Over (M : Ink X Y (Cp p)) (E : Subfield (Cp p)) : Prop :=
  ∀ l i j, M l i j ∈ E

/-- All entries in one finite extension, even for small indices. -/
def Blue (M : Ink X Y (Cp p)) : Prop :=
  ∀ᶠ E in stages p, M.Over E

/-- Return to algebraic coefficients (arbitrary when not algebraic). -/
def pull (M : Ink X Y (Cp p)) : Ink X Y (QpBar p) :=
  fun l => (M l).map (Function.invFun (algebraMap (QpBar p) (Cp p)))

end Ink

/-- A moving matrix judged on a pool. -/
structure Fountain (p : ℕ) [Fact p.Prime] (X Y : Block) extends Pool p where
  /-- Field of `Fountain` with type `Space → Ink X Y (Cp p)`. See `ArithmeticIntersections.Reel.Fountain.Thin.factor`, `ArithmeticIntersections.Reel.Fountain.Thin.columns`. -/
  entry : Space → Ink X Y (Cp p)
  /-- Field of `Fountain` with type `ℝ`. See `ArithmeticIntersections.Reel.Fountain.Thin.factor`, `ArithmeticIntersections.Reel.Fountain.Clean.entry_bound`. -/
  cost : ℝ

namespace Fountain

variable (F : Fountain p X Y)

/-- Construction for fountain in terms of `ArithmeticIntersections.Reel.Block`, `ArithmeticIntersections.Reel.Fountain`. -/
def transpose : Fountain p Y X where
  toPool := F.toPool
  entry y := (F.entry y).transpose
  cost := F.cost

/-- Matrix differences on a `δ`-disk have approximate image in a common
low-rank space, with error of cost `c` (think large negative). -/
def Thin (δ c ε : ℝ) : Prop :=
  ∀ x ∈ F.blue, ∃ (Z : Block) (B : Ink Z Y (Cp p)), Z.rank ≤ ε ∧ B.Blue ∧
    ∀ᶠ l in atTop, ∀ y ∈ F.blue, F.sep y x ≤ δ →
      ∃ H : Matrix (Z.idx l) (X.idx l) (Cp p),
        Tally l (F.entry y l - F.entry x l - B l * H) c

/-- In fountain, `Thins` denotes `∀ c ε : ℝ, 0 < ε → ∃ δ, 0 < δ ∧ F.Thin δ c ε`. -/
def Thins : Prop := ∀ c ε : ℝ, 0 < ε → ∃ δ, 0 < δ ∧ F.Thin δ c ε

/-- Data for fountain with fields including `nonneg`, `bound`. See `ArithmeticIntersections.Reel.Fountain.Thin.factor`, `ArithmeticIntersections.Reel.Fountain.Good.toClean`. -/
structure Clean : Prop extends F.toPool.Clear where
  nonneg : 0 ≤ F.cost
  bound : ∀ᶠ l in atTop, ∀ x ∈ F.valid, Tally l (F.entry x l) F.cost
  blue : ∀ x ∈ F.blue, (F.entry x).Blue
  thins : F.Thins
  thins_t : F.transpose.Thins

/-- Regular realization on a finer sheet. -/
structure Realized {A : S.Star} (L : Sheet A) (t : SheetDom A → F.Space) : Prop where
  reg (l i j) : L.Reg (fun v => F.entry (t v) l i j)
  over : ∀ᶠ E in stages p, ∀ v, L.Coord E v → t v ∈ F.blue ∧ (F.entry (t v)).Over E

/-- Enough analytic realization, on projected stars chosen after the
parameters and fine sheets chosen after all the precisions. -/
def Realizable (S : StudyOf p) (U : Region p) : Prop :=
  ∀ A : S.Star, A.dom.set ⊆ U → (∀ g ∈ F.germs, A.Approx g) →
    ∀ (x : SheetDom A) (δ : ℝ), 0 < δ → δ ≤ F.radius →
      ∀ y ∈ F.blue, F.sep y (F.obs x) ≤ δ →
        ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ∀ L : Sheet A, L.N = N →
          ∃ t, F.Traces x δ y η L t ∧ F.Realized L t

/-- Data for fountain with fields `realizable`. See `ArithmeticIntersections.Reel.Fountain.Good.mono`, `ArithmeticIntersections.Reel.Fountain.Good.toOn`. -/
structure Good (S : StudyOf p) (U : Region p) : Prop extends F.Clean, F.toPool.On S U where
  realizable : F.Realizable S U

variable {F}

lemma Good.mono (h : F.Good S U) (i : V ⊆ U) : F.Good S V where
  toClean := h.toClean
  valid hx := h.valid (i hx)
  continuous hx := h.continuous (i hx)
  germs f hf := (h.germs f hf).mono i
  realizable A hA := h.realizable A (hA.trans i)

end Fountain

/-- Basic interval of mobility: a literal matrix family, one scale, and two
shift parameters (in *unscaled* units). -/
structure Request (p : ℕ) [Fact p.Prime] where
  /-- Field of `Request` with type `Block`. See `ArithmeticIntersections.Reel.Request.good_blur`, `ArithmeticIntersections.Reel.Request.bound_blur`. -/
  X : Block
  /-- Field of `Request` with type `Block`. See `ArithmeticIntersections.Reel.Request.good_blur`, `ArithmeticIntersections.Reel.Request.bound_blur`. -/
  Y : Block
  /-- Field of `Request` with type `Fountain p X Y`. See `ArithmeticIntersections.Reel.Request.good_blur`, `ArithmeticIntersections.Reel.Request.bound_blur`. -/
  f : Fountain p X Y
  /-- Field of `Request` with type `PosReal`. See `ArithmeticIntersections.Reel.Shelf.ReadyFor.gap_dry`, `ArithmeticIntersections.Reel.Shelf.ReadyFor.gap_blur`. -/
  a : PosReal
  /-- Field of `Request` with type `ℝ`. See `ArithmeticIntersections.Reel.Shelf.ReadyFor.gap_dry`, `ArithmeticIntersections.Reel.Shelf.ReadyFor.rank_dry`. -/
  r : ℝ
  /-- Field of `Request` with type `ℝ`. See `ArithmeticIntersections.Reel.Shelf.ReadyFor.gap_dry`, `ArithmeticIntersections.Reel.Shelf.ReadyFor.rank_dry`. -/
  s : ℝ

namespace Request

variable (r : Request p)

/-- In fountain, `block` denotes `r.X.pair r.Y`. See `ArithmeticIntersections.Reel.Request.good_blur`, `ArithmeticIntersections.Reel.Request.bound_blur`. -/
@[instance_reducible]
def block := r.X.pair r.Y

/-- Positive total rank required to yield a row among Jensen generators. -/
structure Good (S : StudyOf p) (U : Region p) : Prop where
  info : r.f.Good S U
  rank_pos : 0 < r.block.rank

lemma Good.mono {r : Request p} (h : r.Good S U) (i : V ⊆ U) : r.Good S V :=
  ⟨h.info.mono i, h.rank_pos⟩

/-- In fountain, `cost` denotes `max |r.r| |r.s| + r.f.cost`. See `ArithmeticIntersections.Reel.Request.bound_frame`, `ArithmeticIntersections.Reel.Request.cost_nonneg`. -/
def cost : ℝ := max |r.r| |r.s| + r.f.cost

end Request

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
