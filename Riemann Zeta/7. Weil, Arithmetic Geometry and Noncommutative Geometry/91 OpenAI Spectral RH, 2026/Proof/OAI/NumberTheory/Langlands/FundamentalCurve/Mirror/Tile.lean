-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Grid
public import OAI.NumberTheory.Langlands.ED.Code.Deck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceTensor
public import OAI.NumberTheory.Langlands.AbelLength

/-! Badges and tiles: the elliptical grid core for Mirror. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open scoped Ac Space

variable [Phases] {L : Type} [AddCommGroup L]

/-- Badge: d-dimensional grid, integral width B, and a linear probe map. -/
structure Badge (L : Type) [AddCommGroup L] where
  /-- Field of `Badge` with type `Type`. See `FundamentalCurve.Mirror.Badge.q`, `FundamentalCurve.Mirror.Badge.tw`. -/
  d : Type
  [fin : Fintype d]
  /-- Field of `Badge` with type `Matrix d d ℤ`. See `FundamentalCurve.Mirror.Badge.q`, `FundamentalCurve.Mirror.Badge.tw`. -/
  B : Matrix d d ℤ
  symm : B.IsSymm
  /-- Field of `Badge` with type `L →+ d → ℤ`. See `FundamentalCurve.Mirror.Badge.q`, `FundamentalCurve.Mirror.Badge.tw`. -/
  v : L →+ d → ℤ
  /-- Choice of nonvanishing trivialization on the cover. -/
  c : (d → P) → K0
  ne (p) : c p ≠ 0
  cocycle p {l} : Periods l → c (p + l) = deck B 0 l p * c p

attribute [instance] Badge.fin

variable {C : Ac} [Space C]

/-- A tile is a badge acted out in a grid. -/
structure Tile (L : Type) [AddCommGroup L] (X : C) where
  /-- Field of `Tile` with type `Badge L`. See `FundamentalCurve.Mirror.Tile.q`, `FundamentalCurve.Mirror.Tile.map`. -/
  badge : Badge L
  /-- Field of `Tile` with type `Grid (badge.d → DeckMod) X`. See `FundamentalCurve.Mirror.Tile.map`, `FundamentalCurve.Mirror.Tile.pre`. -/
  grid : Grid (badge.d → DeckMod) X

variable {d e : Type} {X Y : C}

/-- Construction for tile used in `FundamentalCurve.Mirror.Badge.adr`. -/
def redV : (d → P) →+ d → DeckMod where
  toFun p := fun i => red (p i)
  map_zero' := funext fun _ => map_zero red
  map_add' _ _ := funext fun _ => map_add red ..

namespace Badge

variable (b : Badge L)

/-- In tile, `Pts` denotes `b.d → P`. See `FundamentalCurve.Mirror.Badge.tw`, `FundamentalCurve.Mirror.Badge.path`. -/
abbrev Pts := b.d → P
/-- In tile, `Ids` denotes `b.d → DeckMod`. See `FundamentalCurve.Mirror.Badge.adr`, `FundamentalCurve.Mirror.Tile.move`. -/
abbrev Ids := b.d → DeckMod

/-- In tile, `q` denotes `deg b.B (b.v x)`. See `FundamentalCurve.Mirror.Tile.q`. -/
def q (x : L) := deg b.B (b.v x)
/-- In tile, `path` denotes `along (b.v x) p s`. -/
def path (x : L) (p : b.Pts) (s : P) := along (b.v x) p s
/-- In tile, `tw` denotes `twist b.B 0 (b.v x) p`. -/
def tw (x : L) (p : b.Pts) := twist b.B 0 (b.v x) p
/-- In tile, `adr` denotes `redV (s • vp (b.v x))`. See `FundamentalCurve.Mirror.Tile.move`. -/
def adr (x : L) (s : P) : b.Ids := redV (s • vp (b.v x))

end Badge

namespace Tile

variable (t : Tile L X)

/-- In tile, `q` denotes `t.badge.q`. -/
def q := t.badge.q

/-- In tile, `move` denotes `t.grid.move (t.badge.adr x s) f`. -/
def move (x : L) (s : P) (f : t.badge.Ids → K0) :=
  t.grid.move (t.badge.adr x s) f

/-- In tile, `post` denotes `⟨t.badge, t.grid.post h⟩`. -/
def post {D : Ac} [Space D] {Z : D}
    (h : Mor X X →ₐ[K0] Mor Z Z) : Tile L Z :=
  ⟨t.badge, t.grid.post h⟩

/-- In tile, `map` denotes `⟨t.badge, t.grid.map F hf⟩`. -/
def map {D : Ac} [Space D] (F : AF C D) (hf : Linear F) : Tile L (F X) :=
  ⟨t.badge, t.grid.map F hf⟩

/-- Construction for tile in terms of `ED.Code.Phases`, `Ac`. -/
def pre {L' : Type} [AddCommGroup L'] (w : L' →+ L) : Tile L' X :=
  ⟨{ t.badge with v := t.badge.v.comp w }, t.grid⟩

end Tile

/--
Which grids are `backed` by the bank?
Certain grids allow joint refinements on tensor products of arbitrarily
many such grids. This is how we formulate such a property; the criteria for
forming tensor products are in `Bank.Deep`.
-/
structure Bank (C : Ac) [Space C] where
  /-- Field of `Bank` with type `∀ {d : Type} [Fintype d] {X : C}, Grid (d → DeckMod) X → Prop`. See `FundamentalCurve.Mirror.Bank.good`. -/
  backs : ∀ {d : Type} [Fintype d] {X : C}, Grid (d → DeckMod) X → Prop

/-- In tile, `good` denotes `W.backs t.grid`. -/
def Bank.good (W : Bank C) (t : Tile L X) : Prop := W.backs t.grid

/-- In tile, `box` denotes `f (r ∘ Sum.inl) * g (r ∘ Sum.inr)`. See `FundamentalCurve.Mirror.Joint`. -/
def box (f : (d → DeckMod) → K0) (g : (e → DeckMod) → K0)
    (r : d ⊕ e → DeckMod) := f (r ∘ Sum.inl) * g (r ∘ Sum.inr)

variable [Tensor C]

/-- In tile, `Joint` denotes `∀ r f g, c.move r (box f g) = a.move (r ∘ Sum.inl) f ⊗ₐ b.move (r ∘ Sum.inr) g`. -/
def Joint (a : Grid (d → DeckMod) X) (b : Grid (e → DeckMod) Y)
    (c : Grid (d ⊕ e → DeckMod) (X ⊗ₒ Y)) :=
  ∀ r f g, c.move r (box f g) =
    a.move (r ∘ Sum.inl) f ⊗ₐ b.move (r ∘ Sum.inr) g

variable [Abel C] [Measured C] [SpaceTensor C]

/-- Conditions for tile with fields including `grid`, `idle`. -/
structure Bank.Deep (W : Bank C) : Prop where
  grid (d : Type) [Fintype d] {r : ℝ} (hr : 0 < r) :
    ∃ (X : C) (a : Grid (d → DeckMod) X), len C X = r ∧ W.backs a
  idle (X : C) : W.backs (Grid.idle (Empty → DeckMod) X)
  joint {d e : Type} [Fintype d] [Fintype e] {X Y : C} {a : Grid (d → DeckMod) X}
    {b : Grid (e → DeckMod) Y} : W.backs a → W.backs b → ∃ c, Joint a b c ∧ W.backs c
  amp {d : Type} [Fintype d] {X : C} {a : Grid (d → DeckMod) X} :
    W.backs a → ∀ Y, W.backs (a.map (tLeft Y) (linear_tLeft _))
  via {d : Type} [Fintype d] {X Y : C} {a : Grid (d → DeckMod) X} :
    W.backs a → (e : IsoA X Y) → ∃ b : Grid (d → DeckMod) Y,
      W.backs b ∧ ∀ u f, a.move u f ≫ₐ e.hom = e.hom ≫ₐ b.move u f

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
