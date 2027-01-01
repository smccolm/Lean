-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.CurrencyAPI
public import OAI.Geometry.Langlands.EF.Tile.TagAPI
public import OAI.Geometry.Langlands.EF.Compactor
public import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Parameters and index sets for the tile expansion
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile

/-- Fixed structural parameters. -/
structure Fixed where
  /-- Field of `Fixed` with type `ℕ`. See `EF.Tile.Fixed.valid`, `EF.Tile.Setup.Hpos`. -/
  k : ℕ
  /-- Field of `Fixed` with type `ℕ`. See `EF.Tile.Fixed.valid`, `EF.Tile.Setup.Hpos`. -/
  Z : ℕ
  /-- Field of `Fixed` with type `Currency.Param k Z`. See `EF.Tile.Fixed.valid`, `EF.Tile.Setup.Hpos`. -/
  p : Currency.Param k Z
  /-- Field of `Fixed` with type `Compactor`. See `EF.Tile.Setup.tc_pull`, `EF.Tile.Setup.tc_push`. -/
  compactor : Compactor

namespace Fixed

variable (c : Fixed)

/-- Families of paths. Each bin has regular and singleton paths. -/
abbrev Fam := BitVec c.p.B × Bool

/-- In setup, `h` denotes `bif f.2 then c.p.H else 1`. See `EF.Tile.Fixed.valid`, `EF.Tile.Setup.dstArc`. -/
def h (f : c.Fam) : ℕ := bif f.2 then c.p.H else 1

lemma valid (f : c.Fam) : c.p.Valid (c.h f) := by
  cases f with
  | mk a b =>
    cases b
    · exact .inr rfl
    · exact .inl rfl

instance (f : c.Fam) : NeZero (c.h f) where
  out := by
    rcases c.valid f with e | e <;> have := c.p.H_gt <;> omega

/-- In setup, `Step` denotes `Fin (c.h f)`. See `EF.Tile.Setup.dstArc`, `EF.Tile.Setup.tc_src`. -/
abbrev Step (f : c.Fam) := Fin (c.h f)
/-- In setup, `Col` denotes `Fin (c.h f + 1)`. See `EF.Tile.Setup.live_rowAt`, `EF.Tile.Setup.rowAt_zero`. -/
abbrev Col (f : c.Fam) := Fin (c.h f + 1)
/-- In setup, `Chunk` denotes `Fin (2 ^ c.p.b)`. See `EF.Tile.Fixed.Lane`. -/
abbrev Chunk := Fin (2 ^ c.p.b)

/-- Channels for Post. `none` = metadata; every other slot corresponds to
one chunk of a hub-to-column message, replicated over the address set. -/
abbrev Lane := Option (Σ f : c.Fam, c.Col f × c.Chunk)

-- We can pad Post's slot count very generously; it's a fixed constant.
/-- In setup, `slots` denotes `Nat.card c.Lane`. See `EF.Tile.Setup.coherent`, `EF.Tile.Setup.post_load`. -/
def slots : ℕ := Nat.card c.Lane

/-- Construction for setup used in `EF.Tile.Fixed.large`, `EF.Tile.Setup.mon_base`. -/
def D := 1000 + c.k + c.Z + c.p.A + c.p.B + c.p.b + c.p.M +
  c.p.H + 2 ^ c.p.b + Nat.card c.Fam + c.slots + 2 ^ c.slots + c.compactor.c

lemma large : 1000 ≤ c.D := by unfold D; repeat apply Nat.le_add_right_of_le; try exact le_rfl

/-- Construction for setup used in `EF.Tile.Setup.demand_eq`, `EF.Tile.Setup.slice_exists`. -/
def tile (V : ℕ) : Param c.k c.Z V where
  A := c.p.A
  c := c.slots
  M := c.D ^ 200 * V
  δ := c.p.δ
  A_pos := c.p.A_pos
  δ_pos := c.p.δ_pos

end Fixed

/-- The hypotheses for one expansion. D fixed first, then V large.
After P and K, take u large and v = Vu. -/
structure Setup extends Fixed where
  /-- Field of `Setup` with type `ℕ`. See `EF.Tile.Setup.Vpos`, `EF.Tile.Setup.demand_eq`. -/
  V : ℕ
  Vlarge : toFixed.D ^ 200 ≤ V
  covers : 2 * (k : ℝ) * ((toFixed.D ^ 200 : ℕ) : ℝ) ≤ p.δ * V
  /-- Field of `Setup` with type `ℕ`. See `EF.Tile.Setup.path`. -/
  P : ℕ
  /-- Field of `Setup` with type `ℕ`. See `EF.Tile.Setup.tc_bin`, `EF.Tile.Setup.tc_src`. -/
  K : ℕ
  /-- Field of `Setup` with type `ℕ`. See `EF.Tile.Setup.tc_bin`, `EF.Tile.Setup.tc_src`. -/
  u : ℕ
  upos : 0 < u
  tight : 2 ^ (K + (V*u).log2) ≤ u ^ 2
  space : toFixed.D ^ 200 * u ^ 2 < 2 ^ u
  /-- Field of `Setup` with type `p.Stage P K (V*u)`. See `EF.Tile.Setup.path`. -/
  stage : p.Stage P K (V*u)

namespace Setup

open Currency.Param

variable (c : Setup)

-- reducible abbreviation so unification unpacks where needed.
/-- In setup, `v` denotes `c.V * c.u`. See `EF.Tile.Setup.tc_bin`, `EF.Tile.Setup.tc_src`. -/
abbrev v := c.V * c.u

lemma Vpos : 0 < c.V := by
  have := c.toFixed.large
  exact lt_of_lt_of_le (pow_pos (by omega) _) c.Vlarge

/-- In setup, `m` denotes `2 ^ c.u`. See `EF.Tile.Setup.mpos`, `EF.Tile.Setup.placed`. -/
def m := 2 ^ c.u

lemma mpos : 0 < c.m := pow_pos (by decide) _

/-- Volume multiplier, the poly-log cost from currency. -/
def mult := (1 + c.K) * (1 + c.v.log2)^c.K

/-- Addresses. Used for both original endpoints and positions in columns;
we pad all columns to the full address set. -/
abbrev Addr := BitVec c.u

lemma card_addr : Nat.card c.Addr = c.m := by
  rw [Bits.card, width_bitVec]; rfl

/-- Padded path index. -/
abbrev Key := c.Fam × c.Addr

/-- In setup, `Token` denotes `c.p.Tok c.K c.v`. See `EF.Tile.Setup.tc_bin`, `EF.Tile.Setup.tc_src`. -/
abbrev Token := c.p.Tok c.K c.v
/-- In setup, `PathJob` denotes `c.p.Job c.K c.v (c.h f)`. See `EF.Tile.Setup.tc_label`, `EF.Tile.Setup.Jobs`. -/
abbrev PathJob (f : c.Fam) := c.p.Job c.K c.v (c.h f)
/-- In setup, `PathTok` denotes `c.Step f → c.Token`. See `EF.Tile.Setup.arcTokens`. -/
abbrev PathTok (f : c.Fam) := c.Step f → c.Token
/-- In setup, `Port` denotes `c.p.Port c.v`. See `EF.Tile.Setup.columnPins_rowAt`, `EF.Tile.Setup.arcPins`. -/
abbrev Port := c.p.Port c.v
/-- In setup, `Msg` denotes `c.p.Msg c.v`. -/
abbrev Msg := c.p.Msg c.v

/-- In setup, `Tokens` denotes `c.Addr → c.Token`. See `EF.Tile.Setup.dstArc`, `EF.Tile.Setup.sparse`. -/
abbrev Tokens := c.Addr → c.Token
/-- In setup, `Jobs` denotes `(z : c.Key) → c.PathJob z.1`. See `EF.Tile.Setup.tc_label`, `EF.Tile.Setup.score_label`. -/
abbrev Jobs := (z : c.Key) → c.PathJob z.1

/-- In setup, `Mask` denotes `c.Addr → Bool`. See `EF.Tile.Setup.placed`, `EF.Tile.Setup.ranked`. -/
abbrev Mask := c.Addr → Bool
/-- In setup, `Layers` denotes `(f : c.Fam) → c.Step f → c.Mask`. See `EF.Tile.Setup.tc_src`, `EF.Tile.Setup.dst`. -/
abbrev Layers := (f : c.Fam) → c.Step f → c.Mask

/-- In setup, `Perm` denotes `Equiv.Perm c.Addr`. See `EF.Tile.Setup.dstArc`, `EF.Tile.Setup.placed`. -/
abbrev Perm := Equiv.Perm c.Addr

/-- In setup, `Lbl` denotes `Label (2 * c.u)`. See `EF.Tile.Setup.tc_label`, `EF.Tile.Setup.leaf_zero`. -/
abbrev Lbl := Label (2 * c.u)
/-- In setup, `Catalyst` denotes `BitVec ((c.tile c.V).cap c.u)`. See `EF.Tile.Setup.demand_eq`, `EF.Tile.Setup.leaf_zero`. -/
abbrev Catalyst := BitVec ((c.tile c.V).cap c.u)
/-- In setup, `Tags` denotes `TagPins c.u (c.Z * c.v)`. See `EF.Tile.Setup.demand_eq`, `EF.Tile.Setup.leaf_zero`. -/
abbrev Tags := TagPins c.u (c.Z * c.v)
/-- In setup, `Pins` denotes `(Axis c.k → c.Catalyst) × c.Tags`. See `EF.Tile.Setup.demand_eq`, `EF.Tile.Setup.leaf_zero`. -/
abbrev Pins := (Axis c.k → c.Catalyst) × c.Tags
/-- In setup, `Mail` denotes `Post c.u c.slots c.v`. See `EF.Tile.Setup.post`. -/
abbrev Mail := Post c.u c.slots c.v

end Setup

end OAI.Geometry.Langlands.EF.Tile
