-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module
public import OAI.Geometry.Langlands.EF.Assembly.Bus.Decode
public import OAI.Geometry.Langlands.EF.Assembly.Manifest

/-! Dispatch certificate: manifest satisfying bus semantics. -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly

open Page Slot Outer

variable {s : Scale} {m p B : ℕ} {g : TCGrid}

/-- In dispatch, `budget` denotes `s.e / 2^(m+8)`. See `EF.Assembly.Pages`, `EF.Assembly.Dispatch`. -/
def budget (s : Scale) (m : ℕ) := s.e / 2^(m+8)

/-- In dispatch, `overhead` denotes `s.P * s.n^5 + s.Q`. -/
def overhead (s : Scale) := s.P * s.n^5 + s.Q

/-- In dispatch, `packLen` denotes `s.P * s.f / s.Q`. See `EF.Assembly.portBound`. -/
def packLen (s : Scale) := s.P * s.f / s.Q

/-- In dispatch, `portBound` denotes `need s (s.P * s.b^80) + packLen s`. -/
def portBound (s : Scale) := need s (s.P * s.b^80) + packLen s

/-- In dispatch, `Pages` denotes `{d : Desc s // d.Valid p (budget s m)}`. See `EF.Assembly.Dispatch`. -/
abbrev Pages (s : Scale) (m p : ℕ) := {d : Desc s // d.Valid p (budget s m)}

/-- In dispatch, `PortId` denotes `Node s × Port s`. -/
abbrev PortId (s : Scale) := Node s × Port s

/-- Conditions for dispatch with fields including `room`, `many`. See `EF.Assembly.Dispatch`. -/
structure Horizon (s : Scale) (m p B : ℕ) (g : TCGrid) : Prop where
  room : budget s m + edges s * overhead s + pages s * size s 0 * s.Q ≤ bus s m * s.Q
  many : 0 < pages s
  width : s.P * s.b^80 < 2^(s.n^5)
  fits : ports s * portBound s + (bus s m / pages s + 1) ≤ maxSize s
  key_bits : s.h^2 ≤ g.w
  edge_card : edges s ≤ g.N
  ports_fit : ports s < 2^g.w
  packet_fit : p < 2^g.w
  pack_fit : packLen s < 2^g.w
  header_fit : s.P * s.n^5 < 2^g.w
  q_fit : s.Q < 2^g.w
  src_fit : src s < 2^g.w
  bus_fit : bus s m < 2^g.w
  wide : Nat.card (Ticket s × Port s) ≤ g.N
  cells : Nat.card (Cell s B) ≤ g.N

/-- Buffer specified by the manifest for a given chunk stream. -/
def Manifest.buffer (l : Buckets s m p) (u : Manifest s l.bins)
    (v : Node s) (t : Coord s m p → Chunk s) (k : ℕ) : Chunk s :=
  ((u.read v k).map (t ∘ l.map)).getD (fun _ => false)

/-- Conditions for dispatch with fields `fits`, `header`. See `EF.Assembly.Dispatch`. -/
structure Serves (l : Buckets s m p) (d : Desc s) (u : Manifest s l.bins) : Prop where
  fits : Bus.Fits d
  header (v) : u.header v = Bus.ficha d p v
  payload :
    ∃ tail : Bus.Tail d (bus s m), ∀ (c : Codec s) z b v,
      Bus.Payload d c z b tail v (u.buffer l v (stream c.pkt z b))

/-- Predicate for dispatch in terms of `EF.Scale`, `EF.TCGrid`. -/
def Dispatch : Prop :=
  ∀ {s : Scale} {m p : ℕ} {g : TCGrid} (l : Buckets s m p), Weather s l.bins g →
    Horizon s m p l.bins g →
      ∃ u : Pages s m p → Manifest s l.bins, Stamped g Subtype.val u ∧
        ∀ d, Serves l d.val (u d)

end OAI.Geometry.Langlands.EF.Assembly
