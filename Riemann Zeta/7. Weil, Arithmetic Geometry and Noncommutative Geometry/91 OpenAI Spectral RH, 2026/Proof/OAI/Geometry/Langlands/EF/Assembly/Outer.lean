-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Assembly.API
public import OAI.Geometry.Langlands.EF.Assembly.File

/-!
# Outer layer of assembly

Router contract. Bucket pin chunks and two copies of bus chunks into bins;
per bin each worker receives a fixed number of arbitrary reads. Arbitrary
layout and within-packet flattening fixed in advance.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Outer

variable (s : Scale) (m : ℕ)

/-- In outer, `bus` denotes `s.e / 2^(m + 6) / s.Q`. See `EF.Assembly.Outer.Layout.Plan.tie_eq`, `EF.Assembly.Outer.Bus`. -/
def bus := s.e / 2^(m + 6) / s.Q
/-- In outer, `Bus` denotes `Fin (bus s m) → Chunk s`. See `EF.Assembly.Outer.Layout.Plan.tie_eq`, `EF.Assembly.Outer.Fabric.decode_target`. -/
abbrev Bus := Fin (bus s m) → Chunk s

/-- In outer, `PartId` denotes `Fin (s.P * s.f / s.Q)`. See `EF.Assembly.Outer.Coord`, `EF.Assembly.Outer.stream`. -/
abbrev PartId := Fin (s.P * s.f / s.Q)
/-- Packet flattening. -/
abbrev Flatten := Page.Row s × Fin s.f ≃ PartId s × Fin s.Q

/-- All chunk positions: packets and two copies of bus. -/
abbrev Coord (p : ℕ) := (Fin p × PartId s) ⊕ (Bool × Fin (bus s m))

/-- Chunks in each bin. -/
def src := s.T^10
/-- Chunks received by each worker from each bin. -/
def slots := s.T^9 + s.T^8

/-- Data for outer with fields `bins`, `map`. See `EF.Assembly.Outer.Buckets.file`, `EF.Assembly.Outer.Fabric.buckets`. -/
structure Buckets (p : ℕ) where
  /-- Field of `Buckets` with type `ℕ`. See `EF.Assembly.Outer.Buckets.file`, `EF.Assembly.Dispatch`. -/
  bins : ℕ
  /-- Field of `Buckets` with type `Fin bins × Fin (src s) ≃ Coord s m p`. See `EF.Assembly.Outer.Buckets.file`, `EF.Assembly.Manifest.buffer`. -/
  map : Fin bins × Fin (src s) ≃ Coord s m p
  /-- Field of `Buckets` with type `Fin bins × Fin (slots s) ↪ Fin (G s)`. See `EF.Assembly.Outer.Buckets.file`. -/
  addr : Fin bins × Fin (slots s) ↪ Fin (G s)

/-- In outer, `Commands` denotes `Workers s → Prog s × (Fin bins → Fin (slots s) → BitVec (s.n^12))`. See `EF.Assembly.Outer.Shape.Cmd`, `EF.Assembly.Outer.Buckets.file`. -/
abbrev Commands (bins : ℕ) :=
  Workers s → Prog s × (Fin bins → Fin (slots s) → BitVec (s.n^12))

section

variable {s m} {p : ℕ}

/-- Construction for outer used in `EF.Assembly.Outer.Fabric.decode_target`, `EF.Assembly.Outer.Layout.Plan.get_coord`. -/
def stream (e : Flatten s) (z : Fin p → Page.Packet s) (b : Bus s m) : Coord s m p → Chunk s
  | .inl (j, i) => fun a => z j (e.symm (i, a)).1 (e.symm (i, a)).2
  | .inr (_, i) => b i

/-- In outer, `gather` denotes `if h : w.toNat < src s then v ⟨_,h⟩ else fun _ => false`. See `EF.Assembly.Outer.Buckets.file`, `EF.Assembly.Outer.Fabric.deliver`. -/
def gather (v : Fin (src s) → Chunk s) (w : BitVec (s.n^12)) : Chunk s :=
  if h : w.toNat < src s then v ⟨_,h⟩ else fun _ => false

/-- Construction for outer used in `EF.Assembly.Outer.Fabric.decode_target`. -/
def Buckets.file (l : Buckets s m p) (c : Commands s l.bins) (v : Coord s m p → Chunk s)
    (w : Workers s) : File s :=
  Function.extend l.addr (fun x => gather (fun i => v (l.map (x.1, i))) ((c w).2 x.1 x.2))
    (fun _ _ => false)

end

variable (k : ℕ) (α : Type) [Bits α]

/-- A router around any worker. -/
structure Router (p : Page.Layout s (Rail s k × α)) (e : Flatten s)
    (run : File s × Prog s → ℤ) where
  /-- Field of `Router` with type `Buckets s m p.count`. -/
  layout : Buckets s m p.count
  small : layout.bins * (src s * s.Q) ≤ (k * 2 + 2) * s.e
  /-- Field of `Router` with type `Type`. -/
  β : Type
  [inst : Bits β]
  /-- Field of `Router` with type `Kit s k α β`. -/
  kit : Kit s k α β
  /-- Field of `Router` with type `Commands s layout.bins → s.Lane → Setting s`. -/
  enc : Commands s layout.bins → s.Lane → Setting s
  rewire : Rewire enc
  legal (c) : kit.Legal m (enc c)
  eval (c z) : kit.eval (enc c) z =
    ∑ᶠ b, ∏ᶠ w, run (layout.file c (stream e (p.pins z) b) w, (c w).1)

attribute [instance] Router.inst

/-- Predicate for outer used in `EF.Assembly.Outer.Claim`. -/
def At : Prop :=
  ∀ (α : Type) [Bits α], width α ≤ s.tiny 3 / s.H → s.T^20 ∣ width α →
  ∀ (p : Page.Layout s (Rail s k × α)) (e : Flatten s) (run : File s × Prog s → ℤ),
    HasTag s.h s.h (s.r * s.t^4) (s.r * s.t^4) run →
    Nonempty (Router s m k α p e run)

open Filter

/-- In outer, `Claim` denotes `∀ (k L m : ℕ), 1 ≤ k → 100 ≤ L → ∀ᶠ n in atTop, At ⟨L, n⟩ m k`. -/
def Claim : Prop :=
  ∀ (k L m : ℕ), 1 ≤ k → 100 ≤ L → ∀ᶠ n in atTop, At ⟨L, n⟩ m k

end OAI.Geometry.Langlands.EF.Assembly.Outer
