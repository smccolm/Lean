-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Defs

open Classical

noncomputable section

namespace GaussianFoundations.Seed

variable {W L E T A : Type}

/-- `W × Bool`, as used in `Seed.allPorts_add`, `Seed.mem_allPorts`. -/
abbrev Port (W : Type) := W × Bool

/-- `(d.1, !d.2)`, as used in `Seed.mate_mk`, `Seed.mate_ne`. -/
def mate (d : Port W) : Port W := (d.1, !d.2)

@[simp] lemma mate_mate (d : Port W) : mate (mate d) = d := by simp [mate]
@[simp] lemma mate_fst (d : Port W) : (mate d).1 = d.1 := rfl
@[simp] lemma mate_snd (d : Port W) : (mate d).2 = !d.2 := rfl
@[simp] lemma mate_mk (e : W) (s : Bool) : mate (e, s) = (e, !s) := rfl
lemma mate_injective : Function.Injective (mate (W := W)) := Function.Involutive.injective mate_mate
lemma mate_ne (d : Port W) : mate d ≠ d := fun h => by simpa using congrArg Prod.snd h

/-- `Multiset (List (Port W))`, as used in `Seed.allPorts_add`, `Seed.mem_allPorts`. -/
abbrev Net (W : Type) := Multiset (List (Port W))

/-- Construction for plane graphs used in `Seed.allPorts_add`, `Seed.mem_allPorts`. -/
def allPorts (G : Net W) : Multiset (Port W) := G.bind fun v => (v : Multiset (Port W))

@[simp] lemma allPorts_zero : allPorts (0 : Net W) = 0 := rfl
@[simp] lemma allPorts_cons (v) (G : Net W) : allPorts (v ::ₘ G) = (v : Multiset (Port W)) + allPorts G :=
  Multiset.cons_bind ..
@[simp] lemma allPorts_add (G H : Net W) : allPorts (G + H) = allPorts G + allPorts H := Multiset.add_bind ..
lemma mem_allPorts {d} {G : Net W} : d ∈ allPorts G ↔ ∃ v ∈ G, d ∈ v := by simp [allPorts]

/-- `(allPorts G).map mate = allPorts G`, as used in `Seed.Cut.mem_any`, `Seed.Cut.leg_mem`. -/
def Paired (G : Net W) : Prop := (allPorts G).map mate = allPorts G

/-- Construction for plane graphs used in `Seed.Draw.mem_loose`, `Seed.Narrow.loose_le`. -/
def loose (G : Net W) : Multiset (Port W) := (allPorts G).filter fun d => mate d ∉ allPorts G

/-- Conditions for plane graphs with fields `ne`, `spread`. See `Seed.Draw.exists_exit`. -/
structure Linked (G : Net W) : Prop where
  ne : ∀ v ∈ G, v ≠ []
  spread : ∀ c : W → Prop, (∀ v ∈ G, ∀ d ∈ v, ∀ d' ∈ v, c d.1 → c d'.1) →
    ∀ d ∈ allPorts G, ∀ d' ∈ allPorts G, c d.1 → c d'.1

/-- Conditions for plane graphs with fields `even`, `supp`. See `Seed.PlanarityCertificateLabels.Tour.plane_of_nested`. -/
structure IsCycle (G : Net W) (f : W → ZMod 2) : Prop where
  even : ∀ v ∈ G, (v.map fun d => f d.1).sum = 0
  supp : ∀ d, d ∉ allPorts G → f d.1 = 0

/-- Construction for plane graphs used in `Seed.Draw.turns_map`, `Seed.Draw.turns_congr`. -/
def Turns (φ : Port W → ZMod 2) : ZMod 2 → List (Port W) → ZMod 2 → Prop
  | a, [], b => a = b
  | a, d :: v, b => φ d = a ∧ Turns φ (φ (mate d)) v b

/-- Predicate for plane graphs used in `Seed.PlanarityCertificateLabels.Tour.plane_of_nested`, `Seed.PlanarityCertificateLabels.Tour.colour_of_plane`. -/
def IsBoundary (G : Net W) (f : W → ZMod 2) : Prop :=
  ∃ φ : Port W → ZMod 2, (∀ d ∈ allPorts G, f d.1 = φ d + φ (mate d)) ∧ ∀ v ∈ G, ∃ a, Turns φ a v a

/-- Predicate for plane graphs used in `Seed.Surface.handles`, `Seed.SurfaceClaim`. -/
def Handles (γ : ℕ) (G : Net W) : Prop :=
  ∃ Λ : (W → ZMod 2) →ₗ[ZMod 2] Fin γ → ZMod 2, ∀ f, IsCycle G f → Λ f = 0 → IsBoundary G f

/-- Construction for plane graphs used in `Seed.Draw.mem_outerVertex`, `Seed.PlanarityCertificateLabels.mem_outerVertex`. -/
def outerVertex (ls : List L) : List (Port (L ⊕ E)) := ls.reverse.map fun l => (.inl l, false)

/-- Conditions for plane graphs with fields including `paired`, `nodup`, `legs`, `linked`. See `Seed.Cut.disc_strip`. -/
structure IsDisc (ls : List L) (G : Net (L ⊕ E)) : Prop where
  paired : Paired (outerVertex ls ::ₘ G)
  nodup : (allPorts G).Nodup
  legs : ∀ l, (.inl l, false) ∉ allPorts G
  linked : Linked G
  plane : ∀ f, IsCycle (outerVertex ls ::ₘ G) f → IsBoundary (outerVertex ls ::ₘ G) f

/-- Structure for plane graphs with fields `Edge`, `Tile`, `ports`, `legs`. See `Seed.Cut.expand_ext`. -/
structure Box (L : Type) where
  /-- Field of `Box` used by `Seed.Cut.expand_ext`, `Seed.Surface.leg_mem`. -/
  Edge : Type
  /-- Field of `Box` used by `Seed.Round.core`, `Seed.Cut.expand_ext`. -/
  Tile : Type
  [fintype : Fintype Tile]
  /-- Field of `Box` used by `Seed.Cut.expand_ports`, `Seed.Surface.ok_of_mem_ports`. -/
  ports : Tile → List (Port (L ⊕ Edge))
  legs : ∀ t l, (.inl l, false) ∉ ports t

attribute [instance] Box.fintype

/-- `{R | Paired (outerVertex ls ::ₘ R.map S.ports)}`, as used in `Seed.Surface.mem_diagrams`, `Seed.Surface.leg_mem`. -/
def Box.diagrams (S : Box L) (ls : List L) : Set (Multiset S.Tile) := {R | Paired (outerVertex ls ::ₘ R.map S.ports)}

/-- `∀ R ∈ S.diagrams ls, R.card ≤ M ∧ IsDisc ls (R.map S.ports)`, as used in `Seed.Round.value_eq`, `Seed.Draw.total_fill`. -/
def Box.Good (S : Box L) (ls : List L) (M : ℕ) : Prop :=
  ∀ R ∈ S.diagrams ls, R.card ≤ M ∧ IsDisc ls (R.map S.ports)

/-- Predicate for plane graphs used in `Seed.Surface.value_eq`, `Seed.Circ.single_tight`. -/
def Box.Tight (S : Box L) (number : L → ℕ) (b : ℕ) : Prop :=
  ∀ ls, ∀ R ∈ S.diagrams ls, (ls.map number).count 0 = 1 → (ls.map number).Perm (List.range b)

/-- `∑ᶠ R ∈ S.diagrams ls, (R.map wt).prod`, as used in `Seed.Draw.total_fill`, `Seed.Draw.Covers.total`. -/
def Box.total [CommSemiring A] (S : Box L) (ls : List L) (wt : S.Tile → A) : A :=
  ∑ᶠ R ∈ S.diagrams ls, (R.map wt).prod

/-- `(d.1.map (·, y) (·, y), d.2)`, as used in `Seed.Draw.rename_addIndex`, `Seed.Draw.addIndex_mem_up`. -/
def addIndex (d : Port (ℕ ⊕ E)) (y : ℕ) : Port ((ℕ × ℕ) ⊕ (E × ℕ)) := (d.1.map (·, y) (·, y), d.2)

/-- Construction for plane graphs used in `Seed.Cut.expand_ext`, `Seed.Cut.expand_ports`. -/
def Box.expand (S : Box ℕ) (m : ℕ) : Box (ℕ × ℕ) where
  Edge := S.Edge × ℕ
  Tile := Σ s : S.Tile, List.Vector (Fin m) (S.ports s).length
  ports t := List.zipWith addIndex (S.ports t.1) (t.2.1.map Fin.val)
  legs t l h := by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
    rw [List.getElem_zipWith] at e
    have := List.getElem_mem (List.lt_length_left_of_zipWith hi)
    generalize (S.ports t.1)[i]'(List.lt_length_left_of_zipWith hi) = d at this e
    obtain ⟨k | k, s⟩ := d <;> simp [addIndex] at e
    exact S.legs _ _ (e.2 ▸ this)

/-- Construction for plane graphs used in `Seed.Draw.legWords_fst`, `Seed.Surface.mem_legWords`. -/
def legWords (b : ℕ) (x : ℕ → Bool) : List (ℕ × ℕ) := (List.range b).map fun k => (k, (x k).toNat)

/-- Construction for plane graphs used in `Seed.Draw.contraction_eq`, `Seed.Circ.single_contraction`. -/
def Box.contraction [CommSemiring A] (S : Box ℕ) (m : ℕ) (F : S.Tile → List ℕ → A) (b : ℕ) (x : ℕ → Bool) : A :=
  (S.expand m).total (legWords b x) fun t => F t.1 (t.2.1.map Fin.val)

/-- `ℕ → ℤ`, as used in `Seed.Circ.tagCounter_nonneg`, `Seed.Narrow.Framed.graphCounter_name`. -/
abbrev Counter := ℕ → ℤ

/-- `if 0 ≤ c then (-1) ^ c 1 * 2 ^ (-c 0) else 0`, as used in `Seed.Circ.weight_sum`, `Seed.Round.eval_mono`. -/
def weight (c : Counter) : ℝ := if 0 ≤ c then (-1) ^ c 1 * 2 ^ (-c 0) else 0

/-- `AddMonoidAlgebra ℕ Counter`, as used in `Seed.Draw.mon_add`, `Seed.Draw.mon_mem`. -/
abbrev Series := AddMonoidAlgebra ℕ Counter

/-- `AddMonoidAlgebra.single c 1`, as used in `Seed.Cut.prod_mono`, `Seed.Round.eval_mono`. -/
def mono (c : Counter) : Series := AddMonoidAlgebra.single c 1

/-- Structure for plane graphs with fields `count`, `start`. See `Seed.Round.core`. -/
structure CountedTileSet extends Box (ℕ × ℕ) where
  /-- Field of `CountedTileSet` used by `Seed.Round.card_counts`, `Seed.Narrow.Framed.count_name`. -/
  count : Tile → Counter
  /-- Field of `CountedTileSet` used by `Seed.Narrow.easy_start`, `Seed.Round.core`. -/
  start : Counter

/-- Conditions for plane graphs with fields including `good`, `tight`, `deg`, `card`. See `Seed.Round.core`. -/
structure CountedTileSet.Fits (P : CountedTileSet) (b r n : ℕ) : Prop where
  good : ∀ x, P.Good (legWords b x) (2 ^ r)
  tight : P.Tight Prod.fst b
  deg : ∀ t, (P.ports t).length ≤ 3
  card : Fintype.card P.Tile ≤ 2 ^ n
  count_le : ∀ t j, |P.count t j| ≤ 2 ^ r
  start_le : ∀ j, |P.start j| ≤ 2 ^ r
  count_zero : ∀ t j, r ≤ j → P.count t j = 0
  start_zero : ∀ j, r ≤ j → P.start j = 0

/-- `P.start + (R.map P.count).sum`, as used in `Seed.Round.sum_tally`, `Seed.Surface.sum_tally`. -/
def CountedTileSet.diagramCounter (P : CountedTileSet) (R : Multiset P.Tile) : Counter := P.start + (R.map P.count).sum

/-- Construction for plane graphs used in `Seed.Surface.neighbour_bijective`, `Seed.Sorting.view_eq`. -/
def neighbour {h : ℕ} (i : Fin (2 ^ h)) (r : ℕ) : Fin (2 ^ h) := ⟨(i + 2 ^ r) % 2 ^ h, Nat.mod_lt _ (by positivity)⟩

/-- `(i + 2 ^ h * x i) % 2 ^ h ^ 3`, as used in `Seed.Sorting.input_mod`, `Seed.Pack.Setup.input_lt`. -/
def input (h : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := (i + 2 ^ h * x i) % 2 ^ h ^ 3

/-- `h ^ 3 + 2 * h * w`, as used in `Seed.Surface.lt_numLegs`, `Seed.Narrow.Framed.lt_numLegs_of_mem_raw`. -/
def numLegs (h w : ℕ) : ℕ := h ^ 3 + 2 * h * w

/-- `Fin (2 ^ h) → Fin h → Fin w → Bool`, as used in `Seed.Surface.handles`, `Seed.Circ.sum_settings`. -/
abbrev Setting (h w : ℕ) := Fin (2 ^ h) → Fin h → Fin w → Bool

/-- Construction for plane graphs used in `Seed.Surface.nodeBits_input`, `Seed.Surface.nodeBits_other`. -/
def nodeBits {h w : ℕ} (x : ℕ → ℕ) (y : Setting h w) (i : Fin (2 ^ h)) (k : ℕ) : Bool :=
  if k < h ^ 3 then (input h x i).testBit k else
    let r := (k - h ^ 3) / (2 * w)
    let p := (k - h ^ 3) % (2 * w)
    if hr : r < h then
      if hp : p < w then y i ⟨r, hr⟩ ⟨p, hp⟩
      else if hq : 2 * w - 1 - p < w then y (neighbour i r) ⟨r, hr⟩ ⟨2 * w - 1 - p, hq⟩ else false
    else false

/-- Construction for plane graphs used in `Seed.Surface.handles`, `Seed.Surface.exists_part`. -/
def CountedTileSet.fillings (P : CountedTileSet) (h w : ℕ) (x : ℕ → ℕ) : Set (Setting h w × (Fin (2 ^ h) → Multiset P.Tile)) :=
  {p | ∀ i, p.2 i ∈ P.diagrams (legWords (numLegs h w) (nodeBits x p.1 i))}

/-- Construction for plane graphs used in `Seed.Round.value_eq`, `Seed.Surface.value_eq`. -/
def CountedTileSet.value (P : CountedTileSet) (h w : ℕ) (x : ℕ → ℕ) : ℝ := ∑ᶠ p ∈ P.fillings h w x, weight (∑ i, P.diagramCounter (p.2 i))

/-- Predicate for plane graphs used in `Seed.Round.core`, `Seed.Round.compress`. -/
def CountedTileSet.Size (P : CountedTileSet) (h w V : ℕ) : Prop :=
  ∀ x, ∀ p ∈ P.fillings h w x, 0 ≤ ∑ i, P.diagramCounter (p.2 i) → ∑ i, (p.2 i).card ≤ 2 ^ h * V

/-- `∃ z : ℤ, |a - b - z| ≤ ε`, as used in `Seed.Agree.add`, `Seed.Agree.sum`. -/
def Agree (ε a b : ℝ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

end GaussianFoundations.Seed
