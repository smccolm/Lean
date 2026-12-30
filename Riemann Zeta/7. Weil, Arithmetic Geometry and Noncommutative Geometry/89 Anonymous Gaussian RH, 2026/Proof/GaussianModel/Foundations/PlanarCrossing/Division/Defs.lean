-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.PlaneGraphs

open Finset

namespace GaussianFoundations.Seed.Division

/-- `y / 2 ^ (w * i) % 2 ^ w`, as used in `Seed.Division.fld_ext`, `Seed.Division.fld_succ`. -/
def fld (w y i : ℕ) : ℕ := y / 2 ^ (w * i) % 2 ^ w

section Stage

variable (g N : ℕ) (Y : Finset ℕ) (own : ℕ → ℕ → ℕ) (nb : ℕ → ℕ → ℕ → ℕ) (t : ℕ)

/-- Construction for division used in `Seed.Division.Cubic.mass_eq`, `Seed.Narrow.easy_mass`. -/
def mass (A : ℕ) : ℕ :=
  ∑ y ∈ Y, if own y t % N = A then 1 + g * ∑ j ∈ range 3, (if nb y j t % N = A then 0 else 1) else 0

/-- Construction for division used in `Seed.Narrow.easy_pull`, `Seed.Division.Choice`. -/
def pull (A B : ℕ) : ℕ :=
  ∑ y ∈ Y, if own y t % N = A then ∑ j ∈ range 3, (if nb y j t = B ∧ nb y j (t + 1) % N = B % N then 1 else 0) else 0

/-- Predicate for division used in `Seed.Narrow.step_iff`, `Seed.Narrow.test_choice`. -/
def Choice (x B : ℕ) : Prop :=
  B = own x t ∨ mass g N Y own nb t (own x t % N) ≤ 12 * g * pull N Y own nb t (own x t % N) B

/-- Predicate for division used in `Seed.Division.step_congr`, `Seed.Division.Labels.step_iff`. -/
def Step (x : ℕ) : Prop :=
  own x t / N = mass g N Y own nb t (own x t % N) ∧
    ∃ B, Choice g N Y own nb t x B ∧ own x (t + 1) % N = B % N ∧ ∀ B', Choice g N Y own nb t x B' → B' ≤ B

end Stage

/-- Structure for division with fields `k`, `a`. See `Seed.Division.Labels.mem`. -/
structure Par where
  /-- Field of `Par` used by `Seed.Narrow.short_k`, `Seed.Narrow.easy_mass`. -/
  k : ℕ
  /-- Field of `Par` used by `Seed.Narrow.short_a`, `Seed.Narrow.easy_mass`. -/
  a : ℕ

namespace Par

variable {L E : Type} (p : Par) (ports : ℕ → List (Port (L ⊕ E)))

/-- `17 * (p.k + 2)`, as used in `Seed.Narrow.short_s`, `Seed.Narrow.test_step`. -/
def s : ℕ := 17 * (p.k + 2)

/-- `2 ^ (69 * (p.k + 2))`, as used in `Seed.Narrow.short_Q`, `Seed.Narrow.Pick.Q_le`. -/
def Q : ℕ := 2 ^ (69 * (p.k + 2))

/-- `p.a + 69 * (p.k + 2) + 1`, as used in `Seed.Narrow.short_d`, `Seed.Division.exists_labels`. -/
def d : ℕ := p.a + 69 * (p.k + 2) + 1

/-- `p.d * (p.s + 1)`, as used in `Seed.Narrow.Framed.Large.hb_le`, `Seed.Narrow.Framed.sound_iff`. -/
def hb : ℕ := p.d * (p.s + 1)

/-- `fld p.hb y 4`, as used in `Seed.Narrow.easy_vert`, `Seed.Narrow.Setup.erase`. -/
def vert (y : ℕ) : ℕ := fld p.hb y 4

/-- `fld p.d (fld p.hb y j) t`, as used in `Seed.Narrow.easy_mass`, `Seed.Narrow.easy_pull`. -/
def nb (y j t : ℕ) : ℕ := fld p.d (fld p.hb y j) t

/-- `p.nb y 3 t`, as used in `Seed.Narrow.easy_par_own`, `Seed.Narrow.easy_mass`. -/
def own (y t : ℕ) : ℕ := p.nb y 3 t

/-- Construction for division used in `Seed.Division.rename_labelledPorts`, `Seed.Narrow.Setup.erase`. -/
def labelledPorts (y : ℕ) : List (Port (L ⊕ E × ℕ × ℕ)) :=
  (ports (p.vert y)).mapIdx fun j d =>
    (d.1.map id (·, if d.2 then (fld p.hb y 3, fld p.hb y j) else (fld p.hb y j, fld p.hb y 3)), d.2)

/-- Conditions for division with fields including `nonempty`, `lt`, `idle`, `first`. See `Seed.Division.Labels.only`. -/
structure Passes (X : Finset ℕ) : Prop where
  nonempty : X.Nonempty
  lt : ∀ y ∈ X, y < 2 ^ (p.hb * 5)
  idle : ∀ y ∈ X, ∀ j < 3, (∀ e b, (ports (p.vert y))[j]? ≠ some (.inr e, b)) → fld p.hb y j = fld p.hb y 3
  first : ∀ y ∈ X, p.own y 0 % 2 ^ p.a = p.vert y
  step : ∀ y ∈ X, ∀ t < p.s, Step (2 ^ p.k) (2 ^ p.a) X p.own p.nb t y
  inside : ∀ y ∈ X, ∀ t ≤ p.s, ∃ y' ∈ X, p.vert y' = p.own y t % 2 ^ p.a
  last : ∀ y ∈ X, p.own y p.s < 2 ^ p.a
  one : ∀ y ∈ X, ∀ y' ∈ X, p.own y' p.s = p.own y p.s

end Par

/-- Conditions for division with fields including `deg`, `legs`, `nodup`, `paired`. See `Seed.Division.sparse`. -/
structure OnSurface {L E : Type} (ports : ℕ → List (Port (L ⊕ E))) (G : Finset ℕ) (ls : List L) (γ : ℕ) : Prop where
  deg : ∀ v ∈ G, (ports v).length ≤ 3
  legs : ∀ v ∈ G, ∀ l, (.inl l, false) ∉ ports v
  nodup : (allPorts (G.val.map ports)).Nodup
  paired : Paired (outerVertex ls ::ₘ G.val.map ports)
  handles : Handles γ (G.val.map ports)

/-- Predicate for division used in `Seed.Division.piecesClaim`, `Seed.Narrow.narrow`. -/
def PiecesClaim : Prop :=
  ∀ (L E : Type) (p : Par) (ports : ℕ → List (Port (L ⊕ E))) (G : Finset ℕ) (ls : List L) (γ : ℕ),
    OnSurface ports G ls γ → (∀ v ∈ G, v < 2 ^ p.a) → ∃ H₀ : Finset (Finset ℕ),
      (∀ H : Multiset (Finset ℕ), ((∀ X ∈ H, p.Passes ports X) ∧ (H.bind Finset.val).map p.vert = G.val ∧
        Paired (outerVertex ls ::ₘ (H.bind Finset.val).map (p.labelledPorts ports))) ↔ H = H₀.val) ∧
      (∀ X ∈ H₀, X.card ≤ p.Q ∧ ((∀ v ∈ G, ports v ≠ []) → Linked (X.val.map (p.labelledPorts ports)))) ∧
      2 ^ p.k * ∑ X ∈ H₀, (loose (X.val.map (p.labelledPorts ports))).card ≤ 2 * G.card + γ * p.Q + 2 ^ p.k * ls.length

end GaussianFoundations.Seed.Division
