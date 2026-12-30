-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.PlaneGraphs

open Classical Filter

noncomputable section

namespace GaussianFoundations.Seed

/-- Circuit in the construction of machines. See `Seed.Circ.circuit_plane`. -/
inductive Circuit {Ω : Type} (n : ℕ) (inputs : Set (Ω → Bool)) : List (Ω → Bool) → Prop
  | nil : Circuit n inputs []
  | input {f : Ω → Bool} {l : List (Ω → Bool)} : f ∈ inputs → Circuit n inputs l → Circuit n inputs (f :: l)
  | gate {f : Ω → Bool} {l : List (Ω → Bool)} (args : List (Ω → Bool)) : args ⊆ l → args.length ≤ n →
      (∀ ω ω', (∀ g ∈ args, g ω = g ω') → f ω = f ω') → Circuit n inputs l → Circuit n inputs (f :: l)

/-- Predicate for machines used in `Seed.Pack.easy_load`, `Seed.Round.fast_mono`. -/
def Fast (h n K : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ L, h ≤ L → 2 ≤ L → (∀ v : Fin 3 → Fin (2 ^ L), f (v 0) (v 1) (v 2) < 2 ^ L ^ K) ∧
    ∀ j, ∃ l, Circuit n {g | ∃ i k, g = fun v : Fin 3 → Fin (2 ^ L) => (v i : ℕ).testBit k} l ∧ l.length ≤ L ^ K ∧
      (fun v : Fin 3 → Fin (2 ^ L) => (f (v 0) (v 1) (v 2)).testBit j) ∈ l

/-- Structure for machines with fields `len`, `sign`, `share`. See `Seed.Post.toGuess`. -/
structure Guess where
  /-- Field of `Guess` used by `Seed.Circ.sum_accepts`, `Seed.Circ.sum_nodeWeight`. -/
  len : ℕ
  /-- Field of `Guess` used by `Seed.Guess.wt`, `Seed.Circ.parity`. -/
  sign : ℕ → ℕ
  /-- Field of `Guess` used by `Seed.Circ.sum_accepts`, `Seed.Guess.wt`. -/
  share : ℕ → ℕ

/-- `(-1) ^ M.sign a * 2⁻¹ ^ M.share a`, as used in `Seed.Circ.sum_settings`, `Seed.Post.value`. -/
def Guess.wt (M : Guess) (a : ℕ) : ℝ := (-1) ^ M.sign a * 2⁻¹ ^ M.share a

/-- Conditions for machines with fields `len_le`, `share_le`, `sign`, `share`. -/
structure Guess.Fits (M : Guess) (h n K : ℕ) : Prop where
  len_le : M.len ≤ h ^ K
  share_le : ∀ a, M.share a ≤ h ^ K
  sign : Fast h n K fun a _ _ => M.sign a
  share : Fast h n K fun a _ _ => M.share a

/-- Structure for machines with fields `ok`. See `Seed.Circ.sum_accepts`. -/
structure Machine extends Guess where
  /-- Field of `Machine` used by `Seed.Sorting.easy_machine_ok`, `Seed.Circ.sum_settings`. -/
  ok : ℕ → ℕ → ℕ → Bool

/-- Construction for machines used in `Seed.Sorting.value_deliver`, `Seed.Circ.sum_nodeWeight`. -/
def Machine.value (M : Machine) (h w : ℕ) (x : ℕ → ℕ) : ℝ :=
  ∑ a : Fin (2 ^ h) → Fin (2 ^ M.len),
    if ∀ i : Fin (2 ^ h), M.ok (input h x i) (a i) (∑ r ∈ Finset.range h, (a (neighbour i r) : ℕ) % 2 ^ w * 2 ^ (w * r))
    then ∏ i, M.wt (a i) else 0

/-- Conditions for machines with fields `guess`, `ok`. See `Seed.Sorting.Par.eventually_fits`. -/
structure Machine.Fits (M : Machine) (h n K : ℕ) : Prop where
  guess : M.toGuess.Fits h n K
  ok : Fast h n K fun u a z => (M.ok u a z).toNat

/-- Structure for machines with fields `ok`, `send`, `recv`. See `Seed.Sorting.value_deliver`. -/
structure Post extends Guess where
  /-- Field of `Post` used by `Seed.Sorting.valid_iff_sorting`, `Seed.Post.value`. -/
  ok : ℕ → ℕ → Bool
  /-- Field of `Post` used by `Seed.Sorting.value_deliver`, `Seed.Sorting.valid_iff_sorting`. -/
  send : ℕ → ℕ → ℕ → ℕ
  /-- Field of `Post` used by `Seed.Sorting.value_deliver`, `Seed.Sorting.valid_iff_sorting`. -/
  recv : ℕ → ℕ → ℕ → ℕ

/-- Construction for machines used in `Seed.Sorting.value_deliver`, `Seed.Pack.Setup.value_routingSystem`. -/
def Post.value (M : Post) (h V : ℕ) (x : ℕ → ℕ) : ℝ :=
  ∑ a : Fin (2 ^ h) → Fin (2 ^ M.len),
    if (∀ i : Fin (2 ^ h), M.ok (input h x i) (a i)) ∧
      ∑ i : Fin (2 ^ h), ∑ j ∈ Finset.range V, ({M.send (input h x i) (a i) j} : Multiset ℕ) =
      ∑ i : Fin (2 ^ h), ∑ j ∈ Finset.range V, {M.recv (input h x i) (a i) j}
    then ∏ i, M.wt (a i) else 0

/-- Conditions for machines with fields including `guess`, `ok`, `send`, `recv`. See `Seed.Pack.routingSystem_fits`. -/
structure Post.Fits (M : Post) (h n K : ℕ) : Prop where
  guess : M.toGuess.Fits h n K
  ok : Fast h n K fun u a _ => (M.ok u a).toNat
  send : Fast h n K M.send
  recv : Fast h n K M.recv
  send_lt : ∀ u a j, M.send u a j < 2 ^ h ^ 6
  recv_lt : ∀ u a j, M.recv u a j < 2 ^ h ^ 6

/-- Structure for machines with fields including `deg`, `word`, `side`, `plus`. See `Seed.Pack.easy_emit`. -/
structure Report where
  /-- Field of `Report` used by `Seed.Narrow.Framed.deg_eq`, `Seed.Narrow.Framed.Large.deg_le`. -/
  deg : ℕ → ℕ
  /-- Field of `Report` used by `Seed.Report.ports`, `Seed.Pack.emit`. -/
  word : ℕ → ℕ → ℕ
  /-- Field of `Report` used by `Seed.Report.ports`, `Seed.Pack.emit`. -/
  side : ℕ → ℕ → Bool
  /-- Field of `Report` used by `Seed.Pack.Setup.plus_lt`, `Seed.Report.count`. -/
  plus : ℕ → ℕ → ℕ
  /-- Field of `Report` used by `Seed.Pack.Setup.minus_lt`, `Seed.Report.count`. -/
  minus : ℕ → ℕ → ℕ

/-- Construction for machines used in `Seed.Universal.node_ports`, `Seed.Universal.system_item_ports`. -/
def Report.ports (R : Report) (a : ℕ) : List (Port ℕ) := (List.range (R.deg a)).map fun j => (R.word a j, R.side a j)

/-- Construction for machines used in `Seed.Universal.system_item_count`, `Seed.System.systemCounterSum`. -/
def Report.count (R : Report) (h a : ℕ) : Counter := fun j => if j < h then R.plus a j - R.minus a j else 0

/-- Conditions for machines with fields including `deg`, `word`, `side`, `plus`. See `Seed.Pack.easy_emit`. -/
structure Report.Fits (R : Report) (h n K V : ℕ) (dom : ℕ → Prop) : Prop where
  deg : Fast h n K fun a _ _ => R.deg a
  word : Fast h n K fun a j _ => R.word a j
  side : Fast h n K fun a j _ => (R.side a j).toNat
  plus : Fast h n K fun a j _ => R.plus a j
  minus : Fast h n K fun a j _ => R.minus a j
  deg_le : ∀ a, dom a → R.deg a ≤ V
  word_lt : ∀ a, dom a → ∀ j < R.deg a, R.word a j < 2 ^ h ^ 4
  count_lt : ∀ a, dom a → ∀ j < h, R.plus a j < 2 ^ h ^ 2 ∧ R.minus a j < 2 ^ h ^ 2

/-- Structure for machines with fields `valid`, `key`, `item`, `node`. See `Seed.Pack.bag_slot`. -/
structure System where
  /-- Field of `System` used by `Seed.Pack.test_valid`, `Seed.Pack.Packed.valid`. -/
  valid : ℕ → Bool
  /-- Field of `System` used by `Seed.Pack.easy_key`, `Seed.Pack.Packed.key_lt`. -/
  key : ℕ → ℕ
  /-- Field of `System` used by `Seed.Pack.easy_emit_item`, `Seed.Pack.items_place_eq`. -/
  item : Report
  /-- Field of `System` used by `Seed.Pack.easy_node`, `Seed.Universal.node_ports`. -/
  node : Report

/-- Conditions for machines with fields including `valid`, `key`, `item`, `node`. See `Seed.Narrow.fits`. -/
structure System.Fits (S : System) (h n K V : ℕ) : Prop where
  valid : Fast h n K fun a _ _ => (S.valid a).toNat
  key : Fast h n K fun a _ _ => S.key a
  item : S.item.Fits h n K V fun a => S.valid a
  node : S.node.Fits h n K V fun u => u < 2 ^ h ^ 3
  valid_lt : ∀ a, S.valid a → a < 2 ^ h ^ K ∧ S.key a < 2 ^ h ^ 4

/-- Construction for machines used in `Seed.Pack.Setup.diff_eq`, `Seed.Pack.Setup.tally_eq`. -/
def System.systemCounterSum (S : System) (h : ℕ) (x : ℕ → ℕ) (R : Finset ℕ) : Counter :=
  ∑ i ∈ Finset.range (2 ^ h), S.node.count h (input h x i) + ∑ a ∈ R, S.item.count h a

/-- Construction for machines used in `Seed.Pack.Setup.card_runs`, `Seed.Pack.Setup.runs_finite`. -/
def System.runs (S : System) (h : ℕ) (x : ℕ → ℕ) : Set (Finset ℕ) :=
  {R | (∀ a ∈ R, S.valid a) ∧ 0 ≤ S.systemCounterSum h x R ∧
    Paired (((Multiset.range (2 ^ h)).map fun i => S.node.ports (input h x i)) + R.val.map S.item.ports)}

/-- `∑ᶠ R ∈ S.runs h x, weight (S.systemCounterSum h x R)`, as used in `Seed.Universal.Uses.value_eq`, `Seed.Narrow.Framed.Large.value_eq`. -/
def System.value (S : System) (h : ℕ) (x : ℕ → ℕ) : ℝ := ∑ᶠ R ∈ S.runs h x, weight (S.systemCounterSum h x R)

/-- Predicate for machines used in `Seed.Pack.Setup.canon_lt`, `Seed.Pack.Setup.card_runs`. -/
def System.Small (S : System) (h V : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ R ∈ S.runs h x, Set.InjOn S.key R ∧ ∑ a ∈ R, (S.item.deg a + 1) ≤ 2 ^ h * V

/-- Predicate for machines used in `Seed.Round.claim_of`, `Seed.Circ.machineClaim`. -/
def MachineClaim : Prop :=
  ∀ K : ℕ, ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n w w' : ℕ) (M : Machine) (half : Bool), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h →
    w < w' → w' ≤ h ^ K → M.Fits h n K →
    ∃ P : CountedTileSet, P.Fits (numLegs h w') (K' * t) (K' * n) ∧ ∀ x, P.value h w' x = M.value h w x + half.toNat / 2

/-- Predicate for machines used in `Seed.sortClaim`, `Seed.Round.claim_of`. -/
def SortClaim : Prop :=
  ∀ K : ℕ, ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n B : ℕ) (M : Post), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h → B ≤ K →
    M.Fits h n K → ∃ M' : Machine, M'.Fits h n K' ∧ ∀ x, M'.value h (h ^ (B + 10)) x = M.value h (h ^ B) x

/-- Predicate for machines used in `Seed.packClaim`, `Seed.Round.claim_of`. -/
def PackClaim : Prop :=
  ∀ K : ℕ, ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n B : ℕ) (S : System), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h → B ≤ K →
    S.Fits h n K (h ^ B) → ∃ M : Post, M.Fits h n K' ∧
      ∀ x, S.Small h (h ^ B) x → Agree (1 / 10) (M.value h (h ^ (B + 1)) x) (S.value h x)

/-- Construction for machines used in `Seed.Surface.globalPorts_eq`, `Seed.CountedTileSet.Placed.ports`. -/
def globalPorts {E : Type} (h w i : ℕ) (v : List (Port ((ℕ × ℕ) ⊕ E))) :
    List (Port ((ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × E))) :=
  v.map fun d => match d.1 with
    | .inr e => (.inr (.inr (i, e)), d.2)
    | .inl (k, y) =>
      if k < h ^ 3 then (.inl (i, k, y), true) else
        let r := (k - h ^ 3) / (2 * w)
        let p := (k - h ^ 3) % (2 * w)
        if p < w then (.inr (.inl (i, k, y)), true)
        else (.inr (.inl ((i + 2 ^ r) % 2 ^ h, h ^ 3 + 2 * w * r + (2 * w - 1 - p), y)), false)

/-- Construction for machines used in `Seed.Surface.handles`, `Seed.Universal.dom_gp`. -/
def CountedTileSet.Placed (P : CountedTileSet) (h w : ℕ) : Type :=
  Fin (2 ^ h) × {t : P.Tile // ∀ k y s, (.inl (k, y), s) ∈ P.ports t → k < numLegs h w ∧ y < 2}

instance (P : CountedTileSet) (h w : ℕ) : Fintype (P.Placed h w) := inferInstanceAs (Fintype (_ × _))

/-- `globalPorts h w t.1 (P.ports t.2.1)`, as used in `Seed.Narrow.Framed.ports_name`, `Seed.Surface.handles`. -/
def CountedTileSet.Placed.ports {P : CountedTileSet} {h w : ℕ} (t : P.Placed h w) := globalPorts h w t.1 (P.ports t.2.1)

/-- Construction for machines used in `Seed.Surface.mem_inputLegs`, `Seed.Surface.count_inputLegs`. -/
def inputLegs (h : ℕ) (x : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (2 ^ h)).flatMap fun i => (List.range (h ^ 3)).map fun k => (i, k, ((input h x i).testBit k).toNat)

/-- Construction for machines used in `Seed.Surface.mem_surfaces`, `Seed.Surface.value_eq`. -/
def CountedTileSet.surfaces (P : CountedTileSet) (h w : ℕ) (x : ℕ → ℕ) : Set (Multiset (P.Placed h w)) :=
  {R | Paired (outerVertex (inputLegs h x) ::ₘ R.map CountedTileSet.Placed.ports)}

/-- Construction for machines used in `Seed.Surface.value_eq`, `Seed.Surface.sum_tally`. -/
def CountedTileSet.frameTotalCount (P : CountedTileSet) {h w : ℕ} (R : Multiset (P.Placed h w)) : Counter :=
  2 ^ h • P.start + (R.map fun t => P.count t.2.1).sum

/-- Predicate for machines used in `Seed.surfaceClaim`, `Seed.Narrow.narrow`. -/
def SurfaceClaim : Prop :=
  ∀ (P : CountedTileSet) (h w M : ℕ) (x : ℕ → ℕ), 1 ≤ h → (∀ y, P.Good (legWords (numLegs h w) y) M) →
    P.Tight Prod.fst (numLegs h w) → P.value h w x = ∑ᶠ R ∈ P.surfaces h w x, weight (P.frameTotalCount R) ∧
    ∀ R ∈ P.surfaces h w x, (allPorts (R.map CountedTileSet.Placed.ports)).Nodup ∧
      Handles (2 ^ h * h) (R.map CountedTileSet.Placed.ports) ∧ (∀ R' ≤ R, Paired (R'.map CountedTileSet.Placed.ports) → R' = 0) ∧
      ∀ V, P.Size h w V → 0 ≤ P.frameTotalCount R → R.card ≤ 2 ^ h * V

/-- Predicate for machines used in `Seed.Round.claim_of`, `Seed.universalClaim`. -/
def UniversalClaim : Prop :=
  ∃ C : ℕ, ∀ B : ℕ, ∃ K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ h w : ℕ, h = 16 ^ t → w ≤ h ^ B →
    ∃ S : System, S.Fits h (2 ^ t) K (h ^ (B + C)) ∧ ∀ P : CountedTileSet, P.Fits (numLegs h w) h h → P.Size h w (h ^ B) →
      ∃ x, S.Small h (h ^ (B + C)) x ∧ S.value h x = P.value h w x

/-- Predicate for machines used in `Seed.Narrow.narrow`, `Seed.Round.claim_of`. -/
def NarrowClaim : Prop :=
  ∀ C : ℕ, ∃ B K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n w : ℕ) (P : CountedTileSet), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h → w ≤ h ^ (B + C) →
    P.Fits (numLegs h w) h n → P.Size h w (h ^ (B + C)) →
    ∃ S : System, S.Fits h n K (h ^ B) ∧ ∀ x, S.Small h (h ^ B) x ∧ S.value h x = P.value h w x

end GaussianFoundations.Seed
