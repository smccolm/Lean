-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.RibbonCutting.Glue
import GaussianModel.Foundations.PlanarCrossing.Machines

open Classical

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division

/-- `Nat.pair (Nat.pair a b) (Nat.pair c d)`, as used in `Seed.Narrow.quad_inj`, `Seed.Narrow.easy_quad`. -/
def quad (a b c d : ℕ) : ℕ := Nat.pair (Nat.pair a b) (Nat.pair c d)

@[simp] lemma quad_inj {a b c d a' b' c' d'} : quad a b c d = quad a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp [quad, and_assoc]

lemma pair_lt {a b m : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) : Nat.pair a b < 2 ^ (m * 2) :=
  (Nat.pair_lt_max_add_one_sq a b).trans_le (by rw [pow_mul]; gcongr; omega)

/-- Construction for words used in `Seed.Narrow.easy_side`, `Seed.Narrow.codeOf`. -/
def sideOf (h w k c : ℕ) : ℕ := if 2 ≤ c then c % 2 else if k < h ^ 3 ∨ (k - h ^ 3) % (2 * w) < w then 1 else 0

/-- Construction for words used in `Seed.Narrow.easy_word`, `Seed.Narrow.codeOf`. -/
def wordOf (h w i k c A : ℕ) : ℕ :=
  if 2 ≤ c then quad (2 * A + 2) i k 0 else if k < h ^ 3 then quad 0 i k c
  else if (k - h ^ 3) % (2 * w) < w then quad (2 * A + 1) i k c
  else quad (2 * A + 1) ((i + 2 ^ min ((k - h ^ 3) / (2 * w)) h) % 2 ^ h)
    (h ^ 3 + 2 * w * ((k - h ^ 3) / (2 * w)) + (2 * w - 1 - (k - h ^ 3) % (2 * w))) c

/-- `(c / 2, c % 2 = 1)`, as used in `Seed.Narrow.toPort_ofPort`, `Seed.Narrow.ofPort_toPort`. -/
def toPort (c : ℕ) : Port ℕ := (c / 2, c % 2 = 1)

/-- `2 * d.1 + d.2.toNat`, as used in `Seed.Narrow.toPort_ofPort`, `Seed.Narrow.ofPort_toPort`. -/
def ofPort (d : Port ℕ) : ℕ := 2 * d.1 + d.2.toNat

@[simp] lemma toPort_ofPort (d : Port ℕ) : toPort (ofPort d) = d := by
  obtain ⟨a, _ | _⟩ := d <;> simp [toPort, ofPort]; omega

@[simp] lemma ofPort_toPort (c : ℕ) : ofPort (toPort c) = c := by
  by_cases h : c % 2 = 1 <;> simp [toPort, ofPort, h] <;> omega

/-- Construction for words used in `Seed.Narrow.Framed.port`. -/
def codeOf (h w i k c own nb : ℕ) : ℕ :=
  2 * wordOf h w i k c (if sideOf h w k c = 1 then Nat.pair own nb else Nat.pair nb own) + sideOf h w k c

/-- Structure for words with fields `P`, `fits`, `n_le`, `h_pos`. See `Seed.Narrow.Framed.tame`. -/
structure Framed where
  /-- Field of `Framed` used by `Seed.Narrow.Framed.net_eq`, `Seed.Narrow.Framed.edge_le`. -/
  P : CountedTileSet
  /-- Parameters of `Framed` shared by the fields that follow. -/
  (h w n k : ℕ)
  fits : P.Fits (numLegs h w) h n
  n_le : n ≤ h
  h_pos : 1 ≤ h

namespace Framed

variable (F : Framed)

/-- Construction for words used in `Seed.Narrow.Framed.name_div`, `Seed.Narrow.Framed.raw`. -/
abbrev Tile := {t : F.P.Tile // ∀ k y s, (.inl (k, y), s) ∈ F.P.ports t → k < numLegs F.h F.w ∧ y < 2}

/-- `Fintype.card F.Tile`, as used in `Seed.Narrow.Framed.size_le`, `Seed.Narrow.Framed.size_le'`. -/
def size : ℕ := Fintype.card F.Tile

lemma size_le : F.size ≤ 2 ^ F.n := (Fintype.card_subtype_le _).trans F.fits.card

lemma size_le' : F.size ≤ 2 ^ F.h := F.size_le.trans (Nat.pow_le_pow_right two_pos F.n_le)

/-- `(Fintype.equivFin _).symm`, as used in `Seed.Narrow.Framed.name_div`, `Seed.Narrow.Framed.raw`. -/
def tile : Fin F.size ≃ F.Tile := (Fintype.equivFin _).symm

/-- `if h : i < F.size then F.P.ports (F.tile ⟨i, h⟩).1 else []`, as used in `Seed.Narrow.Framed.length_raw_le_three`, `Seed.Narrow.Framed.lt_numLegs_of_mem_raw`. -/
def raw (i : ℕ) : List (Port ((ℕ × ℕ) ⊕ F.P.Edge)) := if h : i < F.size then F.P.ports (F.tile ⟨i, h⟩).1 else []

/-- `if h : i < F.size then F.P.count (F.tile ⟨i, h⟩).1 else 0`, as used in `Seed.Narrow.Framed.count_name`, `Seed.Narrow.Framed.count_le`. -/
def count (i : ℕ) : Counter := if h : i < F.size then F.P.count (F.tile ⟨i, h⟩).1 else 0

lemma length_raw_le_three (i) : (F.raw i).length ≤ 3 := by unfold raw; split_ifs <;> simp [F.fits.deg]

lemma lt_numLegs_of_mem_raw {i k y s} (h : (.inl (k, y), s) ∈ F.raw i) : k < numLegs F.h F.w ∧ y < 2 := by
  unfold raw at h; split_ifs at h
  · exact (F.tile _).2 k y s h
  · simp at h

/-- Construction for words used in `Seed.Narrow.Framed.mem_words`, `Seed.Narrow.Framed.edge`. -/
def words : List ((ℕ × ℕ) ⊕ F.P.Edge) := (List.range F.size).flatMap fun i => (F.raw i).map Prod.fst

lemma mem_words {i d} (h : d ∈ F.raw i) : d.1 ∈ F.words := by
  refine List.mem_flatMap.2 ⟨i, ?_, List.mem_map_of_mem h⟩
  by_contra c; rw [List.mem_range] at c; simp [raw, c] at h

/-- `@List.idxOf _ instBEqOfDecidableEq (.inr e) F.words`, as used in `Seed.Narrow.Framed.edge_le`, `Seed.Narrow.Framed.code`. -/
def edge (e : F.P.Edge) : ℕ := @List.idxOf _ instBEqOfDecidableEq (.inr e) F.words

lemma edge_le (e) : F.edge e ≤ F.size * 3 := by
  let _ : BEq ((ℕ × ℕ) ⊕ F.P.Edge) := instBEqOfDecidableEq
  refine List.idxOf_le_length.trans ?_
  rw [words, List.length_flatMap]
  exact (List.sum_le_length_nsmul _ 3 (List.forall_mem_map.2 fun i _ => by simpa using F.length_raw_le_three i)).trans (by simp)

/-- Construction for words used in `Seed.Narrow.Framed.place_le`, `Seed.Narrow.Framed.sound_iff`. -/
def place (i j : ℕ) : ℕ := ((F.raw i)[j]?).elim 0 fun d => d.1.elim Prod.fst F.edge

/-- Construction for words used in `Seed.Narrow.Framed.place_le`, `Seed.Narrow.Framed.ports_ne_inr_iff_kind_lt`. -/
def kind (i j : ℕ) : ℕ := ((F.raw i)[j]?).elim 0 fun d => d.1.elim Prod.snd fun _ => 2 + d.2.toNat

lemma place_le (i j) : F.place i j ≤ numLegs F.h F.w + 2 ^ F.h * 3 ∧ F.kind i j < 4 := by
  unfold place kind
  rcases e : (F.raw i)[j]? with _ | ⟨⟨k, y⟩ | e', s⟩
  · simp
  · have := F.lt_numLegs_of_mem_raw (List.mem_of_getElem? e); simp; omega
  · have := F.edge_le e'; have := F.size_le'; have := s.toNat_le; simp; omega

/-- `(ℕ × ℕ × ℕ) ⊕ ℕ × F.P.Edge`, as used in `Seed.Narrow.Framed.tame`, `Seed.Narrow.Framed.net_eq`. -/
abbrev Edge := (ℕ × ℕ × ℕ) ⊕ ℕ × F.P.Edge

/-- `globalPorts F.h F.w (v % 2 ^ F.h) (F.raw (v / 2 ^ F.h))`, as used in `Seed.Narrow.Framed.ports_ne_inr_iff_kind_lt`, `Seed.Narrow.Framed.setup`. -/
def ports (v : ℕ) : List (Port ((ℕ × ℕ × ℕ) ⊕ F.Edge)) := globalPorts F.h F.w (v % 2 ^ F.h) (F.raw (v / 2 ^ F.h))

/-- `⟨F.k, F.h + F.h⟩`, as used in `Seed.Narrow.Framed.sound_iff`, `Seed.Narrow.Framed.Large.Q_le`. -/
def par : Par := ⟨F.k, F.h + F.h⟩

/-- Construction for words used in `Seed.Narrow.Framed.code_inj`, `Seed.Narrow.Framed.setup`. -/
def code : (ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ → ℕ
  | .inl (i, k, y) => quad 0 i k y
  | .inr (.inl (i, k, y), a, b) => quad (2 * Nat.pair a b + 1) i k y
  | .inr (.inr (i, e), a, b) => quad (2 * Nat.pair a b + 2) i (F.edge e) 0

/-- `{x | ∀ i e c, x = .inr (.inr (i, e), c) → .inr e ∈ F.words}`, as used in `Seed.Narrow.Framed.code_inj`, `Seed.Narrow.Framed.setup`. -/
def used : Set ((ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ) := {x | ∀ i e c, x = .inr (.inr (i, e), c) → .inr e ∈ F.words}

lemma code_inj : Set.InjOn F.code F.used := by
  rintro (⟨i, k, y⟩ | ⟨⟨i, k, y⟩ | ⟨i, e⟩, a, b⟩) hx (⟨i', k', y'⟩ | ⟨⟨i', k', y'⟩ | ⟨i', e'⟩, a', b'⟩) - h <;>
    simp only [code, quad_inj] at h <;> try omega
  · simp_all
  · simp_all
  · let _ : BEq ((ℕ × ℕ) ⊕ F.P.Edge) := instBEqOfDecidableEq
    have := (List.idxOf_inj (hx _ _ _ rfl)).1 h.2.2.1
    simp_all

/-- Construction for words used in `Seed.Narrow.Framed.tame`, `Seed.Narrow.Framed.net_eq`. -/
def setup : Setup (ℕ × ℕ × ℕ) F.Edge where
  p := F.par
  ports := F.ports
  ok v := v / 2 ^ F.h < F.size
  f := F.code
  g := Function.invFunOn F.code F.used
  inv y _ d hd := F.code_inj.leftInvOn_invFunOn fun i e c h => by
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hd
    obtain ⟨⟨⟨k, y⟩ | e', s⟩, hd, E⟩ := List.mem_map.1 (List.getElem_mem hj) <;> rw [← E] at h <;> clear E
    · dsimp only at h; split_ifs at h <;> simp at h
    · simp at h; exact h.1.2 ▸ F.mem_words hd
  inv_leg l := F.code_inj.leftInvOn_invFunOn (by simp [used])
  deg v := by simpa [ports, globalPorts] using F.length_raw_le_three _
  legs v l h := by
    obtain ⟨⟨⟨k, y⟩ | e', s⟩, -, h⟩ := List.mem_map.1 h
    · dsimp only at h; split_ifs at h <;> simp at h
    · simp at h
  lt v h := by simpa [par, pow_add, Nat.div_lt_iff_lt_mul] using h.trans_le F.size_le'

/-- `F.par.vert y / 2 ^ F.h`, as used in `Seed.Narrow.Framed.net_eq`, `Seed.Narrow.Framed.sound_iff`. -/
def idx (y : ℕ) : ℕ := F.par.vert y / 2 ^ F.h

/-- Construction for words used in `Seed.Narrow.Framed.net_eq`, `Seed.Narrow.Framed.Large.port_lt`. -/
def port (y j : ℕ) : ℕ :=
  codeOf F.h F.w (F.par.vert y % 2 ^ F.h) (F.place (F.idx y) j) (F.kind (F.idx y) j) (fld F.par.hb y 3) (fld F.par.hb y j)

lemma mod_min (i r h : ℕ) : (i + 2 ^ min r h) % 2 ^ h = (i + 2 ^ r) % 2 ^ h := by
  rcases le_total r h with c | c
  · rw [min_eq_left c]
  · obtain ⟨d, e⟩ := pow_dvd_pow 2 c; simp [c, e]

lemma net_eq (Y : Multiset ℕ) :
    F.setup.net Y = Y.map fun y => (List.range (F.raw (F.idx y)).length).map fun j => toPort (F.port y j) := by
  refine Multiset.map_congr rfl fun y _ =>
    List.ext_getElem (by simp [setup, Par.labelledPorts, ports, globalPorts, idx]) fun j _ hj => ?_
  rw [List.length_map, List.length_range] at hj
  have hd := List.getElem_mem hj
  simp only [List.getElem_map, List.getElem_range, port, place, kind, List.getElem?_eq_getElem hj, Option.elim]
  simp only [setup, Par.labelledPorts, ports, globalPorts, List.getElem_mapIdx, List.getElem_map, idx] at hd ⊢
  generalize (F.raw (F.par.vert y / 2 ^ F.h))[j]'hj = d at hd ⊢
  generalize F.par.vert y % 2 ^ F.h = i
  refine (toPort_ofPort _).symm.trans (congrArg toPort ?_)
  obtain ⟨⟨k, c⟩ | e, s⟩ := d
  · have := not_le.2 (F.lt_numLegs_of_mem_raw hd).2
    by_cases a : k < F.h ^ 3
    · simp [codeOf, wordOf, sideOf, ofPort, recode, code, this, a]
    by_cases b : (k - F.h ^ 3) % (2 * F.w) < F.w <;>
      simp [codeOf, wordOf, sideOf, ofPort, recode, code, this, a, b, mod_min]
  · cases s <;> simp [codeOf, wordOf, sideOf, ofPort, recode, code]

/-- `t.1 + 2 ^ F.h * F.tile.symm t.2`, as used in `Seed.Narrow.Framed.name_div`, `Seed.Narrow.Framed.name_mod`. -/
def name (t : F.P.Placed F.h F.w) : ℕ := t.1 + 2 ^ F.h * F.tile.symm t.2

lemma name_div (t) : F.name t / 2 ^ F.h = F.tile.symm t.2 := by
  rw [name, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt t.1.2, zero_add]

lemma name_mod (t) : F.name t % 2 ^ F.h = t.1 := by rw [name, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.1.2]

lemma name_inj : Function.Injective F.name := fun t u h =>
  Prod.ext (Fin.ext (by rw [← name_mod, h, name_mod]))
    (F.tile.symm.injective (Fin.ext (by rw [← name_div, h, name_div])))

lemma name_div_two_pow_lt_size (t) : F.name t / 2 ^ F.h < F.size := by rw [name_div]; exact Fin.is_lt _

lemma ports_name : F.setup.ports ∘ F.name = CountedTileSet.Placed.ports := by
  funext t; simp [setup, ports, name_div, name_mod, raw, CountedTileSet.Placed.ports]

lemma count_name (t) : F.count (F.name t / 2 ^ F.h) = F.P.count t.2.1 := by simp [count, name_div]

lemma name_bij (x) :
    Set.BijOn (Multiset.map F.name) (F.P.surfaces F.h F.w x) (F.setup.graphs (inputLegs F.h x)) := by
  refine ⟨fun R h => ⟨Multiset.forall_mem_map_iff.2 fun t _ => F.name_div_two_pow_lt_size t, ?_⟩,
    (Multiset.map_injective F.name_inj).injOn, ?_⟩
  · rwa [Multiset.map_map, ports_name]
  rintro G ⟨h, h'⟩
  obtain ⟨R, rfl⟩ : ∃ R : Multiset _, R.map F.name = G := by
    refine ⟨G.pmap (fun v hv => (⟨v % 2 ^ F.h, Nat.mod_lt _ (by positivity)⟩, F.tile ⟨_, hv⟩)) h, ?_⟩
    refine (Multiset.map_pmap ..).trans ?_
    simp [name, Nat.mod_add_div]
    exact (Multiset.pmap_eq_map _ id _ _).trans G.map_id
  rw [Multiset.map_map, ports_name] at h'
  exact ⟨R, h', rfl⟩

/-- Construction for words used in `Seed.Narrow.Framed.graphCounter_name`, `Seed.Narrow.Framed.card_le`. -/
def graphCounter (G : Multiset ℕ) : Counter := 2 ^ F.h • F.P.start + (G.map fun v => F.count (v / 2 ^ F.h)).sum

lemma graphCounter_name (R) : F.graphCounter (Multiset.map F.name R) = F.P.frameTotalCount R := by
  simp only [graphCounter, CountedTileSet.frameTotalCount, Multiset.map_map, Function.comp_def, count_name]

variable (hS : SurfaceClaim) (x : ℕ → ℕ)
include hS

lemma value_eq : F.P.value F.h F.w x = ∑ᶠ G ∈ F.setup.graphs (inputLegs F.h x), weight (F.graphCounter G) :=
  (hS _ _ _ _ x F.h_pos F.fits.good F.fits.tight).1.trans
    (finsum_mem_eq_of_bijOn _ (F.name_bij x) fun R _ => by rw [graphCounter_name])

lemma tame : F.setup.Tame (inputLegs F.h x) (2 ^ F.h * F.h) := by
  intro G hG
  obtain ⟨R, hR, rfl⟩ := (F.name_bij x).surjOn hG
  obtain ⟨a, b, c, -⟩ := (hS _ _ _ _ x F.h_pos F.fits.good F.fits.tight).2 R hR
  rw [Multiset.map_map, ports_name]
  refine ⟨a, b, fun G' hG' h => ?_⟩
  obtain ⟨R', hR', rfl⟩ : ∃ R' ≤ R, R'.map F.name = G' := by
    obtain ⟨l⟩ := R
    obtain ⟨l'⟩ := G'
    obtain ⟨u, hu, s⟩ := hG'
    obtain ⟨v, hv, rfl⟩ := List.sublist_map_iff.1 s
    exact ⟨v, hv.subperm, Quot.sound hu⟩
  rw [Multiset.map_map, ports_name] at h
  rw [c R' hR' h]; rfl

lemma card_le {V G} (hV : F.P.Size F.h F.w V) (hG : G ∈ F.setup.graphs (inputLegs F.h x)) (h : 0 ≤ F.graphCounter G) :
    G.card ≤ 2 ^ F.h * V := by
  obtain ⟨R, hR, rfl⟩ := (F.name_bij x).surjOn hG
  rw [graphCounter_name] at h
  rw [Multiset.card_map]
  exact ((hS _ _ _ _ x F.h_pos F.fits.good F.fits.tight).2 R hR).2.2.2 V hV h

end Framed

end GaussianFoundations.Seed.Narrow
