-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.RibbonCutting.System
import GaussianModel.Foundations.PlanarCrossing.Circuit.Part01

open Finset

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division Circ Framed

namespace Framed

variable (F : Framed) (X : Finset ℕ)

/-- `(F.raw (F.idx y)).length`, as used in `Seed.Narrow.Framed.loose_iff`, `Seed.Narrow.Framed.nodup_iff`. -/
def len (y : ℕ) : ℕ := (F.raw (F.idx y)).length

/-- `∃ y ∈ X, ∃ j < F.len y, F.port y j = c`, as used in `Seed.Narrow.Framed.mem_net`, `Seed.Narrow.Framed.loose_iff`. -/
def Shows (c : ℕ) : Prop := ∃ y ∈ X, ∃ j < F.len y, F.port y j = c

lemma mem_net (c : ℕ) : toPort c ∈ allPorts (F.setup.net X.val) ↔ F.Shows X c := by
  simp [net_eq, mem_allPorts, toPort_inj.eq_iff, Shows, len]

lemma loose_iff (D : Finset ℕ) : (∀ c, c ∈ D ↔ toPort c ∈ loose (F.setup.net X.val)) ↔
    (∀ c ∈ D, F.Shows X c ∧ ¬ F.Shows X (c + 1 - 2 * (c % 2))) ∧
      ∀ y ∈ X, ∀ j < F.len y, ¬ F.Shows X (F.port y j + 1 - 2 * (F.port y j % 2)) → ∃ c ∈ D, c = F.port y j := by
  have (c : ℕ) : mate (toPort c) = toPort (c + 1 - 2 * (c % 2)) := by simp [toPort]; grind
  simp only [mem_loose, this, mem_net, exists_eq_right]
  refine ⟨fun h => ⟨fun c => (h c).1, fun y hy j hj n => (h _).2 ⟨⟨y, hy, j, hj, rfl⟩, n⟩⟩, fun h c => ⟨h.1 c, ?_⟩⟩
  rintro ⟨⟨y, hy, j, hj, rfl⟩, n⟩; exact h.2 y hy j hj n

lemma nodup_iff : (allPorts (F.setup.net X.val)).Nodup ↔
    ∀ y ∈ X, ∀ j < F.len y, ∀ y' ∈ X, ∀ j' < F.len y', F.port y j = F.port y' j' → y = y' ∧ j = j' := by
  have : allPorts (F.setup.net X.val) = (X.sigma fun y => range (F.len y)).val.map fun p => toPort (F.port p.1 p.2) := by
    simp only [net_eq, allPorts, Multiset.bind_map, Finset.sigma, Multiset.sigma, Multiset.map_bind, Multiset.map_map]
    rfl
  rw [this, Multiset.nodup_map_iff_inj_on (Finset.nodup _)]
  simp only [mem_val, mem_sigma, mem_range, toPort_inj.eq_iff, Sigma.forall, Sigma.mk.inj_iff, heq_eq_eq]
  exact ⟨fun h y a j b y' a' j' b' => h y j ⟨a, b⟩ y' j' ⟨a', b'⟩, fun h y j a y' j' b => h y a.1 j a.2 y' b.1 j' b.2⟩

lemma ports_ne_inr_iff_kind_lt (y j : ℕ) : (∀ e b, (F.ports (F.par.vert y))[j]? ≠ some (.inr e, b)) ↔
    F.kind (F.idx y) j < 2 ∧ F.place (F.idx y) j < F.h ^ 3 := by
  simp only [ports, globalPorts, List.getElem?_map, kind, place, idx]
  rcases e : (F.raw (F.par.vert y / 2 ^ F.h))[j]? with _ | ⟨⟨k, c⟩ | e', s⟩
  · have := F.h_pos; simp; positivity
  · have := (F.lt_numLegs_of_mem_raw (List.mem_of_getElem? e)).2
    simp only [Option.map_some, Option.elim, Sum.elim_inl, this, true_and]
    split_ifs with a b
    · simp [a]
    all_goals exact iff_of_false (fun h => h _ _ rfl) a
  · exact iff_of_false (fun h => h _ _ rfl) (by simp; omega)

lemma sound_iff : F.setup.Sound X ↔ 0 < ∑ _y ∈ X, 1 ∧ ∑ _y ∈ X, 1 ≤ F.par.Q ∧ (allPorts (F.setup.net X.val)).Nodup ∧
    (∀ y ∈ X, F.idx y < F.size) ∧ (∀ y ∈ X, y < 2 ^ (F.par.hb * 5)) ∧
    (∀ y ∈ X, ∀ j < 3, F.kind (F.idx y) j < 2 ∧ F.place (F.idx y) j < F.h ^ 3 → fld F.par.hb y j = fld F.par.hb y 3) ∧
    (∀ y ∈ X, F.par.own y 0 % 2 ^ F.par.a = F.par.vert y) ∧
    (∀ y ∈ X, ∀ t < F.par.s, Step (2 ^ F.par.k) (2 ^ F.par.a) X F.par.own F.par.nb t y) ∧
    (∀ y ∈ X, ∀ t ≤ F.par.s, ∃ y' ∈ X, F.par.vert y' = F.par.own y t % 2 ^ F.par.a) ∧
    (∀ y ∈ X, F.par.own y F.par.s < 2 ^ F.par.a) ∧ ∀ y ∈ X, ∀ y' ∈ X, F.par.own y' F.par.s = F.par.own y F.par.s := by
  simp only [← ports_ne_inr_iff_kind_lt, ← card_eq_sum_ones, card_pos]
  exact ⟨fun ⟨⟨a, b, c, d, e, f, g, h⟩, i, j, k⟩ => ⟨a, i, k, j, b, c, d, e, f, g, h⟩,
    fun ⟨a, i, k, j, b, c, d, e, f, g, h⟩ => ⟨⟨a, b, c, d, e, f, g, h⟩, i, j, k⟩⟩

end Framed

lemma step_iff {g N X own nb s} : (∀ x ∈ X, ∀ t < s, Step g N X own nb t x) ↔ ∀ x ∈ X, ∀ t < s,
    own x t / N = mass g N X own nb t (own x t % N) ∧ ∃ y ∈ X, ∃ j < 4,
      Choice g N X own nb t x (if j < 3 then nb y j t else own x t) ∧
      own x (t + 1) % N = (if j < 3 then nb y j t else own x t) % N ∧ ∀ y' ∈ X, ∀ j' < 4,
        Choice g N X own nb t x (if j' < 3 then nb y' j' t else own x t) →
        (if j' < 3 then nb y' j' t else own x t) ≤ if j < 3 then nb y j t else own x t := by
  refine forall₂_congr fun x hx => forall₂_congr fun t _ => and_congr_right' ?_
  have key (B) (h : Choice g N X own nb t x B) : ∃ y ∈ X, ∃ j < 4, (if j < 3 then nb y j t else own x t) = B := by
    rcases h with rfl | h
    · exact ⟨x, hx, 3, by simp⟩
    by_contra! c
    rw [show pull N X own nb t (own x t % N) B = 0 from sum_eq_zero fun y hy => ite_eq_right_iff.2 fun _ =>
      sum_eq_zero fun j hj => by have := c y hy j; grind] at h
    simpa using sum_eq_zero_iff.1 (Nat.le_zero.1 h) x hx
  constructor
  · rintro ⟨B, a, b, c⟩
    obtain ⟨y, hy, j, hj, rfl⟩ := key B a
    exact ⟨y, hy, j, hj, a, b, fun _ _ _ _ => c _⟩
  · rintro ⟨y, -, j, -, a, b, c⟩
    refine ⟨_, a, b, fun B h => ?_⟩
    obtain ⟨y, hy, j, hj, rfl⟩ := key B h
    exact c y hy j hj h

/-- Structure for polynomial circuit with fields including `F`, `large`, `two_le`, `w_le`. See `Seed.Narrow.short_h`. -/
structure Poly (D : ℕ) where
  /-- Field of `Poly` used by `Seed.Narrow.fits`, `Seed.Narrow.Pick.F`. -/
  F : Framed
  large : F.Large
  two_le : 2 ≤ F.n
  w_le : F.w ≤ F.h ^ D
  Q_le : F.par.Q ≤ F.h ^ D

/-- Structure for polynomial circuit with fields `i`. See `Seed.Narrow.short_h`. -/
structure Pick {D : ℕ} (S : ℕ → Poly D) where
  /-- Field of `Pick` used by `Seed.Narrow.Pick.F`. -/
  i : ℕ

namespace Pick

variable {D : ℕ} {S : ℕ → Poly D} (p : Pick S)

/-- `(S p.i).F`, as used in `Seed.Narrow.Pick.w_le`, `Seed.Narrow.Pick.Q_le`. -/
def F : Framed := (S p.i).F
lemma large : p.F.Large := (S p.i).large
lemma two_le : 2 ≤ p.F.n := (S p.i).two_le
lemma w_le : p.F.w ≤ p.F.h ^ D := (S p.i).w_le
lemma Q_le : p.F.par.Q ≤ p.F.h ^ D := (S p.i).Q_le

end Pick

variable {Ω : Type} [Ctx Ω] {D : ℕ} {S : ℕ → Poly D} {P : Ω → Pick S} {a b c d q : Ω → ℕ}

lemma easy_fld (hc : Easy c) (ha : Easy a) (hb : Easy b) : Easy fun ω => fld (c ω) (a ω) (b ω) := by unfold fld; easy

lemma easy_pair (ha : Easy a) (hb : Easy b) : Easy fun ω => Nat.pair (a ω) (b ω) := by unfold Nat.pair; easy

lemma easy_quad (ha : Easy a) (hb : Easy b) (hc : Easy c) (hd : Easy d) :
    Easy fun ω => quad (a ω) (b ω) (c ω) (d ω) := easy_pair (easy_pair ha hb) (easy_pair hc hd)

lemma test_code (hc : Short c) (hq : Short q) (ha : Easy a) : Test fun ω => IsCode (c ω) (q ω) (a ω) := by
  unfold IsCode; easy [easy_fld]

variable (hP : IsPar (fun p : Pick S => p.F.h) (fun p : Pick S => p.F.n) P)
include hP

lemma short_h : Short fun ω => (P ω).F.h := hP.short_h
lemma short_w : Short fun ω => (P ω).F.w := hP.short (·.F.w) D Pick.w_le
lemma short_Q : Short fun ω => (P ω).F.par.Q := hP.short (·.F.par.Q) D Pick.Q_le
lemma short_k : Short fun ω => (P ω).F.par.k :=
  hP.short (·.F.k) 1 fun p => by have := p.large.k_le; simp; omega
lemma short_a : Short fun ω => (P ω).F.par.a := (short_h hP).add (short_h hP)
lemma short_s : Short fun ω => (P ω).F.par.s := by unfold Par.s; easy [short_k]
lemma short_d : Short fun ω => (P ω).F.par.d := by unfold Par.d; easy [short_k, short_a]
lemma short_heightParameter : Short fun ω => (P ω).F.par.hb := by unfold Par.hb; easy [short_s, short_d]

lemma easy_vert (ha : Easy a) : Easy fun ω => (P ω).F.par.vert (a ω) := easy_fld (short_heightParameter hP).easy ha (.const 4)

lemma easy_neighbour (ha : Easy a) (hb : Easy b) (hc : Easy c) : Easy fun ω => (P ω).F.par.nb (a ω) (b ω) (c ω) :=
  easy_fld (short_d hP).easy (easy_fld (short_heightParameter hP).easy ha hb) hc

lemma easy_par_own (ha : Easy a) (hb : Easy b) : Easy fun ω => (P ω).F.par.own (a ω) (b ω) := easy_neighbour hP ha (.const 3) hb

lemma easy_idx (ha : Easy a) : Easy fun ω => (P ω).F.idx (a ω) := by unfold idx; easy [easy_vert, short_h]

lemma easy_size : Easy fun ω => (P ω).F.size := hP.easy (·.F.size) 1 fun p => by simpa using p.F.size_le'

lemma easy_table (T : Framed → ℕ → ℕ → ℕ) (h1 : ∀ F : Framed, F.Large → ∀ i j, T F i j ≤ 2 ^ F.h * 4)
    (h0 : ∀ (F : Framed) i j, (F.raw i).length ≤ j → T F i j = 0) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => T (P ω).F (a ω) (b ω) := by
  refine hP.table (fun p => T p.F) 2 (fun p i j => (h1 _ p.large i j).trans ?_) (fun p i j h => ?_) ha hb <;>
    have := p.large.sq_le
  · exact (pow_add 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos (by omega))
  · have h := not_le.1 (mt (h0 _ i j) h)
    refine ⟨lt_of_lt_of_le ?_ p.F.size_le, by have := p.F.length_raw_le_three i; omega⟩
    by_contra c; simp [raw, c] at h

lemma easy_place (ha : Easy a) (hb : Easy b) : Easy fun ω => (P ω).F.place (a ω) (b ω) :=
  easy_table hP place (fun F H i j => by have := F.place_le i j; have := H.legs; omega)
    (fun F i j h => by simp [place, h]) ha hb

lemma easy_kind (ha : Easy a) (hb : Easy b) : Easy fun ω => (P ω).F.kind (a ω) (b ω) :=
  easy_table hP kind (fun F H i j => by have := F.place_le i j; have := F.h.two_pow_pos; omega)
    (fun F i j h => by simp [kind, h]) ha hb

lemma short_len (ha : Easy a) : Short fun ω => (P ω).F.len (a ω) := by
  have : Easy fun ω => (P ω).F.len (a ω) := easy_table hP (fun F i j => (F.raw i).length - j)
    (fun F H i j => by have := F.length_raw_le_three i; have := F.h.two_pow_pos; omega) (fun F i j h => by omega)
    (easy_idx hP ha) (.const 0)
  have : Short fun ω => min ((P ω).F.len (a ω)) 3 := by easy
  simpa [len, length_raw_le_three] using this

lemma easy_side (ha : Easy a) (hb : Easy b) : Easy fun ω => sideOf (P ω).F.h (P ω).F.w (a ω) (b ω) := by
  unfold sideOf; easy [short_h, short_w]

lemma easy_word (ha : Easy a) (hb : Easy b) (hc : Easy c) (hd : Easy d) :
    Easy fun ω => wordOf (P ω).F.h (P ω).F.w (a ω) (b ω) (c ω) (d ω) := by
  unfold wordOf; easy [short_h, short_w, easy_quad]

lemma easy_port (ha : Easy a) (hb : Easy b) : Easy fun ω => (P ω).F.port (a ω) (b ω) := by
  unfold port codeOf
  easy [short_h, short_heightParameter, easy_word, easy_side, easy_place, easy_kind, easy_idx, easy_vert, easy_pair, easy_fld]

lemma easy_half (ha : Easy a) (hb : Easy b) : Easy fun ω => (P ω).F.half (a ω) (b ω) := by
  unfold half; easy [easy_fld, short_h, short_Q]

end GaussianFoundations.Seed.Narrow
