-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Machines

open Classical

noncomputable section

namespace GaussianFoundations.Seed.Surface

variable {W L E : Type}

lemma paired_iff [DecidableEq W] {G : Net W} :
    Paired G ↔ ∀ d, (allPorts G).count (mate d) = (allPorts G).count d := by
  rw [Paired, Multiset.ext]
  refine forall_congr' fun d => ?_
  rw [← Multiset.count_map_eq_count' mate _ mate_injective (mate d), mate_mate]

lemma paired_of_mem [DecidableEq W] {G : Net W}
    (H : ∀ d ∈ allPorts G, (allPorts G).count (mate d) = (allPorts G).count d) : Paired G := by
  refine paired_iff.2 fun d => ?_
  by_cases h : d ∈ allPorts G
  · exact H d h
  by_cases h' : mate d ∈ allPorts G
  · simpa using (H _ h').symm
  · rw [Multiset.count_eq_zero_of_notMem h, Multiset.count_eq_zero_of_notMem h']

section rim

variable [DecidableEq L] [DecidableEq E] (ls : List L) (G : Net (L ⊕ E))

lemma count_inr_allPorts_rim_cons (e s) :
    (allPorts (outerVertex ls ::ₘ G)).count (.inr e, s) = (allPorts G).count (.inr e, s) := by
  rw [allPorts_cons, Multiset.count_add, Multiset.count_eq_zero_of_notMem (by simp [outerVertex]), zero_add]

lemma count_true_allPorts_rim_cons (e) : (allPorts (outerVertex ls ::ₘ G)).count (e, true) = (allPorts G).count (e, true) := by
  rw [allPorts_cons, Multiset.count_add, Multiset.count_eq_zero_of_notMem (by simp [outerVertex]), zero_add]

variable {G}

lemma count_false_allPorts_rim_cons (hG : ∀ l, (.inl l, false) ∉ allPorts G) (l) :
    (allPorts (outerVertex ls ::ₘ G)).count (.inl l, false) = (ls : Multiset L).count l := by
  rw [allPorts_cons, Multiset.count_add, Multiset.count_eq_zero_of_notMem (hG l), add_zero, outerVertex,
    ← Multiset.map_coe, Multiset.coe_reverse]
  exact Multiset.count_map_eq_count' (fun l : L => ((.inl l, false) : Port (L ⊕ E))) _ (fun _ _ h => by simpa using h) l

lemma paired_rim_cons_counts (hG : ∀ l, (.inl l, false) ∉ allPorts G) : Paired (outerVertex ls ::ₘ G) ↔
    (∀ l, (allPorts G).count (.inl l, true) = (ls : Multiset L).count l) ∧
      ∀ e, (allPorts G).count (.inr e, true) = (allPorts G).count (.inr e, false) := by
  simp only [paired_iff, Prod.forall, Sum.forall, Bool.forall_bool, mate_mk, Bool.not_false, Bool.not_true,
    count_inr_allPorts_rim_cons, count_true_allPorts_rim_cons, count_false_allPorts_rim_cons ls hG]
  exact and_congr (forall_congr' fun _ => by omega) (forall_congr' fun _ => by omega)

end rim

lemma box_legs (S : Box L) (R : Multiset S.Tile) (l) : (.inl l, false) ∉ allPorts (R.map S.ports) := by
  simp [mem_allPorts, S.legs]

lemma mem_legWords {b z k y} : (k, y) ∈ legWords b z ↔ k < b ∧ (z k).toNat = y := by simp [legWords]

lemma count_legWords (b z k y) :
    (legWords b z : Multiset (ℕ × ℕ)).count (k, y) = if k < b ∧ (z k).toNat = y then 1 else 0 := by
  have : (legWords b z).Nodup := List.nodup_range.map fun _ _ h => congrArg Prod.fst h
  rw [Multiset.count_eq_of_nodup (Multiset.coe_nodup.2 this)]
  simp only [Multiset.mem_coe, mem_legWords]

lemma mem_inputLegs {h x i k y} :
    (i, k, y) ∈ inputLegs h x ↔ i < 2 ^ h ∧ k < h ^ 3 ∧ ((input h x i).testBit k).toNat = y := by
  simp [inputLegs]

lemma nodup_inputLegs (h x) : (inputLegs h x).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_range.map fun _ _ h => congrArg (·.2.1) h,
    List.nodup_range.imp fun {i j} hij => ?_⟩
  simp only [Function.onFun, List.Disjoint, List.mem_map]
  rintro _ ⟨_, -, rfl⟩ ⟨_, -, h⟩
  exact hij (congrArg Prod.fst h).symm

/-- Construction for filling incidence used in `Seed.Surface.gp_inj`, `Seed.Surface.count_gp`. -/
def gp (h w i : ℕ) (d : Port ((ℕ × ℕ) ⊕ E)) : Port ((ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × E)) :=
  (globalPorts h w i [d]).head (by simp [globalPorts])

lemma globalPorts_eq (h w i : ℕ) (v : List (Port ((ℕ × ℕ) ⊕ E))) : globalPorts h w i v = v.map (gp h w i) := rfl

/-- `h ^ 3 + 2 * w * r + p`, as used in `Seed.Surface.pos_lt`, `Seed.Surface.pos_div`. -/
def pos (h w r p : ℕ) : ℕ := h ^ 3 + 2 * w * r + p

variable {h w r p k : ℕ}

lemma pos_not_lt : ¬ pos h w r p < h ^ 3 := by unfold pos; omega

lemma pos_div (hp : p < 2 * w) : (pos h w r p - h ^ 3) / (2 * w) = r := by
  rw [pos, add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, add_zero]

lemma pos_mod (hp : p < 2 * w) : (pos h w r p - h ^ 3) % (2 * w) = p := by
  rw [pos, add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

lemma pos_inj {r' p'} (hp : p < 2 * w) (hp' : p' < 2 * w) (e : pos h w r p = pos h w r' p') : r = r' ∧ p = p' :=
  ⟨by rw [← pos_div (h := h) (r := r) hp, e, pos_div hp'], by rw [← pos_mod (h := h) (r := r) hp, e, pos_mod hp']⟩

lemma pos_lt (hr : r < h) (hp : p < 2 * w) : pos h w r p < numLegs h w := by
  unfold pos numLegs; nlinarith [Nat.mul_le_mul_left (2 * w) (Nat.succ_le_of_lt hr)]

lemma lt_numLegs (hk : k < h ^ 3) : k < numLegs h w := by unfold numLegs; omega

lemma place_cases (hk : k < numLegs h w) :
    k < h ^ 3 ∨ ∃ r < h, ∃ p < w, k = pos h w r p ∨ k = pos h w r (2 * w - 1 - p) := by
  refine (lt_or_ge k (h ^ 3)).imp_right fun h3 => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h3
  have hn : n < 2 * w * h := by unfold numLegs at hk; linarith
  have hw : 0 < 2 * w := Nat.pos_of_mul_pos_right (by omega : 0 < 2 * w * h)
  have := Nat.mod_lt n hw
  have := Nat.div_add_mod n (2 * w)
  refine ⟨n / (2 * w), Nat.div_lt_of_lt_mul hn, ?_⟩
  unfold pos
  by_cases hp : n % (2 * w) < w
  · exact ⟨_, hp, .inl (by omega)⟩
  · exact ⟨2 * w - 1 - n % (2 * w), by omega, .inr (by omega)⟩

@[simp] lemma gp_inr_eq (i) (e : E) (s) : gp h w i (.inr e, s) = (.inr (.inr (i, e)), s) := rfl

lemma gp_input_leg (hk : k < h ^ 3) (i y s) : gp (E := E) h w i (.inl (k, y), s) = (.inl (i, k, y), true) := by
  simp [gp, globalPorts, hk]

lemma gp_same_node (hp : p < w) (i y s) :
    gp (E := E) h w i (.inl (pos h w r p, y), s) = (.inr (.inl (i, pos h w r p, y)), true) := by
  simp [gp, globalPorts, pos_not_lt, pos_mod (by omega : p < 2 * w), hp]

lemma gp_other_node (hp : p < w) (i : Fin (2 ^ h)) (y s) : gp (E := E) h w i (.inl (pos h w r (2 * w - 1 - p), y), s) =
    (.inr (.inl (neighbour i r, pos h w r p, y)), false) := by
  have a : 2 * w - 1 - p < 2 * w := by omega
  have b : ¬ 2 * w - 1 - p < w := by omega
  simp [gp, globalPorts, pos_not_lt, pos_mod a, pos_div a, b, neighbour]
  unfold pos; omega

lemma nodeBits_input (hk : k < h ^ 3) (x) (y : Setting h w) (i) : nodeBits x y i k = (input h x i).testBit k := by
  simp [nodeBits, hk]

lemma nodeBits_pos_eq_setting (hr : r < h) (hp : p < w) (x) (y : Setting h w) (i) :
    nodeBits x y i (pos h w r p) = y i ⟨r, hr⟩ ⟨p, hp⟩ := by
  have a : p < 2 * w := by omega
  simp [nodeBits, pos_not_lt, pos_mod a, pos_div a, hr, hp]

lemma nodeBits_other (hr : r < h) (hp : p < w) (x) (y : Setting h w) (i) :
    nodeBits x y i (pos h w r (2 * w - 1 - p)) = y (neighbour i r) ⟨r, hr⟩ ⟨p, hp⟩ := by
  have a : 2 * w - 1 - p < 2 * w := by omega
  have b : ¬ 2 * w - 1 - p < w := by omega
  have c : 2 * w - 1 - (2 * w - 1 - p) = p := by omega
  simp [nodeBits, pos_not_lt, pos_mod a, pos_div a, hr, hp, b, c]

lemma neighbour_bijective (r : ℕ) : Function.Bijective fun i : Fin (2 ^ h) => neighbour i r :=
  Finite.injective_iff_bijective.1 fun i j e =>
    Fin.ext ((Nat.ModEq.add_right_cancel' (2 ^ r) (congrArg Fin.val e)).eq_of_lt_of_lt i.2 j.2)

/-- Ok in the construction of filling incidence. See `Seed.Surface.gp_inj`. -/
inductive Ok (h w : ℕ) : Port ((ℕ × ℕ) ⊕ E) → Prop
  | inner (e s) : Ok h w (.inr e, s)
  | input (k y) : k < h ^ 3 → Ok h w (.inl (k, y), true)
  | own (r p y) : r < h → p < w → Ok h w (.inl (pos h w r p, y), true)
  | other (r p y) : r < h → p < w → Ok h w (.inl (pos h w r (2 * w - 1 - p), y), true)

lemma gp_inj {i j : Fin (2 ^ h)} {d d' : Port ((ℕ × ℕ) ⊕ E)} (hd : Ok h w d) (hd' : Ok h w d')
    (e : gp h w i d = gp h w j d') : i = j ∧ d = d' := by
  rcases hd with _ | ⟨k, y, hk⟩ | ⟨r, p, y, hr, hp⟩ | ⟨r, p, y, hr, hp⟩ <;>
  rcases hd' with _ | ⟨k', y', hk'⟩ | ⟨r', p', y', hr', hp'⟩ | ⟨r', p', y', hr', hp'⟩ <;>
  simp (disch := assumption) only [gp_inr_eq, gp_input_leg, gp_same_node, gp_other_node] at e <;> simp [Fin.val_inj] at e
  iterate 3 simp [e]
  obtain ⟨rfl, rfl⟩ := pos_inj (by omega) (by omega) e.2.1
  exact ⟨(neighbour_bijective r).1 e.1, by rw [e.2.2]⟩

variable {P : CountedTileSet}

lemma ok_of_mem_ports (t : P.Placed h w) {d} (hd : d ∈ P.ports t.2.1) : Ok h w d := by
  obtain ⟨⟨k, y⟩ | e, s⟩ := d
  · cases s
    · exact (P.legs _ _ hd).elim
    obtain hk | ⟨r, hr, p, hp, rfl | rfl⟩ := place_cases (t.2.2 _ _ _ hd).1
    exacts [.input _ _ hk, .own _ _ _ hr hp, .other _ _ _ hr hp]
  · exact .inner _ _

/-- Construction for filling incidence used in `Seed.Surface.sum_part`, `Seed.Surface.part_zero`. -/
def part (R : Multiset (P.Placed h w)) (i : Fin (2 ^ h)) : Multiset P.Tile :=
  (R.filter fun t => t.1 = i).map fun t => t.2.1

@[simp] lemma part_zero (i) : part (0 : Multiset (P.Placed h w)) i = 0 := rfl

lemma part_cons (t : P.Placed h w) (R i) : part (t ::ₘ R) i = (if t.1 = i then {t.2.1} else 0) + part R i := by
  unfold part; split_ifs with e <;> simp [e]

lemma sum_part {M : Type} [AddCommMonoid M] (R : Multiset (P.Placed h w)) (f : Fin (2 ^ h) → P.Tile → M) :
    ∑ i, ((part R i).map (f i)).sum = (R.map fun t => f t.1 t.2.1).sum := by
  induction R using Multiset.induction with
  | empty => simp
  | cons t R ih =>
    simp [part_cons, Finset.sum_add_distrib, ih, apply_ite (Multiset.map _), apply_ite Multiset.sum]

lemma sum_card_part (R : Multiset (P.Placed h w)) : ∑ i, (part R i).card = R.card := by
  simpa [Multiset.map_const'] using sum_part R fun _ _ => (1 : ℕ)

/-- `allPorts ((part R i).map P.ports)`, as used in `Seed.Surface.mem_near`, `Seed.Surface.count_gp`. -/
abbrev near (R : Multiset (P.Placed h w)) (i : Fin (2 ^ h)) := allPorts ((part R i).map P.ports)

/-- `allPorts (R.map CountedTileSet.Placed.ports)`, as used in `Seed.Surface.mem_whole`, `Seed.Surface.whole_legs`. -/
abbrev whole (R : Multiset (P.Placed h w)) := allPorts (R.map CountedTileSet.Placed.ports)

lemma mem_near {R : Multiset (P.Placed h w)} {i d} : d ∈ near R i ↔ ∃ t ∈ R, t.1 = i ∧ d ∈ P.ports t.2.1 := by
  simp [mem_allPorts, part, and_assoc]

lemma mem_whole {R : Multiset (P.Placed h w)} {d} (hd : d ∈ whole R) :
    ∃ (i : Fin (2 ^ h)) (d' : _), Ok h w d' ∧ gp h w i d' = d := by
  obtain ⟨_, hv, hd⟩ := mem_allPorts.1 hd
  obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hv
  obtain ⟨d', hd', e⟩ := List.mem_map.1 hd
  exact ⟨t.1, d', ok_of_mem_ports t hd', e⟩

lemma count_gp (R : Multiset (P.Placed h w)) (i : Fin (2 ^ h)) {d} (hd : Ok h w d) :
    (whole R).count (gp h w i d) = (near R i).count d := by
  induction R using Multiset.induction with
  | empty => simp [whole, near]
  | cons t R ih =>
    simp only [whole, near, part_cons, Multiset.map_cons, Multiset.map_add, allPorts_cons, allPorts_add,
      Multiset.count_add] at ih ⊢
    rw [ih, CountedTileSet.Placed.ports, globalPorts_eq, ← Multiset.map_coe, Multiset.count_map, add_left_inj]
    split_ifs with e
    · rw [Multiset.map_singleton, allPorts, Multiset.singleton_bind, Multiset.count_eq_card_filter_eq]
      refine congrArg _ (Multiset.filter_congr fun d' hd' => ⟨fun e' => (gp_inj hd (ok_of_mem_ports t hd') e').2, ?_⟩)
      rintro rfl; rw [e]
    · rw [Multiset.filter_eq_nil.2 fun d' hd' e' => e (gp_inj hd (ok_of_mem_ports t hd') e').1.symm]; simp

lemma whole_legs (R : Multiset (P.Placed h w)) (l) : (.inl l, false) ∉ whole R := fun hl => by
  obtain ⟨i, d, hd, e⟩ := mem_whole hl
  cases hd <;> simp (disch := assumption) only [gp_inr_eq, gp_input_leg, gp_same_node, gp_other_node] at e <;> simp at e

end GaussianFoundations.Seed.Surface
