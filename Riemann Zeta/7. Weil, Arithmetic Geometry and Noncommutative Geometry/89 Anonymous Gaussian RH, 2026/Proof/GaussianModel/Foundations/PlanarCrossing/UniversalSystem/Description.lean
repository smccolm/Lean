-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.UniversalSystem.Runs
import GaussianModel.Foundations.PlanarCrossing.Surface.Main

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Universal

open Surface

variable {h w : ℕ} {E : Type}

lemma exists_digits {q : ℕ} (hq : 0 < q) (n : ℕ) (c : ℕ → ℕ) : ∃ z < q ^ n, ∀ j < n, z / q ^ j % q = c j % q := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    obtain ⟨z, hz, H⟩ := ih fun j => c (j + 1)
    have a := Nat.mod_lt (c 0) hq
    refine ⟨c 0 % q + q * z, by rw [pow_succ']; nlinarith, Nat.forall_lt_succ_left.2 ⟨by simp, fun j hj => ?_⟩⟩
    rw [pow_succ', ← Nat.div_div_eq_div_mul, cons_div _ a, H j hj]

lemma exists_fields (hh : 25 ≤ h) (F : ℕ → ℕ → ℕ → ℕ) :
    ∃ x, ∀ i < 2 ^ h, ∀ c < 8, ∀ j < h, field h (input h x i) c j = F i c j % 2 ^ (3 * h) := by
  choose x hx H using fun i => exists_digits (Nat.two_pow_pos (3 * h)) (8 * h) fun n => F i (n % 8) (n / 8)
  refine ⟨x, fun i hi c hc j hj => ?_⟩
  have : i + 2 ^ h * x i < 2 ^ h ^ 3 := calc
    _ < 2 ^ h * (x i + 1) := by linarith
    _ ≤ 2 ^ h * (2 ^ (3 * h)) ^ (8 * h) := Nat.mul_le_mul_left _ (hx i)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (h * h) hh])
  rw [field, input, Nat.mod_eq_of_lt this, pow_add, ← Nat.div_div_eq_div_mul, cons_div _ hi, pow_mul 2 (3 * h),
    H _ _ (by omega)]
  congr 2 <;> omega

/-- Construction for description used in `Seed.Universal.shift_enc_gp`, `Seed.Universal.enc_injOn_dom`. -/
def enc (h : ℕ) (name : E → ℕ) : (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × E) → ℕ
  | .inl (i, k, y) => i + 2 ^ h * (3 * (2 * k + y))
  | .inr (.inl (i, k, y)) => i + 2 ^ h * (3 * (2 * k + y) + 1)
  | .inr (.inr (i, e)) => i + 2 ^ h * (3 * name e + 2)

/-- Construction for description used in `Seed.Universal.dom_gp`, `Seed.Universal.enc_injOn_dom`. -/
def Dom (h : ℕ) (used : Set E) : (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × E) → Prop
  | .inl (i, k, y) => i < 2 ^ h ∧ k < 2 ^ h ∧ y < 2
  | .inr (.inl (i, k, y)) => i < 2 ^ h ∧ k < 2 ^ h ∧ y < 2
  | .inr (.inr (i, e)) => i < 2 ^ h ∧ e ∈ used

lemma enc_injOn_dom {name : E → ℕ} {used} (hn : Set.InjOn name used) : Set.InjOn (enc h name) {z | Dom h used z} := by
  have k {i j a b : ℕ} (hi : i < 2 ^ h) (hj : j < 2 ^ h) (e : i + 2 ^ h * a = j + 2 ^ h * b) : i = j ∧ a = b :=
    ⟨by rw [← cons_mod a hi, e, cons_mod _ hj], by rw [← cons_div a hi, e, cons_div _ hj]⟩
  rintro (⟨i, p, y⟩ | ⟨i, p, y⟩ | ⟨i, a⟩) ⟨hi, ha⟩ (⟨j, q, z⟩ | ⟨j, q, z⟩ | ⟨j, b⟩) ⟨hj, hb⟩ e <;>
    obtain ⟨rfl, e'⟩ := k hi hj e <;> simp <;> first | omega | exact hn ha hb (by omega)

lemma encoding_lt_two_pow (hh : 25 ≤ h) {name : E → ℕ} {used z} (hn : ∀ e, name e ≤ 3 * 2 ^ h) (hz : Dom h used z) :
    enc h name z < 2 ^ (3 * h) := by
  have : 2 ^ 4 ≤ 2 ^ h := Nat.pow_le_pow_right two_pos (by omega)
  have k {i a : ℕ} (hi : i < 2 ^ h) (ha : a < 2 ^ 4 * 2 ^ h) : i + 2 ^ h * a < 2 ^ (3 * h) := calc
    _ < 2 ^ h * (a + 1) := by linarith
    _ ≤ 2 ^ h * (2 ^ h * 2 ^ h) := Nat.mul_le_mul_left _ (ha.trans_le (Nat.mul_le_mul_right _ this))
    _ = _ := by ring
  rcases z with ⟨i, p, y⟩ | ⟨i, p, y⟩ | ⟨i, a⟩ <;> obtain ⟨hi, hz⟩ := hz <;> refine k hi ?_
  exacts [by omega, by omega, by have := hn a; omega]

lemma shift_enc_gp (name : E → ℕ) {i} (hi : i < 2 ^ h) (d) :
    (shift h i (enc h name (gp h w 0 d).1), (gp h w 0 d).2) = Prod.map (enc h name) id (gp h w i d) := by
  have k (z) : shift h i (2 ^ h * z) = i + 2 ^ h * z := by simp [shift, Nat.mod_eq_of_lt hi]
  have k' (a z) : shift h i (a % 2 ^ h + 2 ^ h * z) = (i + a) % 2 ^ h + 2 ^ h * z := by
    rw [shift, cons_div _ (Nat.mod_lt _ (Nat.two_pow_pos h))]; simp [← add_assoc]
  obtain ⟨⟨p, y⟩ | e, s⟩ := d
  · simp only [gp, globalPorts, List.map_cons, List.head_cons]
    split_ifs <;> simp [enc, k, k']
  · simp [enc, k]

/-- `{e | ∃ t s, (.inr e, s) ∈ P.ports t}`, as used in `Seed.Universal.dom_gp`, `Seed.Universal.exists_name`. -/
def used (P : CountedTileSet) : Set P.Edge := {e | ∃ t s, (.inr e, s) ∈ P.ports t}

variable {P : CountedTileSet}

lemma exists_name {b r} (hP : P.Fits b r h) : ∃ name : P.Edge → ℕ, Set.InjOn name (used P) ∧ ∀ e, name e ≤ 3 * 2 ^ h := by
  let s := univ.biUnion fun t => ((P.ports t).map Prod.fst).toFinset
  have hs : #s ≤ Fintype.card P.Tile * 3 :=
    card_biUnion_le_card_mul _ _ _ fun t _ => (List.toFinset_card_le _).trans (by simpa using hP.deg t)
  have hm {e} (he : e ∈ used P) : .inr e ∈ s := by
    obtain ⟨t, _, he⟩ := he
    exact mem_biUnion.2 ⟨t, mem_univ _, List.mem_toFinset.2 (List.mem_map_of_mem he)⟩
  refine ⟨fun e => if he : .inr e ∈ s then s.equivFin ⟨_, he⟩ else 0, fun a ha b hb e => ?_, fun e => ?_⟩
  · simpa [hm ha, hm hb, Fin.val_inj] using e
  · have := hP.card
    dsimp only; split_ifs <;> omega

lemma dom_gp (hb : numLegs h w ≤ 2 ^ h) (t : P.Placed h w) (i : Fin (2 ^ h)) {d} (hd : d ∈ P.ports t.2.1) :
    Dom h (used P) (gp h w i d).1 := by
  rcases ok_of_mem_ports t hd with ⟨e, s⟩ | ⟨k, y, hk⟩ | ⟨r, p, y, hr, hp⟩ | ⟨r, p, y, hr, hp⟩
  · exact ⟨i.2, _, _, hd⟩
  · rw [gp_input_leg hk]; exact ⟨i.2, (lt_numLegs hk).trans_le hb, (t.2.2 _ _ _ hd).2⟩
  · rw [gp_same_node hp]; exact ⟨i.2, (pos_lt hr (by omega)).trans_le hb, (t.2.2 _ _ _ hd).2⟩
  · rw [gp_other_node hp]; exact ⟨Fin.is_lt _, (pos_lt hr (by omega)).trans_le hb, (t.2.2 _ _ _ hd).2⟩

lemma exists_table {T : Type} (hh : 25 ≤ h) (idx : T ↪ Fin (2 ^ h)) (ports : T → List (Port ℕ)) (count : T → Counter)
    (start : Counter) (hp : ∀ t, (ports t).length ≤ 3 ∧ ∀ d ∈ ports t, d.1 < 2 ^ (3 * h))
    (hc : ∀ t j, |count t j| ≤ 2 ^ h ∧ (h ≤ j → count t j = 0))
    (hs : ∀ j, |start j| ≤ 2 ^ h ∧ (h ≤ j → start j = 0)) :
    ∃ x, (∀ i < 2 ^ h, counters h (input h x i) 5 = start ∧ (field h (input h x i) 0 0 = 1 ↔ ∃ t, (idx t).1 = i)) ∧
      ∀ t, counters h (input h x (idx t)) 3 = count t ∧
        ∀ i < 2 ^ h, tilePorts h (input h x (idx t)) i = (ports t).map fun d => (shift h i d.1, d.2) := by
  have inj : Function.Injective fun t => (idx t).1 := Fin.val_injective.comp idx.injective
  obtain ⟨v, hv⟩ : ∃ v : ℕ → List (Port ℕ), ∀ t, v (idx t) = ports t := ⟨_, inj.extend_apply ports default⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ → Counter, ∀ t, n (idx t) = count t := ⟨_, inj.extend_apply count 0⟩
  obtain ⟨x, H⟩ := exists_fields hh fun i c j =>
    [if j = 0 then if ∃ t, (idx t).1 = i then 1 else 0 else (v i).length, ((v i).getD j default).1,
      ((v i).getD j default).2.toNat, (n i j).toNat, (-n i j).toNat, (start j).toNat, (-start j).toNat].getD c 0
  have big := room (h := h) (by omega)
  have four : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right two_pos (by omega)
  have cnt {u c} {a : Counter} (ha : ∀ j, |a j| ≤ 2 ^ h ∧ (h ≤ j → a j = 0))
      (h1 : ∀ j < h, field h u c j = (a j).toNat % 2 ^ (3 * h))
      (h2 : ∀ j < h, field h u (c + 1) j = (-a j).toNat % 2 ^ (3 * h)) : counters h u c = a := by
    ext j
    have : |a j| ≤ (2 ^ h : ℕ) := by exact_mod_cast (ha j).1
    rw [abs_le] at this
    rw [counters]; split_ifs with hj
    · rw [h1 j hj, h2 j hj, Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] <;> generalize 2 ^ h = J at this big <;> omega
    · exact ((ha j).2 (by omega)).symm
  refine ⟨x, fun i hi => ⟨cnt hs (H i hi 5 (by omega)) (H i hi 6 (by omega)), ?_⟩, fun t => ?_⟩
  · rw [H i hi 0 (by omega) 0 (by omega), List.getD_cons_zero, ite_eq_left rfl]
    split_ifs with e <;> rw [Nat.mod_eq_of_lt (by omega)] <;> simp [e]
  replace H := H _ (idx t).2
  rw [hv, hn] at H
  refine ⟨cnt (hc t) (H 3 (by omega)) (H 4 (by omega)), fun i hi => ?_⟩
  have h3 := (hp t).1
  have : tileDeg h (input h x (idx t)) i = (ports t).length := by
    rw [tileDeg, ite_eq_left hi, H 0 (by omega) 1 (by omega), List.getD_cons_zero, ite_eq_right one_ne_zero,
      Nat.mod_eq_of_lt] <;> omega
  refine List.ext_getElem (by simp [tilePorts, this]) fun j _ hj => ?_
  replace hj : j < (ports t).length := by simpa using hj
  have a := Nat.mod_eq_of_lt ((hp t).2 _ (List.getElem_mem hj))
  have b (s : Bool) : s.toNat % 2 ^ (3 * h) = s.toNat := Nat.mod_eq_of_lt (s.toNat_lt.trans (by omega))
  simp [tilePorts, H 1 (by omega) j (by omega), H 2 (by omega) j (by omega), hj, a, b]

lemma exists_uses (hh : 25 ≤ h) (hb : numLegs h w ≤ 2 ^ h) (hP : P.Fits (numLegs h w) h h) {name : P.Edge → ℕ}
    (hn : ∀ e, name e ≤ 3 * 2 ^ h) : ∃ (x : _) (U : Uses h x (P.Placed h w)),
    (∀ i ∈ range (2 ^ h), counters h (input h x i) 5 = P.start) ∧ ∀ t, counters h (U.e t).1 3 = P.count t.2.1 ∧
      tilePorts h (U.e t).1 (U.e t).2 = t.ports.map (Prod.map (enc h name) id) := by
  obtain ⟨idx⟩ : Nonempty ({t : P.Tile // ∀ k y s, (.inl (k, y), s) ∈ P.ports t → k < numLegs h w ∧ y < 2} ↪
      Fin (2 ^ h)) :=
    Function.Embedding.nonempty_of_card_le ((Fintype.card_subtype_le _).trans (by simpa using hP.card))
  obtain ⟨x, h1, h2⟩ := exists_table hh idx
    (fun t => (P.ports t.1).map fun d => (enc h name (gp h w 0 d).1, (gp h w 0 d).2)) (fun t => P.count t.1) P.start
    (fun t => ⟨by simpa using hP.deg t.1, List.forall_mem_map.2 fun d hd =>
      encoding_lt_two_pow hh hn (dom_gp hb (0, t) ⟨0, Nat.two_pow_pos h⟩ hd)⟩)
    (fun t j => ⟨hP.count_le _ _, hP.count_zero _ _⟩) fun j => ⟨hP.start_le _, hP.start_zero _⟩
  refine ⟨x, ⟨by omega, ⟨fun t => (input h x (idx t.2), t.1), fun s t e => ?_⟩, fun ⟨u, i⟩ => ⟨?_, ?_⟩⟩,
    fun i hi => (h1 i (mem_range.1 hi)).1, fun t => ⟨(h2 t.2).1, ((h2 t.2).2 _ t.1.2).trans ?_⟩⟩
  · obtain ⟨e, e'⟩ := Prod.mk.inj e
    refine Prod.ext (Fin.ext e') (idx.injective (Fin.ext ?_))
    rw [← input_mod (x := x) (idx s.2).2, e, input_mod (idx t.2).2]
  · rintro ⟨t, ⟨⟩⟩
    exact ⟨mem_image_of_mem _ (mem_range.2 (idx t.2).2), t.1.2, (h1 _ (idx t.2).2).2.2 ⟨_, rfl⟩⟩
  · rintro ⟨hu, hi, e⟩
    obtain ⟨j, hj, (rfl : _ = u)⟩ := mem_image.1 hu
    obtain ⟨t, rfl⟩ := (h1 j (mem_range.1 hj)).2.1 e
    exact ⟨(⟨i, hi⟩, t), rfl⟩
  · rw [CountedTileSet.Placed.ports, globalPorts_eq, List.map_map, List.map_map]
    exact List.map_congr_left fun d _ => shift_enc_gp name t.1.2 d

lemma sum_flux_nodePorts_input (name : E → ℕ) (x f) : ∑ i ∈ range (2 ^ h), flux f (nodePorts h (input h x i)) =
    flux (fun z => f (enc h name z)) (outerVertex (inputLegs h x)) := by
  have k (n) (g : ℕ → ℤ) : ((List.range n).map g).sum = ∑ i ∈ range n, g i := rfl
  simp only [flux, outerVertex, List.map_reverse, List.sum_reverse, inputLegs, List.flatMap, List.map_flatten,
    List.sum_flatten, List.map_map, nodePorts, k, Function.comp_apply]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  rw [inputWord, input_mod (mem_range.1 hi), Nat.toNat_testBit]; rfl

theorem exists_input {V} (hh : 25 ≤ h) (hb : numLegs h w ≤ 2 ^ h) (hP : P.Fits (numLegs h w) h h) (hV : P.Size h w V) :
    ∃ x, (∀ R ∈ (system h).runs h x, #R ≤ 2 ^ h * (V + 1)) ∧ (system h).value h x = P.value h w x := by
  obtain ⟨name, inj, hn⟩ := exists_name hP
  obtain ⟨x, U, h1, h2⟩ := exists_uses hh hb hP hn
  obtain ⟨val, surf⟩ := surfaceClaim P h w _ x (by omega) hP.good hP.tight
  have tally (X) : (system h).systemCounterSum h x (U.run X) = P.frameTotalCount X.val := by
    rw [U.tally_run, sum_congr rfl h1, sum_const, card_range, sum_congr rfl fun t _ => (h2 t).1]; rfl
  have fit (X) : U.Fit X ↔ X.val ∈ P.surfaces h w x := by
    have : U.Fit X ↔ ∀ f : ℕ → ℤ,
        ((outerVertex (inputLegs h x) ::ₘ X.val.map CountedTileSet.Placed.ports).map (flux fun z => f (enc h name z))).sum = 0 := by
      simp only [Uses.Fit, sum_flux_nodePorts_input name, (h2 _).2, flux_map_eq_flux_comp, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_map, sum_map_val, Function.comp_apply]
    refine this.trans (.trans ⟨fun H f => ?_, fun H f => H _⟩ paired_iff_sum_flux_eq_zero.symm)
    rw [← H fun n => f (Function.invFunOn (enc h name) {z | Dom h (used P) z} n)]
    refine congrArg _ (Multiset.map_congr rfl fun v hv => congrArg List.sum (List.map_congr_left fun d hd => ?_))
    suffices Dom h (used P) d.1 by simp only [(enc_injOn_dom (h := h) inj).leftInvOn_invFunOn this]
    rcases Multiset.mem_cons.1 hv with rfl | hv
    · obtain ⟨⟨i, k, y⟩, hl, rfl⟩ := List.mem_map.1 hd
      obtain ⟨hi, hk, rfl⟩ := mem_inputLegs.1 (List.mem_reverse.1 hl)
      exact ⟨hi, (lt_numLegs hk).trans_le hb, Bool.toNat_lt _⟩
    · obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hv
      obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
      exact dom_gp hb t t.1 hd'
  refine ⟨x, fun R hR => ?_, ?_⟩
  · obtain ⟨X, rfl⟩ := U.exists_run hR
    rw [U.run_mem, tally, fit] at hR
    exact (U.card_run X).trans (Nat.add_le_add_right ((surf _ hR.2).2.2.2 V hV hR.1) _)
  · rw [U.value_eq, val]
    refine finsum_mem_eq_of_bijOn Finset.val ⟨fun X => (fit X).1, val_injective.injOn, fun R hR => ?_⟩
      fun X _ => by rw [tally]
    refine ⟨⟨R, Multiset.nodup_iff_ne_cons_cons.2 ?_⟩, (fit _).2 hR, rfl⟩
    rintro t R rfl
    obtain ⟨nd, -, closed, -⟩ := surf _ hR
    rcases e : t.ports with _ | ⟨d, v⟩
    · simpa using closed {t} (by simp) (by simp [Paired, allPorts, e])
    · rw [Multiset.map_cons, Multiset.map_cons, allPorts_cons, allPorts_cons, e, Multiset.nodup_add] at nd
      exact Multiset.disjoint_left.1 nd.2.2 (Multiset.mem_coe.2 List.mem_cons_self) (by simp)

end GaussianFoundations.Seed.Universal
