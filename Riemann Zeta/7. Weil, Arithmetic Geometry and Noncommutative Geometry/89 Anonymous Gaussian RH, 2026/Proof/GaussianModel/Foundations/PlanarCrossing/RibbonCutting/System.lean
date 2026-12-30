-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.RibbonCutting.Words
import GaussianModel.Foundations.PlanarCrossing.RibbonCutting.Codes

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Narrow.Framed

open Division

variable (F : Framed) {a : ℕ}

/-- `fld (F.h ^ 4 * (3 * F.par.Q + 1)) a i`, as used in `Seed.Narrow.easy_half`, `Seed.Narrow.Framed.part`. -/
def half (a i : ℕ) : ℕ := fld (F.h ^ 4 * (3 * F.par.Q + 1)) a i

/-- `decode (F.h ^ 4) (3 * F.par.Q) (F.half a i)`, as used in `Seed.Narrow.Framed.Large.sum_lt`, `Seed.Narrow.sum_part`. -/
def part (a i : ℕ) : Finset ℕ := decode (F.h ^ 4) (3 * F.par.Q) (F.half a i)

/-- Predicate for system used in `Seed.Narrow.Framed.Large.deg_le`, `Seed.Narrow.Framed.Large.sum_lt`. -/
def Valid (a : ℕ) : Prop :=
  a < 2 ^ (F.h ^ 4 * (3 * F.par.Q + 1) * 2) ∧ (∀ i < 2, IsCode (F.h ^ 4) (3 * F.par.Q) (F.half a i)) ∧
    F.setup.Sound (F.part a 0) ∧ ∀ c, c ∈ F.part a 1 ↔ toPort c ∈ loose (F.setup.net (F.part a 0).val)

/-- Construction for system used in `Seed.Narrow.Framed.Large.deg_le`, `Seed.Narrow.Framed.Large.items`. -/
def item : Report where
  deg a := fld (F.h ^ 4) (F.half a 1) 0
  word a j := fld (F.h ^ 4) (F.half a 1) (j + 1) / 2
  side a j := fld (F.h ^ 4) (F.half a 1) (j + 1) % 2 = 1
  plus a j := ∑ y ∈ F.part a 0, (F.count (F.idx y) j).toNat
  minus a j := ∑ y ∈ F.part a 0, (-F.count (F.idx y) j).toNat

/-- Construction for system used in `Seed.Narrow.Framed.outside_eq`, `Seed.Narrow.Framed.system`. -/
def node : Report where
  deg _ := F.h ^ 3
  word u k := quad 0 (u % 2 ^ F.h) k (u.testBit k).toNat
  side _ _ := false
  plus _ j := (F.P.start j).toNat
  minus _ j := (-F.P.start j).toNat

/-- Construction for system used in `Seed.Narrow.Framed.Large.small`, `Seed.Narrow.Framed.Large.tally_eq`. -/
def system : System := ⟨fun a => F.Valid a, fun a => fld (F.h ^ 4) (F.half a 1) 1, F.item, F.node⟩

/-- Conditions for system with fields `k_le`, `legs`. See `Seed.Narrow.Framed.Large.Q_le`. -/
structure Large : Prop where
  k_le : 69 * (F.k + 2) + 2 ≤ F.h
  legs : numLegs F.h F.w ≤ 2 ^ F.h

variable {F}

lemma Large.Q_le (H : F.Large) : 4 * F.par.Q ≤ 2 ^ F.h :=
  le_trans (by rw [pow_add, mul_comm]; rfl) (Nat.pow_le_pow_right two_pos H.k_le)

lemma Large.hb_le (H : F.Large) : F.par.hb ≤ F.h ^ 2 := by
  have := H.k_le
  calc F.par.hb ≤ F.h * 3 * (17 * (F.k + 2) + 1) := Nat.mul_le_mul_right _ (by simp only [Par.d, par]; omega)
    _ ≤ _ := by rw [sq, mul_assoc]; gcongr; omega

lemma Large.sq_le (H : F.Large) : F.h * 2 + 3 ≤ F.h ^ 2 ∧ F.h ^ 2 * 20 ≤ F.h ^ 4 := by
  have : 20 ≤ F.h := by have := H.k_le; omega
  rw [show F.h ^ 4 = F.h ^ 2 * F.h ^ 2 by ring]
  exact ⟨by nlinarith, Nat.mul_le_mul_left _ (by nlinarith)⟩

lemma Large.port_lt (H : F.Large) (y j) : F.port y j < 2 ^ F.h ^ 4 := by
  have hb (j) : fld F.par.hb y j < 2 ^ F.h ^ 2 := (fld_lt ..).trans_le (Nat.pow_le_pow_right two_pos H.hb_le)
  obtain ⟨h1, h2⟩ := H.sq_le
  have key (i k c A) (hi : i < 2 ^ F.h) (hk : k ≤ numLegs F.h F.w + 2 ^ F.h * 3 ∧ c < 4) (hA : A < 2 ^ (F.h ^ 2 * 2)) :
      wordOf F.h F.w i k c A < 2 ^ ((F.h ^ 2 * 2 + 3) * 2 * 2) := by
    have : 2 ^ F.h ≤ 2 ^ (F.h ^ 2 * 2) := Nat.pow_le_pow_right two_pos (by omega)
    have := H.legs
    have : F.h ^ 3 + 2 * F.w ≤ numLegs F.h F.w := by unfold numLegs; nlinarith [F.h_pos]
    have := Nat.mul_div_le (k - F.h ^ 3) (2 * F.w)
    have := Nat.mod_lt (i + 2 ^ min ((k - F.h ^ 3) / (2 * F.w)) F.h) (Nat.two_pow_pos F.h)
    unfold wordOf
    split_ifs <;> refine pair_lt (pair_lt ?_ ?_) (pair_lt ?_ ?_) <;> rw [pow_add 2] <;> omega
  have := key (F.par.vert y % 2 ^ F.h) _ _ (if sideOf F.h F.w (F.place (F.idx y) j) (F.kind (F.idx y) j) = 1 then
    Nat.pair (fld F.par.hb y 3) (fld F.par.hb y j) else Nat.pair (fld F.par.hb y j) (fld F.par.hb y 3))
    (Nat.mod_lt _ (by positivity)) (F.place_le (F.idx y) j) (by split_ifs <;> exact pair_lt (hb _) (hb _))
  have : sideOf F.h F.w (F.place (F.idx y) j) (F.kind (F.idx y) j) ≤ 1 := by unfold sideOf; split_ifs <;> omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right two_pos (show (F.h ^ 2 * 2 + 3) * 2 * 2 + 1 ≤ _ by omega))
  rw [pow_succ, port, codeOf]; omega

lemma toPort_inj : Function.Injective toPort := Function.LeftInverse.injective ofPort_toPort

/-- Construction for system used in `Seed.Narrow.Framed.Large.tally_eq`, `Seed.Narrow.Framed.Large.mem_runs`. -/
def Large.items (H : F.Large) : RibbonCuttingDef1 F.setup where
  valid := F.Valid
  piece a := F.part a 0
  report := F.item.ports
  bij := by
    refine ⟨fun a h => h.2.2.1, fun a ha b hb (e : F.part a 0 = F.part b 0) => ?_, fun X (hX : F.setup.Sound X) => ?_⟩
    · refine fld_ext ha.1 hb.1 fun i hi => (ha.2.1 i hi).inj (hb.2.1 i hi) ?_
      interval_cases i
      · exact e
      · ext c; exact (ha.2.2.2 c).trans (e ▸ (hb.2.2.2 c).symm)
    have hQ : 3 * F.par.Q < 2 ^ F.h ^ 4 := by
      have := Nat.pow_lt_pow_right one_lt_two (show F.h < F.h ^ 4 by have := H.sq_le; omega)
      have := H.Q_le; omega
    have hc : X.card ≤ F.par.Q := hX.card
    obtain ⟨u, hu, eu⟩ := exists_code hQ (X := X) (by omega) fun y hy => (hX.passes.lt y hy).trans_le
      (Nat.pow_le_pow_right two_pos (show F.par.hb * 5 ≤ _ by have := H.sq_le; have := H.hb_le; omega))
    obtain ⟨v, hv, ev⟩ := exists_code hQ (X := ((loose (F.setup.net X.val)).map ofPort).toFinset)
      ((Multiset.toFinset_card_le _).trans (by have := F.setup.card_loose_le X.val; simp at this ⊢; omega)) (by
        simp only [Multiset.mem_toFinset, Multiset.forall_mem_map_iff, net_eq]
        intro d hd
        obtain ⟨_, hv, hd⟩ := mem_allPorts.1 (mem_loose.1 hd).1
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hv
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
        simpa using H.port_lt y j)
    obtain ⟨a, ha, e⟩ := exists_fld (W := F.h ^ 4 * (3 * F.par.Q + 1)) 2 (fun i => if i = 0 then u else v)
      fun i _ => by split_ifs; exacts [hu.1, hv.1]
    obtain rfl : F.half a 0 = u := e 0 two_pos
    obtain rfl : F.half a 1 = v := e 1 one_lt_two
    obtain rfl : F.part a 0 = X := eu
    refine ⟨a, ⟨ha, fun i _ => by interval_cases i <;> assumption, hX, fun c => ?_⟩, rfl⟩
    rw [show F.part a 1 = _ from ev, Multiset.mem_toFinset,
      ← Multiset.mem_map_of_injective (Function.LeftInverse.injective toPort_ofPort), ofPort_toPort]
  report_eq a h := by
    have : (F.item.ports a : Multiset _) = (F.part a 1).val.map toPort := by
      rw [part, (h.2.1 1 one_lt_two).val, members, Multiset.map_coe, List.map_map]; rfl
    rw [this]
    refine (((F.part a 1).nodup.map toPort_inj).ext (Multiset.nodup_of_le (loose_le _) h.2.2.1.nodup)).2 fun d => ?_
    rw [← toPort_ofPort d, Multiset.mem_map_of_injective toPort_inj]
    exact h.2.2.2 _

lemma deg_eq (R : Report) (a : ℕ) : (R.ports a).length = R.deg a := by simp [Report.ports]

lemma Large.deg_le (H : F.Large) (h : F.Valid a) : F.item.deg a ≤ 3 * F.par.Q := by
  rw [← deg_eq]
  refine (congrArg Multiset.card (H.items.report_eq a h)).trans_le ?_
  exact (F.setup.card_loose_le _).trans (Nat.mul_le_mul_left _ h.2.2.1.card)

lemma count_le (i j) : |F.count i j| ≤ 2 ^ F.h := by unfold count; split_ifs <;> simp [F.fits.count_le]

lemma count_ne {i j} (h : F.count i j ≠ 0) : i < 2 ^ F.n ∧ j < F.h := by
  unfold count at h; split_ifs at h with c
  · exact ⟨c.trans_le F.size_le, not_le.1 fun c => h (F.fits.count_zero _ _ c)⟩
  · simp at h

lemma toNat_le {z : ℤ} {h : ℕ} (H : |z| ≤ 2 ^ h) : z.toNat ≤ 2 ^ h ∧ (-z).toNat ≤ 2 ^ h := by
  simpa using abs_le'.1 H

lemma Large.sum_lt (H : F.Large) (h : F.Valid a) {f : ℕ → ℕ} (hf : ∀ y, f y ≤ 2 ^ F.h) :
    ∑ y ∈ F.part a 0, f y < 2 ^ F.h ^ 2 := by
  have : (F.part a 0).card ≤ F.par.Q := h.2.2.1.card
  have := H.Q_le
  have := H.sq_le
  calc _ ≤ (F.part a 0).card * 2 ^ F.h := sum_le_card_nsmul _ _ _ fun y _ => hf y
    _ ≤ 2 ^ (F.h + F.h) := by rw [pow_add]; exact Nat.mul_le_mul_right _ (by omega)
    _ < _ := Nat.pow_lt_pow_right one_lt_two (by omega)

lemma Large.tally_eq (H : F.Large) (x R) : F.system.systemCounterSum F.h x R = F.graphCounter (H.items.graph R) := by
  have h1 (u) : F.node.count F.h u = F.P.start := by
    ext j; simp only [Report.count, node]; split_ifs with c
    · omega
    · exact (F.fits.start_zero j (not_lt.1 c)).symm
  have h2 (a) : F.item.count F.h a = ∑ y ∈ F.part a 0, F.count (F.idx y) := by
    ext j; simp only [Report.count, item, Finset.sum_apply, Nat.cast_sum, ← sum_sub_distrib]; split_ifs with c
    · exact sum_congr rfl fun _ _ => by omega
    · exact (sum_eq_zero fun y _ => by_contra fun h => c (count_ne h).2).symm
  simp only [System.systemCounterSum, system, h1, h2, graphCounter, RibbonCuttingDef1.graph, RibbonCuttingDef1.labelled, Multiset.map_map, Multiset.map_bind,
    Multiset.sum_bind, sum_const, card_range]
  rfl

lemma outside_eq (x) : allPorts ((Multiset.range (2 ^ F.h)).map fun i => F.node.ports (input F.h x i)) =
    F.setup.outside (inputLegs F.h x) := by
  simp only [Setup.outside, outerVertex, inputLegs, ← Multiset.map_coe, Multiset.coe_reverse, ← Multiset.coe_bind,
    Multiset.map_bind, Multiset.map_map, allPorts, Multiset.bind_map, Report.ports]
  refine Multiset.bind_congr fun i hi => Multiset.map_congr rfl fun k _ => ?_
  have : input F.h x i % 2 ^ F.h = i := by
    rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow (by simp) _)), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Multiset.mem_range.1 hi)]
  simp [node, this, recode, setup, code]

lemma Large.mem_runs (H : F.Large) {x R} :
    R ∈ F.system.runs F.h x ↔ R ∈ H.items.complete (inputLegs F.h x) ∧ 0 ≤ F.graphCounter (H.items.graph R) := by
  simp only [System.runs, Set.mem_ofPred_eq, H.tally_eq, RibbonCuttingDef1.complete, ← outside_eq, paired_iff, allPorts_add]
  simp only [system, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩

variable (hS : SurfaceClaim) (hP : PiecesClaim)
include hS hP

theorem Large.value_eq (H : F.Large) (x) : F.system.value F.h x = F.P.value F.h F.w x := by
  rw [F.value_eq hS, ← finsum_mem_eq_of_bijOn _ (RibbonCuttingDef1.bijOn (I := H.items) hP (F.tame hS x)) fun _ _ => rfl]
  simp only [System.value, H.tally_eq]
  refine finsum_mem_inter_support_eq' _ _ _ fun R hR => H.mem_runs.trans (and_iff_left ?_)
  by_contra c; exact hR (by simp [weight, c])

theorem Large.small (H : F.Large) {V V' : ℕ} (hV : F.P.Size F.h F.w (2 ^ F.k * V))
    (h : 2 * (2 * V + F.h * F.par.Q + F.h ^ 3) ≤ V') (x) : F.system.Small F.h V' x := by
  intro R hR
  obtain ⟨hR, h0⟩ := H.mem_runs.1 hR
  have hT := F.tame hS x
  have pos (a) (ha : a ∈ R) : 0 < F.item.deg a := deg_eq .. ▸ List.length_pos_iff.2 (RibbonCuttingDef1.report_ne hT hR ha)
  have mem (a) (ha : a ∈ R) : toPort (F.system.key a) ∈ H.items.report a :=
    List.mem_map.2 ⟨0, List.mem_range.2 (pos a ha), rfl⟩
  refine ⟨fun a ha b hb e => RibbonCuttingDef1.eq_of_report hT hR ha hb (mem a ha) (e ▸ mem b hb), ?_⟩
  have h1 : 2 ^ F.k * ∑ a ∈ R, (F.item.ports a).length ≤ _ + _ * F.par.Q + 2 ^ F.k * _ := RibbonCuttingDef1.sum_report hP hT hR
  have h2 := F.card_le hS x hV (RibbonCuttingDef1.graph_mem hR) h0
  rw [show (inputLegs F.h x).length = 2 ^ F.h * F.h ^ 3 by simp [inputLegs]] at h1
  simp only [deg_eq] at h1
  have h3 : ∑ a ∈ R, F.item.deg a ≤ 2 ^ F.h * (2 * V + F.h * F.par.Q + F.h ^ 3) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos F.k)
    linarith [Nat.le_mul_of_pos_left (2 ^ F.h * F.h * F.par.Q) (Nat.two_pow_pos F.k)]
  calc ∑ a ∈ R, (F.item.deg a + 1) ≤ ∑ a ∈ R, 2 * F.item.deg a := sum_le_sum fun a ha => by have := pos a ha; omega
    _ ≤ _ := by rw [← mul_sum]; linarith [Nat.mul_le_mul_left (2 ^ F.h) h]

end GaussianFoundations.Seed.Narrow.Framed
