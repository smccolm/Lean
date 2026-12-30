-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.RibbonCutting.PolynomialCircuit

open Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division Circ Framed

/-- `fld (F.h ^ 4) (F.half a i) (j + 1)`, as used in `Seed.Narrow.easy_elt_comp`, `Seed.Narrow.sum_part`. -/
def Framed.elt (F : Framed) (a i j : ℕ) : ℕ := fld (F.h ^ 4) (F.half a i) (j + 1)

section

variable {Ω : Type} [Ctx Ω] {D i : ℕ} {S : ℕ → Poly D} {P : Ω → Pick S} {a b c d : Ω → ℕ}
variable (hP : IsPar (fun p : Pick S => p.F.h) (fun p : Pick S => p.F.n) P) (ha : Easy a)
include hP ha

lemma easy_elt_comp (hb : Easy b) : Easy fun ω => (P ω).F.elt (a ω) i (b ω) := by
  unfold elt; easy [easy_fld, easy_half, short_h]

lemma forall_part {R : Ω → ℕ → Prop} (H : Test fun x : Ω × ℕ => R x.1 ((P x.1).F.elt (a x.1) i x.2)) :
    Test fun ω => ∀ y, y ∈ (P ω).F.part (a ω) i → R ω y := by
  simp only [part, forall_decode]; unfold elt at H
  easy [easy_fld, easy_half, short_h, short_Q, test_code]

lemma exists_part {R : Ω → ℕ → Prop} (H : Test fun x : Ω × ℕ => R x.1 ((P x.1).F.elt (a x.1) i x.2)) :
    Test fun ω => ∃ y, y ∈ (P ω).F.part (a ω) i ∧ R ω y :=
  (forall_part (R := fun ω y => ¬ R ω y) hP ha H.not).not.congr (by simp)

lemma sum_part {f : Ω → ℕ → ℕ} (H : Easy fun x : Ω × ℕ => f x.1 ((P x.1).F.elt (a x.1) i x.2)) :
    Easy fun ω => ∑ y ∈ (P ω).F.part (a ω) i, f ω y := by
  simp only [part, sum_decode]; unfold elt at H
  easy [easy_fld, easy_half, short_h, short_Q, test_code]

attribute [local irreducible] Framed.port Framed.len Framed.elt Framed.part Framed.half Framed.Shows Framed.idx
  Framed.place Framed.kind Pick.F fld Par.own Par.nb Par.vert mass pull Choice IsCode

lemma test_shows (hb : Easy b) : Test fun ω => (P ω).F.Shows ((P ω).F.part (a ω) 0) (b ω) := by
  unfold Shows; easy [exists_part, easy_elt_comp, short_len, easy_port]

lemma test_nodup : Test fun ω => (allPorts ((P ω).F.setup.net ((P ω).F.part (a ω) 0).val)).Nodup := by
  simp only [nodup_iff]; easy [forall_part, easy_elt_comp, short_len, easy_port]

lemma easy_mass (hb : Easy b) (hc : Easy c) : Easy fun ω => mass (2 ^ (P ω).F.par.k) (2 ^ (P ω).F.par.a)
    ((P ω).F.part (a ω) 0) (P ω).F.par.own (P ω).F.par.nb (b ω) (c ω) := by
  unfold mass; easy [sum_part, easy_elt_comp, easy_par_own, easy_neighbour, short_k, short_a]

lemma easy_pull (hb : Easy b) (hc : Easy c) (hd : Easy d) : Easy fun ω => pull (2 ^ (P ω).F.par.a)
    ((P ω).F.part (a ω) 0) (P ω).F.par.own (P ω).F.par.nb (b ω) (c ω) (d ω) := by
  unfold pull; easy [sum_part, easy_elt_comp, easy_par_own, easy_neighbour, short_a]

lemma test_choice (hb : Easy b) (hc : Easy c) (hd : Easy d) : Test fun ω => Choice (2 ^ (P ω).F.par.k)
    (2 ^ (P ω).F.par.a) ((P ω).F.part (a ω) 0) (P ω).F.par.own (P ω).F.par.nb (b ω) (c ω) (d ω) := by
  unfold Choice; easy [easy_mass, easy_pull, easy_par_own, short_k, short_a]

set_option maxHeartbeats 1000000 in
lemma test_step : Test fun ω => ∀ y ∈ (P ω).F.part (a ω) 0, ∀ t < (P ω).F.par.s,
    Step (2 ^ (P ω).F.par.k) (2 ^ (P ω).F.par.a) ((P ω).F.part (a ω) 0) (P ω).F.par.own (P ω).F.par.nb t y := by
  simp only [step_iff]
  easy [forall_part, exists_part, easy_elt_comp, easy_mass, test_choice, easy_par_own, easy_neighbour, short_s, short_a]

set_option maxHeartbeats 1000000 in
lemma test_sound : Test fun ω => (P ω).F.setup.Sound ((P ω).F.part (a ω) 0) := by
  simp only [sound_iff]
  easy [test_step, test_nodup, forall_part, exists_part, sum_part, easy_elt_comp, easy_par_own, easy_vert, easy_idx, easy_size,
    easy_kind, easy_place, easy_fld, short_s, short_a, short_h, short_Q, short_heightParameter]

set_option maxHeartbeats 1000000 in
lemma test_valid : Test fun ω => (P ω).F.Valid (a ω) := by
  simp only [Valid, loose_iff]
  easy [test_sound, test_shows, test_code, forall_part, exists_part, easy_elt_comp, easy_port, easy_half, short_len, short_h,
    short_Q]

lemma easy_plus (hb : Easy b) : Easy fun ω => ((P ω).F.count (a ω) (b ω)).toNat :=
  hP.table (fun p i j => (p.F.count i j).toNat) 1 (fun p i j => by rw [pow_one]; exact (toNat_le (count_le i j)).1)
    (fun p i j h => by have := count_ne (F := p.F) (i := i) (j := j) (by omega); rw [pow_one]; omega) ha hb

lemma easy_minus (hb : Easy b) : Easy fun ω => (-(P ω).F.count (a ω) (b ω)).toNat :=
  hP.table (fun p i j => (-p.F.count i j).toNat) 1 (fun p i j => by rw [pow_one]; exact (toNat_le (count_le i j)).2)
    (fun p i j h => by have := count_ne (F := p.F) (i := i) (j := j) (by omega); rw [pow_one]; omega) ha hb

lemma easy_start (s : ℤ) (hs : |s| = 1) : Easy fun ω => (s * (P ω).F.P.start (a ω)).toNat := by
  refine hP.table (fun p i j => if i = 0 then (s * p.F.P.start j).toNat else 0) 1 (fun p i j => ?_) (fun p i j h => ?_)
    (.const 0) ha <;> rw [pow_one]
  · split_ifs
    · exact (toNat_le (by simpa [hs] using p.F.fits.start_le j)).1
    · simp
  · obtain ⟨rfl, h⟩ := ite_ne_right_iff.1 h
    exact ⟨by positivity, le_of_not_ge fun c => h (by simp [p.F.fits.start_zero j c])⟩

end

lemma fits_seq {D : ℕ} (S : ℕ → Poly D) : ∀ᶠ K in atTop, ∀ (p : Pick S) (V : ℕ), 3 * p.F.par.Q ≤ V → p.F.h ^ 3 ≤ V →
    p.F.system.Fits p.F.h p.F.n K V := by
  have E := eventually_fast (fun p : Pick S => p.F.h) (fun p : Pick S => p.F.n) Pick.two_le
  filter_upwards [eventually_ge_atTop (D + 5),
    E (fun p a _ _ => (p.F.system.valid a).toNat) fun Ω _ P a b c hP ha hb _ => by simp only [system]; easy [test_valid],
    E (fun p a _ _ => p.F.system.key a) fun Ω _ P a b c hP ha hb _ => easy_elt_comp hP ha (.const 0),
    E (fun p a _ _ => p.F.item.deg a) fun Ω _ P a b c hP ha hb _ => by
      simp only [item]; easy [easy_fld, easy_half, short_h],
    E (fun p a j _ => p.F.item.word a j) fun Ω _ P a b c hP ha hb _ => by
      simp only [item]; easy [easy_fld, easy_half, short_h],
    E (fun p a j _ => (p.F.item.side a j).toNat) fun Ω _ P a b c hP ha hb _ => by
      simp only [item]; easy [easy_fld, easy_half, short_h],
    E (fun p a j _ => p.F.item.plus a j) fun Ω _ P a b c hP ha hb _ => by
      simp only [item]; easy [sum_part, easy_plus, easy_idx, easy_elt_comp],
    E (fun p a j _ => p.F.item.minus a j) fun Ω _ P a b c hP ha hb _ => by
      simp only [item]; easy [sum_part, easy_minus, easy_idx, easy_elt_comp],
    E (fun p a _ _ => p.F.node.deg a) fun Ω _ P a b c hP ha hb _ => ((short_h hP).pow 3).easy,
    E (fun p a j _ => p.F.node.word a j) fun Ω _ P a b c hP ha hb _ => by simp only [node]; easy [easy_quad, short_h],
    E (fun p a j _ => (p.F.node.side a j).toNat) fun Ω _ P a b c hP ha hb _ => .const 0,
    E (fun p a j _ => p.F.node.plus a j) fun Ω _ P a b c hP ha hb _ => by simpa [node] using easy_start hP hb 1 rfl,
    E (fun p a j _ => p.F.node.minus a j) fun Ω _ P a b c hP ha hb _ => by simpa [node] using easy_start hP hb (-1) rfl]
    with K hK v k i1 i2 i3 i4 i5 n1 n2 n3 n4 n5 p V hQ hV
  obtain ⟨h1, h2⟩ := p.large.sq_le
  have h8 : 8 ≤ p.F.h := by have := p.large.k_le; omega
  refine ⟨v p, k p, ⟨i1 p, i2 p, i3 p, i4 p, i5 p, fun a h => ?_, fun a _ j _ => ?_, fun a h j _ => ?_⟩,
    ⟨n1 p, n2 p, n3 p, n4 p, n5 p, fun _ _ => hV, fun u _ j (hj : j < p.F.h ^ 3) => ?_, fun u _ j _ => ?_⟩, fun a h => ?_⟩
  · exact (p.large.deg_le (by simpa [system] using h)).trans hQ
  · exact (Nat.div_le_self _ _).trans_lt (fld_lt ..)
  · have h : p.F.Valid a := by simpa [system] using h
    exact ⟨p.large.sum_lt h fun _ => (toNat_le (count_le ..)).1, p.large.sum_lt h fun _ => (toNat_le (count_le ..)).2⟩
  · have a : 2 ^ p.F.h ≤ 2 ^ (p.F.h * 3) := Nat.pow_le_pow_right two_pos (by omega)
    have b : p.F.h < 2 ^ p.F.h := Nat.lt_two_pow_self
    have c : p.F.h ^ 3 ≤ 2 ^ (p.F.h * 3) := by rw [pow_mul]; gcongr
    have := Nat.mod_lt u p.F.h.two_pow_pos
    have := (u.testBit j).toNat_le
    refine (pair_lt (m := p.F.h * 3 * 2) (pair_lt ?_ ?_) (pair_lt ?_ ?_)).trans_le (Nat.pow_le_pow_right two_pos ?_) <;> omega
  · have a := toNat_le (p.F.fits.start_le j)
    have b : 2 ^ p.F.h < 2 ^ p.F.h ^ 2 := Nat.pow_lt_pow_right one_lt_two (by omega)
    exact ⟨a.1.trans_lt b, a.2.trans_lt b⟩
  · have h : p.F.Valid a := by simpa [system] using h
    refine ⟨h.1.trans_le (Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right (by omega) hK))), fld_lt ..⟩
    rw [show p.F.h ^ (D + 5) = p.F.h ^ 4 * (p.F.h ^ D * p.F.h) by ring, mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith [p.Q_le, Nat.one_le_pow D _ p.F.h_pos])

theorem fits (D : ℕ) : ∃ K, ∀ (p : Poly D) (V : ℕ), 3 * p.F.par.Q ≤ V → p.F.h ^ 3 ≤ V →
    p.F.system.Fits p.F.h p.F.n K V := by
  by_contra! h
  choose S V a b c using h
  obtain ⟨K, hK⟩ := (fits_seq S).exists
  exact c K (hK ⟨K⟩ _ (a K) (b K))

theorem narrow (hS : SurfaceClaim) (hP : PiecesClaim) : NarrowClaim := by
  intro C
  obtain ⟨A, hA⟩ : ∃ A, A = 69 * (C + 1) + 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := fits (A + 1 + C)
  have grow (m c : ℕ) : ∀ᶠ t : ℕ in atTop, c * t ^ m ≤ 2 ^ t := by
    filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) m one_lt_two).const_mul_left c).bound one_pos] with t h
    simp at h; exact_mod_cast h
  have lim := tendsto_pow_atTop_atTop_of_one_lt (show 1 < 16 by norm_num)
  refine ⟨A + 1, K, ?_⟩
  filter_upwards [eventually_ge_atTop 1, grow 1 (276 * (C + 1) + 140), lim.eventually (grow (A + C + 2) 3),
    lim.eventually_ge_atTop (2 ^ 138)] with t t1 t2 t3 t4 h n w P e n1 n2 hw hF hV
  rw [← e] at t3 t4
  have pos : 1 ≤ h := by omega
  have le {i j} (c : i ≤ j) : h ^ i ≤ h ^ j := Nat.pow_le_pow_right pos c
  let F : Framed := ⟨P, h, w, n, 4 * t * (C + 1), hF, n2, pos⟩
  have H : F.Large := by
    constructor <;> dsimp only [F]
    · nlinarith
    · have : h * w ≤ h ^ (A + C + 2) := (Nat.mul_le_mul_left _ hw).trans_eq (by ring)
      have := le (show 3 ≤ A + C + 2 by omega)
      unfold numLegs; linarith
  have eg : 2 ^ F.k = h ^ (C + 1) := by simp only [F, e, pow_mul]; rfl
  have hQ : h * F.par.Q ≤ h ^ A := calc
    h * 2 ^ (69 * (F.k + 2)) = h * ((2 ^ F.k) ^ 69 * 2 ^ 138) := by rw [← pow_mul, ← pow_add]; congr 2; omega
    _ ≤ h * ((2 ^ F.k) ^ 69 * h) := by gcongr
    _ = h ^ (69 * (C + 1) + 2) := by rw [eg]; ring
    _ ≤ _ := le (by omega)
  have h3 := le (show 3 ≤ A by omega)
  have h8 : h ^ A * 8 ≤ h ^ (A + 1) := Nat.mul_le_mul_left _ (by omega)
  have hQ' := (Nat.le_mul_of_pos_left _ pos).trans hQ
  refine ⟨F.system, hK ⟨F, H, (Nat.pow_le_pow_right two_pos t1).trans n1, hw, hQ'.trans (le (by omega))⟩ _
    (show 3 * F.par.Q ≤ _ by omega) (le (by omega)), fun x => ⟨H.small hS hP (V := h ^ A) ?_ ?_ x, H.value_eq hS hP x⟩⟩
  · rw [eg, show h ^ (C + 1) * h ^ A = h ^ (A + 1 + C) by ring]; exact hV
  · change 2 * (2 * h ^ A + h * F.par.Q + h ^ 3) ≤ _; omega

end GaussianFoundations.Seed.Narrow
