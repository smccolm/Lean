-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Packing.RoutingMachine

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack.Setup

variable {K : ℕ} {P : Setup K} {x : ℕ → ℕ} {R : Finset ℕ}

lemma place_le (hR : R ∈ P.S.runs P.h x) (o : ℕ) : place P.S R o ≤ 2 ^ P.h ^ K := by
  by_cases fo : place P.S R o = 0
  · simp [fo]
  · have := (P.fits.valid_lt _ (hR.1 _ (place_spec fo).1)).1; omega

lemma runs_finite (P : Setup K) (x) : (P.S.runs P.h x).Finite :=
  (range (2 ^ P.h ^ K)).powerset.finite_toSet.subset fun _ hR =>
    mem_powerset.2 fun a ha => mem_range.2 (P.fits.valid_lt a (hR.1 a ha)).1

lemma eq_of_place (hx : P.S.Small P.h P.V x) {R'} (hR : R ∈ P.S.runs P.h x) (hR' : R' ∈ P.S.runs P.h x)
    (h : ∀ o < 2 ^ P.h * P.V, place P.S R o = place P.S R' o) : R = R' := by
  rw [← items_place_eq (hx R hR).1 (hx R hR).2, ← items_place_eq (hx R' hR').1 (hx R' hR').2]
  ext a
  simp only [mem_items_iff]
  exact exists_congr fun o => and_congr_right fun ho => by rw [h o ho]

lemma card_runs (hx : P.S.Small P.h P.V x) :
    (P.runs_finite x).toFinset.card ≤ 2 ^ ((P.h ^ K + 1) * (2 ^ P.h * P.V)) := by
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin (2 ^ P.h * P.V) => range (2 ^ (P.h ^ K + 1)))
    (fun R o => place P.S R o) (fun R hR => ?_) fun R hR R' hR' e => ?_).trans (by simp [pow_mul])
  · exact Fintype.mem_piFinset.2 fun o => mem_range.2 ((place_le (x := x) (by simpa using hR) o).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (by omega)))
  · exact eq_of_place hx (by simpa using hR) (by simpa using hR') fun o ho => congrFun e ⟨o, ho⟩

/-- Construction for value used in `Seed.Pack.Setup.canon_lt`. -/
def canon (P : Setup K) (x : ℕ → ℕ) (R : Finset ℕ) (i c : ℕ) : ℕ :=
  if c < 6 then P.state x (place P.S R) i c else place P.S R (i * P.V + (c - 6))

lemma canon_lt (hx : P.S.Small P.h P.V x) (hR : R ∈ P.S.runs P.h x) {i} (hi : i < 2 ^ P.h) :
    ∀ c < 6 + P.V, P.canon x R i c < 2 ^ P.W := by
  intro c _
  unfold canon W; split_ifs
  · exact (state_le (packed_place (hx R hR).1 hR.1) hi.le).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  · exact (place_le hR _).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))

lemma value_routingSystem (hx : P.S.Small P.h P.V x) : P.routingSystem.value P.h (P.V * P.h) x =
    ∑ R ∈ (P.runs_finite x).toFinset with P.CounterWithinBound x R, weight (P.S.systemCounterSum P.h x R) := by
  let G (a : Fin (2 ^ P.h) → Fin (2 ^ P.routingSystem.len)) (i : ℕ) : ℕ → ℕ :=
    fld P.W (if h : i < 2 ^ P.h then a ⟨i, h⟩ else 0)
  have hG (a) (i : Fin (2 ^ P.h)) : G a i = fld P.W (a i) := by simp [G]
  have run {R} (hR : R ∈ (P.runs_finite x).toFinset.filter (P.CounterWithinBound x)) : R ∈ P.S.runs P.h x := by
    simpa using (mem_filter.1 hR).1
  let code (R) (hR : R ∈ P.S.runs P.h x) (i : Fin (2 ^ P.h)) : Fin (2 ^ P.routingSystem.len) :=
    ⟨enc P.W (6 + P.V) (P.canon x R i), encoding_lt_two_pow (canon_lt hx hR i.2)⟩
  have hcode (R hR) {i} (hi : i < 2 ^ P.h) {c} (hc : c < 6 + P.V) : G (code R hR) i c = P.canon x R i c := by
    rw [hG _ ⟨i, hi⟩]; exact fld_encode (canon_lt hx hR hi) hc
  have high (R hR) : ∀ i < 2 ^ P.h, ∀ j < P.V, G (code R hR) i (6 + j) = place P.S R (i * P.V + j) :=
    fun i hi j hj => by rw [hcode R hR hi (by omega)]; simp [canon]
  have low (R hR) : ∀ i < 2 ^ P.h, ∀ c < 6, G (code R hR) i c = P.state x (place P.S R) i c :=
    fun i hi c hc => by rw [hcode R hR hi (by omega)]; simp [canon, hc]
  trans ∑ a with P.Accepts x (G a), ∏ i, P.routingSystem.wt (a i)
  · rw [sum_filter]
    refine sum_congr rfl fun a _ => if_congr ?_ rfl rfl
    rw [Accepts, sum_range, sum_range]
    refine and_congr (Fin.forall_iff.trans (forall₂_congr fun i hi => ?_)) (by simp only [hG]; rfl)
    rw [hG a ⟨i, hi⟩]; exact decide_eq_true_iff
  symm
  refine sum_bij (fun R hR => code R (run hR)) (fun R hR => ?_) (fun R hR R' hR' e => ?_) (fun a ha => ?_) fun R hR => ?_
  · have s := hx R (run hR)
    rw [mem_filter, accepts_iff (high R (run hR)), items_place_eq s.1 s.2]
    exact ⟨mem_univ _, low R (run hR), packed_place s.1 (run hR).1, run hR, (mem_filter.1 hR).2⟩
  · refine eq_of_place hx (run hR) (run hR') fun o ho => ?_
    have hi := (Nat.div_lt_iff_lt_mul P.V_pos).2 ho
    have hj := Nat.mod_lt o P.V_pos
    rw [← Nat.div_add_mod' o P.V, ← high R (run hR) _ hi _ hj, ← high R' (run hR') _ hi _ hj]
    exact congrArg (G · _ _) e
  · let f o := if o < 2 ^ P.h * P.V then G a (o / P.V) (6 + o % P.V) else 0
    have hf : ∀ i < 2 ^ P.h, ∀ j < P.V, G a i (6 + j) = f (i * P.V + j) := fun i hi j hj => by
      simp only [f, place_lt hi hj, ite_true]
      rw [Nat.mul_add_mod_of_lt hj, add_comm (i * P.V), Nat.add_mul_div_right _ _ P.V_pos, Nat.div_eq_of_lt hj,
        zero_add]
    obtain ⟨hs, H, hR, hT⟩ := (accepts_iff hf).1 (mem_filter.1 ha).2
    refine ⟨_, mem_filter.2 ⟨by simpa using hR, hT⟩, funext fun i => Fin.ext (encode_fld (a i).2 fun c hc => ?_)⟩
    rw [← hG, canon, H.place_items_eq fun o ho => by_contra fun h => ho (ite_eq_right h)]
    split_ifs with h
    · exact hs i i.2 c h
    · rw [← hf i i.2 _ (by omega)]; congr 1; omega
  · have s := hx R (run hR)
    have H := packed_place (N := 2 ^ P.h * P.V) s.1 (run hR).1
    have e := items_place_eq s.1 s.2
    have := prod_state (x := x) H ((final_iff_tally H).2 (by rw [e]; exact ⟨(run hR).2.1, (mem_filter.1 hR).2⟩))
    rw [e, prod_range] at this
    refine this.symm.trans (prod_congr rfl fun i _ => ?_)
    rw [← low R (run hR) i i.2 5 (by omega), ← low R (run hR) i i.2 4 (by omega), hG]; rfl

theorem agree_routingSystem (hx : P.S.Small P.h P.V x) :
    Agree (1 / 10) (P.routingSystem.value P.h (P.V * P.h) x) (P.S.value P.h x) := by
  refine ⟨0, ?_⟩
  rw [value_routingSystem hx, System.value, finsum_mem_eq_finite_toFinset_sum _ (P.runs_finite x),
    ← sum_filter_add_sum_filter_not (P.runs_finite x).toFinset (P.CounterWithinBound x), Int.cast_zero, sub_zero,
    sub_add_cancel_left, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ (2 ^ P.h * P.T))⁻¹ fun R hR => ?_).trans ?_)
  · have := (not_le.1 (mem_filter.1 hR).2).le
    unfold weight; split_ifs
    · rw [abs_mul, abs_neg_one_zpow, one_mul, abs_of_pos (by positivity), ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ one_le_two (neg_le_neg this)
    · simp
  · rw [nsmul_eq_mul, mul_inv_le_iff₀ (by positivity)]
    refine (Nat.cast_le.2 ((card_filter_le _ _).trans (card_runs hx))).trans ?_
    have : (2 : ℝ) ^ ((P.h ^ K + 1) * (2 ^ P.h * P.V) + 4) ≤ 2 ^ (2 ^ P.h * P.T) :=
      pow_le_pow_right₀ one_le_two (by unfold T; nlinarith [Nat.one_le_two_pow (n := P.h)])
    rw [pow_add] at this
    push_cast
    linarith [show (0 : ℝ) < 2 ^ ((P.h ^ K + 1) * (2 ^ P.h * P.V)) by positivity]

end GaussianFoundations.Seed.Pack.Setup
