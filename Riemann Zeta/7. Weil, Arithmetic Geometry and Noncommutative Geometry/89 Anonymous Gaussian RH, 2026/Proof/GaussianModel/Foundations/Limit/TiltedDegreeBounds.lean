import GaussianModel.Foundations.Flag.CompleteLattice
import GaussianModel.Foundations.Limit.Defs
import GaussianModel.Foundations.Slopes.Degree

namespace GaussianFoundations.Limit
open Filter Topology Lin.Sub
variable {L : Lin} [Ranked L] [Degrees L] {ι : Type} [Finite ι] {R' R : L.Sub ι} {D : ι → L.Div} {w a m C ε : ℝ}

theorem eventually_le_ht (h : ¬(Bdl R ∧ ht R ≤ C)) : ∀ᶠ a in atTop, ∀ X, Bdl X → C ≤ ht X + a * dist X R := by
  obtain ⟨δ, d, h⟩ := Metric.isOpen_iff.1 (Degrees.closed (L := L) (ι := ι) C).isOpen_compl R h
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (C / δ)] with a a0 a1 X b
  obtain l | l := lt_or_ge (dist X R) δ
  · linarith [not_le.1 fun e => h l ⟨b, e⟩, mul_nonneg a0 (dist_nonneg (x := X) (y := R))]
  · linarith [(div_le_iff₀ d).1 a1, mul_le_mul_of_nonneg_left l a0, ht_nonneg b]

theorem eventually_deg_le (D : ι → L.Div) (w : ℝ) (R : L.Sub ι) (e : 0 < ε) :
    ∀ᶠ a in atTop, ∀ X, Bdl X → deg D X + w * rk X ≤ deg D R + w * rk R + ε + a * dist X R := by
  obtain ⟨a, h⟩ := (eventually_le_ht (R := R) (C := ht R - ε) fun h => by linarith [h.2]).exists
  obtain ⟨V, -, v⟩ := exists_abs_le D
  filter_upwards [eventually_ge_atTop (a + ddeg V + |w|)] with b l X x
  have := (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (abs_rk_sub_le X R) (abs_nonneg w)))
  unfold deg; linarith [h X x, le_of_abs_le (abs_vol_sub_le v X R), mul_le_mul_of_nonneg_right l (dist_nonneg (x := X) (y := R))]

theorem exists_bound (b' : Bdl R') (b : Bdl R) (l : R' ≤ R) (h : ∀ X, Bdl X → R' ≤ X → X ≤ R → deg D X + w * rk X ≤ m) (e : 0 < ε) :
    ∃ a ≥ 0, Bound D w a R' R (m + ε) := by
  obtain ⟨a, p, s', s⟩ := ((eventually_ge_atTop 0).and <| (eventually_deg_le D w R' (half_pos e)).and (eventually_deg_le D w R (half_pos e))).exists
  refine ⟨a, p, fun X x => ?_⟩
  have y := Bdl.inf x b
  replace s' := s' _ (Bdl.inf x b'); replace s := s _ (Bdl.sup x b)
  rw [dist_of_le inf_le_right] at s'; rw [dist_comm, dist_of_le le_sup_right] at s
  have d := deg_sup_add_inf D y b'; have r := rk_sup_add_inf (X ⊓ R) R'
  rw [inf_assoc, inf_eq_right.2 l] at d r
  rw [exc, excess_eq_rank_sub_rank_inf₂, inf_comm]
  linear_combination s + s' + d + deg_sup_add_inf D x b + h _ (Bdl.sup y b') le_sup_right (sup_le inf_le_right l) - w * (r + rk_sup_add_inf X R)

theorem exists_bound_neutral [Complete L] (p : 0 ≤ a) (h : ∀ X, Neutral X → rk X - a * exc X R ≤ m) (e : 0 < ε) :
    ∃ t > 0, ∀ X, Bdl X → rk X - a * exc X R - t * ht X ≤ m + ε := by
  by_contra! n
  let F (k : ℕ) (X : L.Sub ι) := rk X - a * exc X R - (k + 1) * ht X
  have max k : ∃ X, Bdl X ∧ m + ε ≤ F k X ∧ ∀ Z, Bdl Z → F k Z ≤ F k X + ε / 4 / 2 ^ k := by
    obtain ⟨X, x, l⟩ := n (k + 1) (by positivity)
    have b : BddAbove (F k '' {X | Bdl X}) := ⟨Nat.card ι, Set.forall_mem_image.2 fun X x => by
      dsimp only [F]; linarith [rk_le_card X, mul_nonneg p (exc_nonneg X R), mul_nonneg k.cast_add_one_pos.le (ht_nonneg x)]⟩
    obtain ⟨_, ⟨Y, y, rfl⟩, l⟩ := exists_lt_of_lt_csSup ⟨_, Set.mem_image_of_mem (F k) (a := {X | Bdl X}) x⟩
      (max_lt (l.trans_le (le_csSup b ⟨X, x, rfl⟩)) (sub_lt_self _ (show 0 < ε / 4 / 2 ^ k by positivity)))
    rw [max_lt_iff] at l
    exact ⟨Y, y, l.1.le, fun Z z => by linarith [le_csSup b ⟨Z, z, rfl⟩, l.2]⟩
  choose X b l u using max
  obtain ⟨U, z, s⟩ : ∃ U : ℕ → ℕ → L.Sub ι, U 0 = X ∧ ∀ n k, U (n + 1) k = X k ⊔ U n (k + 1) :=
    ⟨Nat.rec X fun _ U k => X k ⊔ U (k + 1), rfl, fun _ _ => rfl⟩
  have good n k : Bdl (U n k) ∧ m + ε - ε / 2 / 2 ^ k ≤ F k (U n k) := by
    induction n generalizing k with
    | zero => rw [z]; exact ⟨b k, (sub_le_self _ (by positivity)).trans (l k)⟩
    | succ n ih =>
      obtain ⟨y, ih⟩ := ih (k + 1)
      rw [s]; generalize U n (k + 1) = Y at y ih
      have r : exc (X k ⊔ Y) R + exc (X k ⊓ Y) R ≤ exc (X k) R + exc Y R := by
        have := rk_sup_add_inf (X k ⊔ R) (Y ⊔ R)
        rw [← sup_sup_distrib_right] at this
        unfold exc; linarith [rk_mono (show X k ⊓ Y ⊔ R ≤ (X k ⊔ R) ⊓ (Y ⊔ R) by order)]
      have := u k _ (Bdl.inf (b k) y)
      simp only [F, Nat.cast_succ] at this ih ⊢
      exact ⟨Bdl.sup (b k) y, by linear_combination this + ih + ht_nonneg y + a * r + (k + 1) * ht_sup_add_inf (b k) y - rk_sup_add_inf (X k) Y⟩
  have mono n k : U n k ≤ U (n + 1) k := by
    induction n generalizing k with
    | zero => simp [s, z]
    | succ n ih => rw [s, s (n + 1)]; exact sup_le_sup_left (ih _) _
  choose V v using fun k => Flag.exists_tendsto (.inl (monotone_nat_of_le_succ (mono · k)))
  obtain ⟨Y, y⟩ := Flag.exists_tendsto (Y := V) <| .inr <| antitone_nat_of_succ_le fun k =>
    le_of_tendsto_of_tendsto' (v (k + 1)) ((v k).comp (tendsto_add_atTop_nat 1)) (by simp [s])
  let g (X : L.Sub ι) := rk X - a * exc X R - m - ε / 2
  have c : Continuous g := by fun_prop
  have hV (k : ℕ) := bdl_and_height_le_of_tendsto (v k) (((c.tendsto _).comp (v k)).div_const (k + 1)) <| .of_forall fun n => ⟨(good n k).1, by
    rw [le_div_iff₀ k.cast_add_one_pos]
    have := (good n k).2
    dsimp [F, g] at this ⊢; linarith [div_le_self (half_pos e).le (one_le_pow₀ (n := k) one_le_two)]⟩
  have t := (c.tendsto _).comp y
  have := h Y (neutral_iff_le.2 (bdl_and_height_le_of_tendsto y (t.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) (.of_forall hV)))
  have : 0 ≤ g Y := ge_of_tendsto' t fun k => by simpa using (le_div_iff₀ k.cast_add_one_pos).1 ((ht_nonneg (hV k).1).trans (hV k).2)
  dsimp only [g] at this; linarith

end GaussianFoundations.Limit
