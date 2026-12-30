-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.MainTheorem

noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Finset Real

lemma Builds.absorb {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] {ι : Q → P}
    {t : Stock Q} {𝓗 𝓖} (h : Builds (MonotoneAdditiveFunctionalsPrice.push ι t) 𝓗)
    (k : ∀ r ∈ 𝓗, ∃ g : P → Q, (∀ q, g (ι q) = q) ∧ MonotoneAdditiveFunctionalsPrice.push g r ∈ 𝓖) : Builds t 𝓖 := by
  obtain ⟨T, rfl⟩ := st_surj t
  obtain ⟨d⟩ := T.inh
  refine Builds.round (T := T.push ι) h (fun x p q => if ι q = p then x q else d) (by simp) fun r hr => ?_
  obtain ⟨g, e, hg⟩ := k r hr
  refine ⟨g, fun p z q => if ι q = p then z else d, hg, fun x p => funext fun q => ?_⟩
  dsimp only
  split_ifs with h
  exacts [by rw [← h, e], rfl]

/-- Construction for supporting functionals price used in `Cost.MonotoneAdditiveFunctionalsPrice.exists_rows`, `Cost.MonotoneAdditiveFunctionalsPrice.cut_party_eq_ite`. -/
def partyIndex (n : ℕ) (b : Bool) (i : ℕ) : Bool × Fin (n + 1) := (b, ⟨min i n, by omega⟩)

/-- Construction for supporting functionals price used in `Cost.MonotoneAdditiveFunctionalsPrice.cut_party_eq_ite`. -/
def cut {n : ℕ} (c : Fin n) (x : Bool × Fin (n + 1)) : Fin 4 :=
  if x.2.1 ≤ c then (if x.1 then 3 else 0) else if x.1 then 2 else 1

lemma cut_party_eq_ite {n : ℕ} (c : Fin n) (b : Bool) (i : ℕ) :
    cut c (partyIndex n b i) = if i ≤ c then (if b then 3 else 0) else if b then 2 else 1 := by
  exact if_congr (by simp [partyIndex, c.2.not_ge]) rfl rfl

lemma exists_rows (h : Seed.Claim) : ∃ γ > 0, ∀ n > 0, ∃ p, IsMonotoneAdditiveOnArrays p ∧
    let d (a i b j) := p (bitWire (partyIndex n a i) (partyIndex n b j))
    1 + γ ≤ d false 0 true n + d false n true 0 ∧ d false 0 true 0 + d false n true n ≤ 1 ∧
    (∀ i j, d false 0 false i + d false i false n + (d true 0 true j + d true j true n) ≤ 1) ∧
    ∀ b, ∀ i < n, d b i b (i + 1) ≤ 1 / n := by
  obtain ⟨γ, hγ, h⟩ := not_affords h
  refine ⟨γ, hγ, fun n hn => ?_⟩
  have := NeZero.of_pos hn
  let ι := ![partyIndex n false 0, partyIndex n false n, partyIndex n true n, partyIndex n true 0]
  let Ψ (R) (x : ℝ) := ∃ y : Fin n → ℝ, (∀ c, Thin (push (cut c) R) (y c)) ∧ ∑ c, y c ≤ n * x
  have t : Tariff Ψ := ⟨⟨0, by simp [thin.one], by simp⟩,
    fun ⟨y, h, e⟩ ⟨z, k, f⟩ => ⟨y + z, fun c => by simpa using thin.mul (h c) (k c), by
      simp only [Pi.add_apply, sum_add_distrib]; linarith⟩,
    fun ⟨y, h, e⟩ k => ⟨y, h, e.trans (by gcongr)⟩, fun R => by
      choose y h using fun c : Fin n => thin.total (push (cut c) R)
      exact ⟨_, y, h, (mul_div_cancel₀ _ (by positivity)).ge⟩⟩
  obtain ⟨p, hp, h1, h2⟩ : ∃ p, IsMonotoneAdditiveOnArrays p ∧ (∀ R y, 0 ≤ y → Ψ R y → p R ≤ y) ∧
      1 + γ ≤ p (push ι (bitWire 0 2 * bitWire 1 3)) := by
    by_contra! k
    obtain ⟨l, m, hm, k⟩ := affords rules t (fun p a b _ => k p a b) le_rfl t.one
    rw [one_pow, mul_one, ← map_pow, mul_zero, add_zero] at k
    refine h ⟨m, hm, k.absorb fun R ⟨y, h, e⟩ => ?_⟩
    obtain ⟨c, -, hc⟩ := exists_le_of_sum_le (f := y) (g := fun _ => m * (1 + γ)) univ_nonempty (by simpa using e)
    exact ⟨cut c, fun q => by fin_cases q <;> simp [ι, cut_party_eq_ite], thin.mono (h c) hc⟩
  have one {R} (h : ∀ c : Fin n, Thin (push (cut c) R) 1) : p R ≤ 1 := h1 _ _ zero_le_one ⟨_, h, by simp⟩
  have t1 : Thin (bitWire 0 3 * bitWire 1 2) 1 := ⟨1, 0, from_of_le (by simp [cyc]), by simp⟩
  have t2 {R} (h : R ≤ bitWire 0 1 * bitWire 3 2) : Thin R 1 := ⟨0, 1, from_of_le (by simpa [cyc]), by simp⟩
  refine ⟨p, hp, by simpa [hp.mul, ι] using h2, ?_, fun i j => ?_, fun b i hi => ?_⟩
  · simp only [← hp.mul]
    exact one fun c => by simpa [cut_party_eq_ite, c.2.not_ge] using t1
  · simp only [← hp.mul]
    exact one fun c => t2 (by by_cases a : i ≤ c <;> by_cases b : j ≤ c <;> simp [cut_party_eq_ite, c.2.not_ge, a, b])
  refine h1 _ _ (by positivity) ⟨fun c => if c = ⟨i, hi⟩ then 1 else 0, fun c => ?_, by simp⟩
  simp only [push_link, cut_party_eq_ite, Fin.ext_iff]
  rcases lt_trichotomy i c with h | h | h
  · simpa [h.le, h.ne', Nat.succ_le_of_lt h] using thin.one
  · cases b <;> simp [h]
    exacts [t2 (le_mul_of_one_le_right' (Stock.one_le _)), t2 (le_mul_of_one_le_left' (Stock.one_le _))]
  · simpa [h.not_ge, h.ne, h.not_gt] using thin.one

theorem swapArrayLowerBound_of_claim (h : Seed.Claim) : SwapArrayLowerBound := by
  obtain ⟨γ, hγ, h⟩ := exists_rows h
  have l2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨γ ^ 3 * log 2 / 72, by positivity, fun ρ₀ hρ => ?_⟩
  obtain ⟨n, hρ, hn⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (6 / γ)).eventually_lt_const hρ).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨6 / γ / n, ⟨by positivity, hρ⟩, fun x hx => ?_⟩
  obtain ⟨p, hp, h⟩ := h n hn
  extract_lets d at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have tri (a i b j c k) : d a i c k ≤ d a i b j + d b j c k := hp.triangle ..
  have sym (a i b j) : d a i b j = d b j a i := congrArg p (link_comm ..)
  have pos (a i b j) : 0 ≤ d a i b j := hp.nonneg _
  have path (i j i' j') : d false i' true j' ≤ d false i' false i + d false i true j + d true j true j' := by
    linarith [tri false i' false i true j', tri false i true j true j']
  have lo (i j) : γ / 2 ≤ d false i true j := by
    linarith [path i j 0 n, path i j n 0, h3 i j, sym false n false i, sym true 0 true j]
  have hi (i j) : d false i true j ≤ 2 := by
    linarith [path 0 0 i j, h3 i j, sym false 0 false i, pos false i false n, pos true j true n, pos false n true n]
  have key (i) (a : i < n) (j) (b : j < n) : (d false i true (j + 1) - d false i true j) -
      (d false (i + 1) true (j + 1) - d false (i + 1) true j) ≤ 2 * (max x 0 / log 2) := by
    have hl : 3 * (1 / n) ≤ min (d false i true j) (d false (i + 1) true (j + 1)) * (6 / γ / n) := by
      grw [← le_min (lo i j) (lo (i + 1) (j + 1))]; apply le_of_eq; field_simp; norm_num
    have a := h4 false i a
    have b := h4 true j b
    have := (hp.push ![partyIndex n false i, partyIndex n false (i + 1), partyIndex n true (j + 1), partyIndex n true j]).swap
      Bool (ρ := 6 / γ / n) (y := x) (by simpa using hx) (by positivity)
    simp only [push_link, Matrix.cons_val, show lg Bool = 1 by simp [lg], one_mul] at this
    refine le_trans (le_trans (le_of_eq (by ring)) (this (le_trans ?_ hl) (le_trans ?_ hl))) ?_
    · have : |d false i true j - d false (i + 1) true (j + 1)| ≤ 2 * (1 / n) := by
        rw [abs_le]
        constructor <;> linarith [path i j (i + 1) (j + 1), path (i + 1) (j + 1) i j,
          sym false i false (i + 1), sym true j true (j + 1)]
      exact (add_le_add a this).trans (by linarith)
    · exact b.trans (by linarith [show (0 : ℝ) ≤ 1 / n by positivity])
    · trans min (d false i true j) (d false (i + 1) true (j + 1)) * (max x 0 / log 2)
      · exact mul_le_mul_of_nonneg_left (by gcongr; exact le_max_left _ _) (le_min (pos ..) (pos ..))
      · gcongr; exact min_le_of_left_le (hi i j)
  have := sum_le_sum fun i a => sum_le_sum fun j b => key i (mem_range.1 a) j (mem_range.1 b)
  have e (i) := sum_range_sub (d false i true) n
  conv_lhs at this => enter [2, i]; rw [sum_sub_distrib, e, e]
  rw [sum_range_sub' fun i => d false i true n - d false i true 0] at this
  simp only [sum_const, card_range, nsmul_eq_mul] at this
  have k : γ ^ 3 * log 2 / 72 * (6 / γ / n) ^ 2 ≤ max x 0 :=
    calc _ = γ * (log 2 / (2 * n ^ 2)) := by field_simp; norm_num
      _ ≤ n * (n * (2 * (max x 0 / log 2))) * (log 2 / (2 * n ^ 2)) := by gcongr; linarith
      _ = _ := by field_simp
  exact (le_max_iff.1 k).resolve_right (not_le.2 (by positivity))

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
