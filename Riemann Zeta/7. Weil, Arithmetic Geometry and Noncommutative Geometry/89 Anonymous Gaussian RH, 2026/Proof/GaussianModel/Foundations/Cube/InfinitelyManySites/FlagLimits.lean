import GaussianModel.Foundations.Flag.Limit
import GaussianModel.Foundations.Ultralimits.Completeness

noncomputable section
namespace GaussianFoundations.Cube.InfiniteSiteLimit
open MeasureTheory Filter Topology Set

theorem fourth_le {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {y : Flag α} {B c : ℝ} (pos : 0 < c)
    (h : ∀ t ≥ (0 : ℝ), Flag.tails y (c * (t + 1)) ≤ B * Real.exp (-t)) : Integrable (· ^ 4) y.law ∧
    ∫ x, x ^ 4 ∂y.law ≤ c ^ 4 * rk (⊤ : α) + ∑' k : ℕ, (c * (k + 2)) ^ 4 * (B * Real.exp (-k)) := by
  have hB : 0 ≤ B := by simpa using (Flag.tails_nonneg ..).trans (h 0 le_rfl)
  have s : Summable fun k : ℕ => (c * (k + 2)) ^ 4 * (B * Real.exp (-k)) :=
    (((summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul 4 one_pos)).mul_left (c ^ 4 * B * Real.exp 2)).congr
      fun k => by simp [Real.exp_add, Real.exp_neg]; field_simp
  suffices l : ∫⁻ x, .ofReal (x ^ 4) ∂y.law ≤ .ofReal (c ^ 4 * rk (⊤ : α) + ∑' k : ℕ, (c * (k + 2)) ^ 4 * (B * Real.exp (-k))) by
    have p : 0 ≤ᵐ[y.law] fun x : ℝ => x ^ 4 := .of_forall fun x => by dsimp; positivity
    have := rk_nonneg (⊤ : α)
    exact ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal p).2 (l.trans_lt ENNReal.ofReal_lt_top)⟩,
      (integral_eq_lintegral_of_nonneg_ae p (by fun_prop)).trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) l)⟩
  refine (lintegral_mono (g := fun x => .ofReal (c ^ 4) + ∑' k : ℕ,
    (Ici (c * (k + 1)) ∪ (Ici (-(c * (k + 1))))ᶜ).indicator (fun _ => .ofReal ((c * (k + 2)) ^ 4)) x) fun x => ?_).trans ?_
  · have e : x ^ 4 = |x| ^ 4 := (Even.pow_abs (by decide) x).symm
    have l := (div_le_iff₀' pos).1 (Nat.le_ceil (|x| / c))
    have l' := (lt_div_iff₀' pos).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := |x| / c) (by positivity)))
    rw [e]; obtain h | h := le_or_gt ⌈|x| / c⌉₊ 1
    · exact le_add_right (by gcongr; exact l.trans (mul_le_of_le_one_right pos.le (mod_cast h)))
    obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' h
    rw [e] at l l'; push_cast at l l'
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum k))
    rw [indicator_of_mem (by simp; grind)]; gcongr
  rw [lintegral_add_left measurable_const, lintegral_tsum fun k => (measurable_const.indicator (by measurability)).aemeasurable,
    ENNReal.ofReal_add (mul_nonneg (by positivity) (rk_nonneg _)) (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) s]
  refine add_le_add ?_ (ENNReal.tsum_le_tsum fun k => ?_) <;> rw [ENNReal.ofReal_mul (by positivity)]
  · rw [lintegral_const, ← y.law_univ, ofReal_measureReal]
  rw [lintegral_indicator_const (by measurability), ← ofReal_measureReal, Flag.tails_eq y.law_univ y.law_Ici (by positivity)]
  gcongr; exact h k (by positivity)

theorem exists_flags {I Ξ : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {K : Lin} [Ranked K] [Complete K]
    {Q : Families L} (Λ : UltraOn 𝒰 Q K) (y : Ξ → ∀ i, Flag ((L i).Sub Unit)) (hQ : ∀ ξ t, Q fun i => y ξ i t)
    (h : ∀ ξ, ∃ B, ∃ c > (0 : ℝ), ∀ᶠ i in 𝒰, ∀ t ≥ (0 : ℝ), Flag.tails (y ξ i) (c * (t + 1)) ≤ B * Real.exp (-t)) :
    ∃ z : Ξ → Flag (K.Sub Unit), (∀ ξ t, Tendsto (fun s => Λ.lim fun i => y ξ i s) (𝓝[<] t) (𝓝 (z ξ t))) ∧
      (∀ ξ η, Tendsto (fun i => (y ξ i).pair (y η i)) 𝒰 (𝓝 ((z ξ).pair (z η)))) ∧
      ∀ ξ, Integrable (fun x => x ^ 4) (z ξ).law := by
  let Γ : Flag.Lim (K.Sub Unit) (𝒰 : Filter I) fun i => (L i).Sub Unit := ⟨fun X a => Q X ∧ Λ.lim X = a, ⟨Q.top, Λ.lim_top⟩,
    fun h h' => ⟨Q.inf h.1 h'.1, by rw [Λ.lim_inf h.1 h'.1, h.2, h'.2]⟩, fun h => h.2 ▸ Λ.tendsto_rk h.1⟩
  choose B c pos h using h
  have four ξ := (h ξ).mono fun i h => fourth_le (pos ξ) h
  simp only [rk_top] at four
  have U ξ : Flag.UnifSq 𝒰 (y ξ) := .of_fourth (four ξ)
  have r ξ t : Γ.Rel (y ξ · t) (Λ.lim (y ξ · t)) := ⟨hQ ξ t, rfl⟩
  have t ξ := Γ.tends_reg (r ξ) (Γ.tame (r ξ) (U ξ))
  exact ⟨_, fun ξ => Flag.tendsto_reg (Γ.tame (r ξ) (U ξ)), fun ξ η => (t ξ).pair (t η) (U ξ) (U η),
    fun ξ => ((t ξ).integral_le (U ξ) (continuous_pow 4) (B := 0) (fun _ => by positivity) tendsto_const_nhds (four ξ)).1⟩

end GaussianFoundations.Cube.InfiniteSiteLimit
