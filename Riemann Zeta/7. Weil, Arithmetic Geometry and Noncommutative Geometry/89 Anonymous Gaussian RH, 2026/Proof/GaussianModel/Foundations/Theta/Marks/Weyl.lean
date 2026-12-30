-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.Marks.UniformFunctions

noncomputable section
namespace GaussianFoundations.Theta.Marks
open Finset Filter Topology MeasureTheory UnitAddTorus
open ZMod (toAddCircle)
open scoped Classical BigOperators
variable {κ : Type} [Fintype κ] (M : ℕ) [NeZero M]

/-- `round (M * θ.out)`, as used in `Theta.Marks.digit_coe`, `Theta.Marks.dist_digit`. -/
def digit (θ : UnitAddCircle) : ZMod M := round (M * θ.out)

omit [NeZero M] in
theorem digit_coe (x : ℝ) : digit M x = round (M * x) := by
  obtain ⟨⟨_, k, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (.zmultiples (1 : ℝ)) x
  rw [digit, h, show M * (x + k • 1) = M * x + (M * k : ℤ) by simp [mul_add], round_add_intCast]; simp

theorem dist_digit (θ) : dist θ (toAddCircle (digit M θ)) ≤ 2⁻¹ / M := by
  induction θ using QuotientAddGroup.induction_on with | H x
  have := NeZero.pos M
  rw [digit_coe, ZMod.toAddCircle_intCast, dist_eq_norm, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [sub_div' (by positivity), norm_div, Real.norm_natCast, mul_comm]; gcongr; simpa using abs_sub_round (M * x)

theorem exists_carries (k : ℕ) : ∃ A : Finset (ZMod M), #A ≤ 2 * k + 1 ∧ ∀ a, ‖toAddCircle a‖ ≤ k / M → a ∈ A := by
  refine ⟨(Icc (-k : ℤ) k).image (↑), card_image_le.trans (by simp; omega), fun a h => ?_⟩
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  have : (0 : ℝ) < M := mod_cast NeZero.pos M
  rw [ZMod.toAddCircle_intCast, UnitAddCircle.norm_eq, div_sub' this.ne', abs_div, Nat.abs_cast, div_le_div_iff_of_pos_right this] at h
  exact mem_image.2 ⟨a - M * round (a / M : ℝ), mem_Icc.2 (abs_le.1 (by rify; exact h)), by simp⟩

instance instIsProbabilityMeasureUnitAddCircleVolume_gaussianModel : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩

section
variable {ι : Type} {l : Filter ι} {Ω : ι → Type} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] {φ : ∀ i, Ω i → UnitAddTorus κ}
  (H : ∀ h ≠ 0, Tendsto (fun i => 𝔼 ω, mFourier h (φ i ω)) l (𝓝 0))
include H

theorem weyl (f : C(UnitAddTorus κ, ℂ)) : Tendsto (fun i => 𝔼 ω, f (φ i ω)) l (𝓝 (∫ x, f x)) := by
  have int (f : C(UnitAddTorus κ, ℂ)) : Integrable f := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have closed : IsClosed {f : C(UnitAddTorus κ, ℂ) | Tendsto (fun i => 𝔼 ω, f (φ i ω)) l (𝓝 (∫ x, f x))} := by
    refine (LipschitzWith.uniformEquicontinuous _ 1 fun i => .mk_one fun f g => ?_).equicontinuous.isClosed_setOfPred_tendsto
      (LipschitzWith.mk_one fun f g => ?_).continuous <;> simp only [dist_eq_norm]
    · rw [← expect_sub_distrib]
      exact (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun _ _ => (f - g).norm_coe_le_norm _)
    · simpa [integral_sub (int f) (int g)] using norm_integral_le_of_norm_le_const (μ := volume) (.of_forall (f - g).norm_coe_le_norm)
  refine closure_minimal (fun f m => ?_) closed (span_mFourier_closure_eq_top.ge (Submodule.mem_top (x := f)))
  induction m using Submodule.span_induction with
  | zero => simp [tendsto_const_nhds]
  | add f g _ _ a b => simpa [expect_add_distrib, integral_add (int f) (int g)] using Tendsto.add a b
  | smul c f _ a => simpa [← mul_expect, integral_const_mul] using Tendsto.const_mul c a
  | mem f m =>
    obtain ⟨h, rfl⟩ := m
    obtain rfl | n := eq_or_ne h 0
    · simp [mFourier_zero, tendsto_const_nhds]
    obtain ⟨j, k⟩ := Function.ne_iff.1 n
    have : ∫ x, mFourier h x = 0 := (integral_fintype_prod_volume_eq_prod _).trans
      (prod_eq_zero (mem_univ j) (integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index k one_pos)))
    simpa [this] using H h n

theorem eventually_cell (a : κ → ZMod M) {c : ℝ} (h : (Fintype.card (κ → ZMod M) : ℝ)⁻¹ < c) :
    ∀ᶠ i in l, #{ω | (fun j => digit M (φ i ω j)) = a} ≤ c * Fintype.card (Ω i) := by
  have : volume (Metric.closedBall (fun j => toAddCircle (a j)) (2⁻¹ / M)) < .ofReal c := by
    rw [volume_pi_closedBall _ (by positivity)]
    simp only [AddCircle.volume_closedBall, prod_const]
    rw [← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    simpa [← mul_div_assoc, Nat.cast_inv_le_one] using h
  simp only [(isCompact_closedBall ..).measure_eq_biInf_integral_hasCompactSupport, iInf_lt_iff] at this
  obtain ⟨f, cf, -, one, pos, lt⟩ := this
  have t : Tendsto (fun i => 𝔼 ω, f (φ i ω)) l (𝓝 (∫ x, f x)) :=
    tendsto_ofReal_iff.1 (by push_cast [← integral_complex_ofReal]; exact weyl H ⟨fun x => f x, by fun_prop⟩)
  filter_upwards [t.eventually_le_const (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1] with i k
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)] at k
  rw [natCast_card_filter]; refine (sum_le_sum fun ω _ => ?_).trans k
  split_ifs with e
  exacts [(one ((dist_pi_le_iff (by positivity)).2 fun j => e ▸ dist_digit M _)).ge, pos _]

theorem eventually_uniform (d : ∀ᶠ i in l, Fintype.card (κ → ZMod M) ∣ Fintype.card (Ω i)) :
    ∀ᶠ i in l, ∃ g : Ω i → κ → ZMod M, Uniform g ∧ ∀ ω j, dist (φ i ω j) (toAddCircle (g ω j)) ≤ 2 / M := by
  filter_upwards [d, eventually_all.2 fun a => eventually_cell M H a (lt_add_of_pos_right _ (pow_pos (a := (Fintype.card (κ → ZMod M) : ℝ)⁻¹)
    (by positivity) 2))] with i d h
  have gen : AddSubmonoid.closure {a : κ → ZMod M | ∀ j, ‖toAddCircle (a j)‖ ≤ 1 / M} = ⊤ := top_unique fun a _ => by
    rw [← univ_sum_single a]; refine sum_mem fun j _ => ?_
    rw [← (a j).natCast_zmod_val, ← nsmul_one (a j).val, Pi.single_smul]
    refine nsmul_mem (AddSubmonoid.subset_closure fun k => ?_) _
    rw [Pi.single_apply]; split
    · rw [← Nat.cast_one (R := ZMod M), ZMod.toAddCircle_natCast]; exact QuotientAddGroup.norm_mk_le_norm.trans (by simp)
    · simp
  obtain ⟨g, u, m⟩ := exists_uniform (by simp) gen d (fun ω j => digit M (φ i ω j)) (by convert h)
  refine ⟨g, u, fun ω j => (dist_triangle_right _ _ (toAddCircle (digit M (φ i ω j)))).trans ?_⟩
  refine (add_le_add (dist_digit M _) (d := (1 / M : ℝ)) (by simpa [dist_eq_norm] using m ω j)).trans ?_
  rw [← add_div]; gcongr; norm_num

end

variable {A : Type} [AddCommGroup A] {Ψ : AddSubmonoid (A →+ UnitAddCircle)}

/-- `∑ i, if ω i then i.1.1 else 0`, as used in `Theta.Marks.expect_list`, `Theta.Marks.eventually_list`. -/
def list (S : Finset (Ψ × ℕ)) (ω : S → Bool) : Ψ := ∑ i, if ω i then i.1.1 else 0

theorem expect_list (S : Finset (Ψ × ℕ)) (z : A) :
    𝔼 ω, (((list S ω).1 z).toCircle : ℂ) = ∏ i ∈ S, (((i.1.1 z).toCircle : ℂ) + 1) / 2 := by
  have e (s : Finset S) (f : S → Ψ) : (((∑ i ∈ s, f i).1 z).toCircle : ℂ) = ∏ i ∈ s, (((f i).1 z).toCircle : ℂ) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ h => rw [sum_cons, prod_cons, ← h]; simp [AddCircle.toCircle_add]
  simp only [list, e, Fintype.expect_eq_sum_div_card]
  rw [← Fintype.prod_sum fun (i : S) (b : Bool) => (((if b then i.1.1 else 0).1 z).toCircle : ℂ), ← S.prod_coe_sort]
  simp

variable [TopologicalSpace A] (cont : ∀ ψ ∈ Ψ, Continuous ψ) (sep : ∀ z ≠ 0, ∃ ψ ∈ Ψ, ψ z ≠ 0)
include cont sep

theorem eventually_list {W : Set A} (c : IsCompact W) (n : 0 ∉ W) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ S : Finset (Ψ × ℕ) in atTop, ∀ z ∈ W, ‖𝔼 ω, (((list S ω).1 z).toCircle : ℂ)‖ < δ := by
  let f (ψ : Ψ) z := ‖(((ψ.1 z).toCircle : ℂ) + 1) / 2‖
  have le ψ z : f ψ z ≤ 1 := by simpa [f, div_le_one, one_add_one_eq_two] using norm_add_le ((ψ.1 z).toCircle : ℂ) 1
  have mono : Monotone fun S : Finset (Ψ × ℕ) => {z | ∏ i ∈ S, f i.1 z < δ} := fun S T h z k =>
    (prod_le_prod_of_subset_of_le_one₀ h (fun _ _ => norm_nonneg _) fun _ _ _ => le ..).trans_lt k
  obtain ⟨S, h⟩ := c.elim_directed_cover _ (fun S => isOpen_lt (continuous_finsetProd _ fun i _ => by
    have := AddCircle.continuous_toCircle.comp (cont _ i.1.2)
    exact (((continuous_subtype_val.comp this).add continuous_const).div_const _).norm) continuous_const) (fun z m => by
      obtain ⟨ψ, k, e⟩ := sep z fun e => n (e ▸ m)
      have : f ⟨ψ, k⟩ z < 1 := by
        have := (norm_midpoint_lt_iff (x := ((ψ z).toCircle : ℂ)) (y := 1) (by simp)).2 fun h =>
          e (AddCircle.injective_toCircle one_ne_zero (Circle.ext (by simpa using h)))
        rw [norm_smul] at this; simpa [f, div_eq_inv_mul] using this
      obtain ⟨N, h⟩ := exists_pow_lt_of_lt_one p this
      exact Set.mem_iUnion.2 ⟨{⟨ψ, k⟩} ×ˢ range N, by simpa⟩) mono.directed_le
  filter_upwards [eventually_ge_atTop S] with T l z m
  rw [expect_list, norm_prod]; exact mono l (h m)

theorem eventually_registers [IsTopologicalAddGroup A] {X : Type} [TopologicalSpace X] {W : Set X} (c : IsCompact W) {w : X → κ → A}
    (cw : ∀ j, Continuous (w · j)) (free : ∀ x (h : κ → ℤ), ∑ j, h j • w x j = 0 → h = 0) (T : ℕ) :
    ∀ᶠ S : Finset (Ψ × ℕ) in atTop, ∀ x ∈ W, ∃ g : (S → Bool) → κ → ZMod (2 ^ T), Uniform g ∧
      ∀ ω j, dist ((list S ω).1 (w x j)) (toAddCircle (g ω j)) ≤ 2 / (2 ^ T : ℕ) := by
  refine eventually_prod_principal_iff.1 (eventually_uniform (2 ^ T) (l := atTop ×ˢ 𝓟 W)
    (φ := fun (i : Finset (Ψ × ℕ) × X) ω j => (list i.1 ω).1 (w i.2 j)) (fun h n => ?_) ?_)
  · refine Metric.tendsto_nhds.2 fun δ p => eventually_prod_principal_iff.2 ?_
    filter_upwards [eventually_list cont sep (c.image (continuous_finsetSum univ fun j _ => (cw j).zsmul (h j)))
      (fun ⟨x, _, e⟩ => n (free x h e)) p] with S k x m
    rw [dist_zero_right]; convert k _ ⟨x, m, rfl⟩ with ω
    simp only [mFourier, ContinuousMap.coe_mk]
    induction (univ : Finset κ) using Finset.cons_induction with
    | empty => simp
    | cons i s _ h => rw [sum_cons, prod_cons, h]; simp [AddCircle.toCircle_add]
  · filter_upwards [(tendsto_card_atTop_atTop.comp tendsto_fst).eventually_ge_atTop (T * Fintype.card κ)] with i h
    simpa [← pow_mul] using pow_dvd_pow 2 h

end GaussianFoundations.Theta.Marks
