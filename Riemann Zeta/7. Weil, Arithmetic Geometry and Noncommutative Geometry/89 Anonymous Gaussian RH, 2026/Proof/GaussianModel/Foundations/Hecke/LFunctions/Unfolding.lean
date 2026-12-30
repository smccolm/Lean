-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.GammaKernel
import GaussianModel.Foundations.Hecke.LFunctions.EulerProduct

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]

theorem hasSum_pairs {B C : Type*} {f : B × C → V} {n : B × C → ℝ} {N : B → ℝ} {S : B → V} (le : ∀ i, ‖f i‖ ≤ n i)
    (a : ∀ b, HasSum (fun c => n (b, c)) (N b)) (s : Summable N) (h : ∀ b, HasSum (fun c => f (b, c)) (S b)) :
    HasSum f (∑' b, S b) := by
  have := (((summable_prod_of_nonneg fun i => (norm_nonneg _).trans (le i)).2
    ⟨fun b => (a b).summable, s.congr fun b => (a b).tsum_eq.symm⟩).of_norm_bounded le).hasSum
  rwa [(this.prod_fiberwise h).tsum_eq]

omit [CompleteSpace V] in
theorem hasSum_punctured {I A : Type*} {j : I → A} {a : A} (inj : Function.Injective j) (r : Set.range j = {a}ᶜ) {f : A → V}
    {S} (h : HasSum (fun i => f (j i)) S) : HasSum f (f a + S) := by
  have := inj.hasSum_range_iff.2 h
  rw [r] at this
  exact (hasSum_singleton a f).add_compl this

variable {E Λ : Type*} [NormedAddCommGroup E] [Countable Λ] [MeasurableSpace E] [BorelSpace E] {e : Λ → E} {D : Set E}
  {μ : Measure E} [μ.IsAddRightInvariant]

theorem Tiles.hasSum_copies [NormedSpace ℝ V] (h : Tiles e D) (T : Type*) [Finite T] {g : E → V} (i : Integrable g μ) :
    HasSum (fun n : T × Λ => ∫ x in D, g (x + e n.2) ∂μ) (Nat.card T • ∫ x, g x ∂μ) := by
  rw [← tsum_const]
  refine hasSum_pairs (n := fun n => ∫ x in D, ‖g (x + e n.2)‖ ∂μ) (N := fun _ => ∫ x, ‖g x‖ ∂μ)
    (fun _ => norm_integral_le_integral_norm _) (fun _ => ?_) .of_finite fun _ => ?_ <;> dsimp only
  exacts [h.hasSum i.norm, h.hasSum i]

theorem Tiles.hasSum_family [NormedSpace ℝ V] (h : Tiles e D) (T : Type*) [Finite T] {B : Type*} {g : B → E → V}
    (i : ∀ b, Integrable (g b) μ) (s : Summable fun b => ∫ x, ‖g b x‖ ∂μ) :
    HasSum (fun n : B × T × Λ => ∫ x in D, g n.1 (x + e n.2.2) ∂μ) (∑' b, Nat.card T • ∫ x, g b x ∂μ) := by
  refine hasSum_pairs (n := fun n => ∫ x in D, ‖g n.1 (x + e n.2.2)‖ ∂μ) (fun _ => norm_integral_le_integral_norm _)
    (fun b => ?_) (s.const_smul (Nat.card T)) fun b => ?_ <;> dsimp only
  exacts [h.hasSum_copies T (i b).norm, h.hasSum_copies T (i b)]

omit [μ.IsAddRightInvariant] in
theorem Tiles.reflect [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {L : AddSubgroup E} [Countable L]
    (h : Tiles (Subtype.val : L → E) D) {g : E → ℂ} (p : ∀ l ∈ L, ∀ x, g (x + l) = g x) (c : E) :
    ∫ x in D, g (c - x) ∂μ = ∫ x in D, g x ∂μ := by
  have a : IsAddFundamentalDomain L D μ := .mk' h.1.nullMeasurableSet fun x =>
    ((Equiv.neg L).existsUnique_congr fun l => by simp [AddSubgroup.vadd_def, neg_add_eq_sub]).1 (h.2 x)
  have b : IsAddFundamentalDomain L ((c - ·) ⁻¹' D) μ := .mk' (measurable_id.const_sub c h.1).nullMeasurableSet fun x => by
    simpa [AddSubgroup.vadd_def, sub_add_eq_sub_sub_swap] using h.2 (c - x)
  rw [a.setIntegral_eq b (f := g) fun l x => (add_comm x l ▸ p l l.2 x :),
    ← (μ.measurePreserving_sub_left c).setIntegral_preimage_emb (measurableEmbedding_subLeft c) g]
  simp [Set.preimage_preimage]

end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations.Statement.Hecke
open NumberField Units dirichletUnitTheorem Complex ComplexConjugate MeasureTheory HeckeCharacters₂ Ideal
open ClassGroup (mk0)
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {D : Set (logSpace K)} {a : 𝓞 K} {𝔞 : Ideal (𝓞 K)}

variable (K) in
theorem exists_tile : ∃ D, Tiles (Subtype.val : unitLattice K → _) D ∧ Bornology.IsBounded D := by
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ
  refine ⟨_, ⟨ZSpan.fundamentalDomain_measurableSet b, fun x => ?_⟩, ZSpan.fundamentalDomain_isBounded b⟩
  have := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  rw [Module.Basis.ofZLatticeBasis_span] at this
  exact ((Equiv.neg _).existsUnique_congr fun l => by simp [Submodule.vadd_def, add_comm]).1 this

theorem sum_log_eq_log_absNorm (h : a ≠ 0) : ∑ v, lg (a : K) v = Real.log (span {a}).absNorm := by
  rw [← Rat.cast_natCast, absNorm_span, ← InfinitePlace.prod_eq_abs_norm, Real.log_prod (by simp [h])]
  simp [lg]

theorem join_add (h : a ≠ 0) (y x) :
    join y x + lg (a : K) = join (y + Real.log (span {a}).absNorm) (x + res (lg (a : K))) := by
  rw [← join_res (join y x + _)]; simp only [Pi.add_apply, Finset.sum_add_distrib, sum_join, sum_log_eq_log_absNorm h, map_add, res_join]

theorem join_unit (u : (𝓞 K)ˣ) (y x) : join y x + lg (u.1 : K) = join y (x + logEmbedding K (.ofMul u)) := by
  rw [join_add u.ne_zero, span_singleton_eq_top.2 u.isUnit]; simp only [absNorm_top, Nat.cast_one, Real.log_one, add_zero]; rfl

theorem summand_mul (h : a ≠ 0) (x) (b : 𝓞 K) :
    ψ.fin (a * b) * ψ.bell x (a * b :) = ψ.χ (span {a}) * (ψ.fin b * ψ.bell (x + lg (a : K)) b) := by
  rw [← ψ.fin_mul_arch h, fin_mul]; push_cast; rw [ψ.bell_mul x (by simpa using h)]; ring

theorem theta_periodic (𝔞 y) (l) (m : l ∈ unitLattice K) (x) : ψ.theta 𝔞 (join y (x + l)) = ψ.theta 𝔞 (join y x) := by
  obtain ⟨u, rfl⟩ : ∃ u, logEmbedding K (.ofMul u) = l := m.imp fun _ => And.right
  refine .trans (tsum_congr fun b => ?_) ((MulAction.toPerm u : Equiv.Perm 𝔞).tsum_eq _)
  refine .trans ?_ (ψ.summand_mul u.ne_zero _ b).symm
  rw [join_unit, span_singleton_eq_top.2 u.isUnit, χ_top, one_mul]

theorem summable_exp {s : ℂ} (h : 1 < s.re) : Summable fun 𝔞 => ψ.χ 𝔞 * exp (-s * Real.log 𝔞.absNorm) :=
  (ψ.summable_term h).congr fun _ => ψ.term_eq

theorem summable_abs {σ : ℝ} (h : 1 < σ) : Summable fun 𝔞 => ‖ψ.χ 𝔞‖ * Real.exp (-σ * Real.log 𝔞.absNorm) :=
  (ψ.summable_exp (s := σ) h).norm.congr fun _ => by simp only [norm_mul, norm_exp, re_mul_ofReal, neg_re, ofReal_re]

variable (T : Tiles (Subtype.val : unitLattice K → _) D)
include T

theorem integral_theta (bd : Bornology.IsBounded D) (𝔞 : (Ideal (𝓞 K))⁰) (y : ℝ) :
    ∫ x in D, ψ.theta 𝔞 (join y x) = (∫ x in D, ψ.fin 0 * ψ.bell (join y x) 0) + ψ.χ 𝔞 * Nat.card (torsion K) *
      ∑' 𝔟 : mk0 ⁻¹' {(mk0 𝔞)⁻¹}, ψ.χ 𝔟 * ψ.kernel (y + Real.log 𝔞.1.absNorm + Real.log 𝔟.1.1.absNorm) := by
  let B := mk0 ⁻¹' {(mk0 𝔞)⁻¹}
  choose gen ne e using fun 𝔟 : B => ClassGroup.mk0_eq_mk0_inv_iff.1 𝔟.2
  choose sec hs using fun l : unitLattice K => show ∃ u, logEmbedding K (.ofMul u) = l from l.2.imp fun _ => And.right
  let u (i : torsion K × unitLattice K) : (𝓞 K)ˣ := i.1 * sec i.2
  have lu (i) : logEmbedding K (.ofMul (u i)) = i.2 := by simp [u, hs, logEmbedding_eq_zero_iff.2 i.1.2]
  have sp (i : B × _) : span {gen i.1 * u i.2} = i.1 * 𝔞 := by rw [span_singleton_mul_right_unit (u _).isUnit, e]
  let j (i : B × _) : 𝔞.1 := ⟨gen i.1 * u i.2, le_of_dvd (Dvd.intro_left _ (sp i).symm) (mem_span_singleton_self _)⟩
  have inj : Function.Injective j := by
    rintro ⟨b, i⟩ ⟨c, k⟩ h
    have h : gen b * u i = gen c * u k := congrArg Subtype.val h
    obtain rfl : b = c := Subtype.ext (Subtype.ext (mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero 𝔞)
      ((sp (b, i)).symm.trans (h ▸ sp (c, k)))))
    have h := Units.ext (mul_left_cancel₀ (ne b) h)
    have : i.2 = k.2 := Subtype.ext (by rw [← lu, h, lu])
    exact congrArg _ (Prod.ext (by simpa [u, this] using h) this)
  have r : Set.range j = {0}ᶜ := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun i => by simp [j, ne]) fun a h => ?_
    have h : a.1 ≠ 0 := by simpa using h
    obtain ⟨𝔟, f⟩ := exists_eq_mul_left_of_dvd (dvd_span_singleton.2 a.2)
    let b : B := ⟨⟨𝔟, mem_nonZeroDivisors_of_ne_zero (ne_bot_of_mul f.symm h).1⟩, ClassGroup.mk0_eq_mk0_inv_iff.2 ⟨_, h, f.symm⟩⟩
    obtain ⟨w, k⟩ := span_singleton_eq_span_singleton.1 ((e b).symm.trans f.symm)
    let l : unitLattice K := ⟨logEmbedding K (.ofMul w), _, trivial, rfl⟩
    exact ⟨⟨b, ⟨w / sec l, logEmbedding_eq_zero_iff.1 (by simp [hs, l])⟩, l⟩, by simp only [j, u, div_mul_cancel, k]⟩
  let g (b : B) (x) := ψ.χ 𝔞 * (ψ.χ b * ψ.bell (join (y + Real.log 𝔞.1.absNorm + Real.log b.1.1.absNorm) x) 1)
  let g' (b : B) (x) := g b (x + res (lg (gen b : K)))
  have val (i x) : ψ.fin (j i) * ψ.bell (join y x) (j i).1 = g' i.1 (x + i.2.2) := by
    rw [show (j i).1 = u i.2 * (gen i.1 * 1) by simp [j, mul_comm], ψ.summand_mul (u _).ne_zero, ψ.summand_mul (ne _),
      join_unit, lu, join_add (ne _), ← e, span_singleton_eq_top.2 (u _).isUnit, map_mul, map_mul, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 (absNorm_ne_zero_of_nonZeroDivisors _))
        (Nat.cast_ne_zero.2 (absNorm_ne_zero_of_nonZeroDivisors _))]
    simp only [g', g, χ_top, fin_one, map_one]; ring_nf
  obtain ⟨G, iG, le⟩ := ψ.bell_le two_pos
  have le (b x) : ‖g b x‖ ≤ ‖ψ.χ 𝔞‖ * Real.exp (-2 * (y + Real.log 𝔞.1.absNorm)) *
      (‖ψ.χ b‖ * Real.exp (-2 * Real.log b.1.1.absNorm)) * G x :=
    (norm_mul_le_of_le le_rfl (norm_mul_le_of_le le_rfl (le ..))).trans_eq (by rw [mul_add, Real.exp_add]; ring)
  have i (b) : Integrable (g' b) := Integrable.comp_add_right ((iG.const_mul _).mono'
    ((((ψ.continuous_bell 1).comp (.prodMk_right _)).aestronglyMeasurable.const_mul _).const_mul _) (.of_forall (le b))) _
  have s : Summable fun b => ∫ x, ‖g' b x‖ := by
    have S := (ψ.summable_abs one_lt_two).comp_injective (i := fun b : B => b.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    refine ((S.mul_left (‖ψ.χ 𝔞‖ * Real.exp (-2 * (y + Real.log 𝔞.1.absNorm)))).mul_right (∫ x, G x)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun b => ?_
    rw [← integral_const_mul]
    exact (integral_add_right_eq_self (‖g b ·‖) _).trans_le
      (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (iG.const_mul _) (.of_forall (le b)))
  have A := hasSum_punctured (f := fun a : 𝔞.1 => ∫ x in D, ψ.fin a * ψ.bell (join y x) a.1) inj r
    ((T.hasSum_family (torsion K) i s).congr_fun fun i => by simp only [val])
  have N := hasSum_punctured (f := fun a : 𝔞.1 => ∫ x in D, ‖ψ.fin a * ψ.bell (join y x) a.1‖) inj r
    ((T.hasSum_family (torsion K) (fun b => (i b).norm) (by simpa only [norm_norm] using s)).congr_fun fun i => by simp only [val])
  have : Countable (𝓞 K) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  refine ((hasSum_integral_of_summable_integral_norm (fun a => ?_) N.summable).unique A).trans ?_
  · exact ((((ψ.continuous_bell _).comp (.prodMk_right y)).continuousOn.integrableOn_compact bd.isCompact_closure).mono_set
      subset_closure).const_mul _
  simp only [g', integral_add_right_eq_self (g _), ← tsum_mul_left]
  congr 2; ext b; simp only [g, integral_const_mul, kernel]; ring

theorem integral_reflect {g : logSpace K → ℂ} (p : ∀ l ∈ unitLattice K, ∀ x, g (x + l) = g x) (c) :
    ∫ x in D, g (c - x) = ∫ x in D, g x :=
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  Tiles.reflect (L := (unitLattice K).toAddSubgroup) T p c

omit T in
theorem bell_zero (t : ψ.t w₀ = 0) (y x) : ψ.bell (join y x) 0 = ψ.bell (join 0 x) 0 := by
  simp [bell, Harmonic.bell, Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ (K := K)), t]

theorem constant_eq (t : ψ.t w₀ = 0) (h : a ≠ 0) :
    ψ.χ (span {a}) * ∫ x in D, ψ.fin 0 * ψ.bell (join 0 x) 0 = ∫ x in D, ψ.fin 0 * ψ.bell (join 0 x) 0 := by
  let Z (x) := ψ.fin 0 * ψ.bell (join 0 x) 0
  have e {a : 𝓞 K} (h : a ≠ 0) (x) : Z x = ψ.χ (span {a}) * Z (x + res (lg (a : K))) := by
    have := ψ.summand_mul h (join 0 x) 0
    rwa [mul_zero, join_add h, show ((0 : 𝓞 K) : K) = 0 from rfl, ψ.bell_zero t (_ + _)] at this
  have R := integral_reflect T (g := Z) fun l m x => by
    obtain ⟨u, rfl⟩ : ∃ u, logEmbedding K (.ofMul u) = l := m.imp fun _ => And.right
    rw [e u.ne_zero x, span_singleton_eq_top.2 u.isUnit, χ_top, one_mul]; rfl
  refine .trans ?_ (R 0)
  rw [← R (res (lg (a : K))), ← integral_const_mul]
  congr; ext x; rw [e h (0 - x), zero_sub, neg_add_eq_sub]

omit T

/-- `∑' 𝔟 : Ideal (𝓞 K), ψ.χ 𝔟 * ψ.kernel (y + Real.log 𝔟.absNorm)`, as used in `Statement.Hecke.smooth_law`, `Statement.Hecke.exists_classes`. -/
def smooth (y : ℝ) : ℂ := ∑' 𝔟 : Ideal (𝓞 K), ψ.χ 𝔟 * ψ.kernel (y + Real.log 𝔟.absNorm)

theorem exists_classes (t : ψ.t w₀ = 0) : ∃ (D : Set (logSpace K)) (c : ℂ), Tiles (Subtype.val : unitLattice K → _) D ∧
    (c ≠ 0 → ψ.IsPower 0 ∧ ψ.order w₀ = 0) ∧ ∀ r : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰, (∀ i, IsCoprime (r i).1 ψ.𝔪) →
      Function.Bijective (mk0 ∘ r) → ∀ y, ∑ i, conj (ψ.χ (r i)) *
        ∫ x in D, ψ.theta (r i) (join (y - Real.log (r i).1.absNorm) x) = Nat.card (torsion K) * (c + ψ.smooth y) := by
  obtain ⟨D, T, bd⟩ := exists_tile K
  let c := ∫ x in D, ψ.fin 0 * ψ.bell (join 0 x) 0
  have w : (Nat.card (torsion K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨D, (if ψ.IsPower 0 then ∑ _i : ClassGroup (𝓞 K), c else 0) / Nat.card (torsion K), T, fun h => ?_, fun r cop bij y => ?_⟩
  · contrapose! h
    refine div_eq_zero_iff.2 (.inl (ite_eq_right_iff.2 fun p => ?_))
    have this (x) : ψ.bell x 0 = 0 := mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ w₀) (by simp [harmonic, h p]))
    simp [c, this]
  have ne (i) : (r i).1 ≠ ⊥ := nonZeroDivisors.coe_ne_zero _
  have u (i) : conj (ψ.χ (r i)) * ψ.χ (r i) = 1 := by simp [conj_mul', ψ.norm_eq _ (ne i) (cop i)]
  simp only [ψ.integral_theta T bd, sub_add_cancel, ψ.bell_zero t (_ - _), mul_add, Finset.sum_add_distrib, mul_div_cancel₀ _ w]
  congr 1
  · split_ifs with p
    · exact Finset.sum_congr rfl fun i _ => by simp [p _ (ne i) (cop i), c]
    contrapose! p
    intro 𝔟 hb _
    let b : (Ideal (𝓞 K))⁰ := ⟨𝔟, mem_nonZeroDivisors_of_ne_zero hb⟩
    have key (b : (Ideal (𝓞 K))⁰) : ∑ i, conj (ψ.χ (r i)) * c = ψ.χ b * ∑ i, ψ.χ (r i) * c := by
      let e := Equiv.ofBijective _ bij
      let f := e.trans ((Equiv.mulRight (mk0 b)).trans ((Equiv.inv _).trans e.symm))
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv f _ _ fun i => ?_
      obtain ⟨a, h, k⟩ := (ClassGroup.mk0_eq_mk0_inv_iff (I := r (f i)) (J := r i * b)).1 ((e.apply_symm_apply _).trans (by simp [e]))
      have : _ * c = c := ψ.constant_eq T t h
      simp only [← k, Submonoid.coe_mul, map_mul] at this
      linear_combination -conj (ψ.χ (r i)) * this + ψ.χ b * ψ.χ (r (f i)) * c * u i
    have k := key 1
    rw [Submonoid.coe_one, map_one, one_mul] at k
    exact ((mul_eq_right₀ p).1 (k ▸ (key b).symm)).trans (cpow_zero _).symm
  simp only [← mul_assoc, u, one_mul, ← Finset.mul_sum]
  have := ((Subtype.val_injective (p := (· ∈ (Ideal (𝓞 K))⁰)).hasSum_iff fun 𝔟 h => by
    simp [show 𝔟 = ⊥ by simpa using h]).2
    ((ψ.decays_kernel two_pos).summable (ψ.summable_abs one_lt_two) y).hasSum).tsum_fiberwise mk0
  exact congrArg _ (((inv_bijective.comp bij).sum_comp _).trans ((hasSum_fintype _).unique this) :)

theorem level_pos : 0 < ψ.level := mul_pos (Int.natAbs_pos.2 (discr_ne_zero K)) ψ.absNorm_pos

theorem smooth_law (p : ψ.Primitive) (t : ψ.t w₀ = 0) : ∃ W c : ℂ, (c ≠ 0 → ψ.IsPower 0 ∧ ψ.order w₀ = 0) ∧
    ∀ y : ℝ, c + ψ.smooth y = W / Real.exp y * conj (c + ψ.smooth (-y - Real.log ψ.level)) := by
  obtain ⟨W, law⟩ := ψ.theta_law p
  obtain ⟨D, c, T, pole, H⟩ := ψ.exists_classes t
  have ex (𝔞 : (Ideal (𝓞 K))⁰) : ∃ 𝔟 : (Ideal (𝓞 K))⁰, IsCoprime 𝔟.1 ψ.𝔪 ∧ mk0 𝔞 = (mk0 𝔟)⁻¹ := by
    obtain ⟨a, 𝔟, h, -, c, e⟩ := exists_partner (nonZeroDivisors.coe_ne_zero 𝔞) (coprime_top _) ψ.ne_bot le_top
    exact ⟨⟨𝔟, mem_nonZeroDivisors_of_ne_zero (ne_bot_of_mul e h).2⟩, c, ClassGroup.mk0_eq_mk0_inv_iff.2 ⟨a, h, e⟩⟩
  choose i cop e using ex
  have N : (ψ.𝔪 * diff K).absNorm = ψ.level := by rw [map_mul, absNorm_differentIdeal K, level, mul_comm]
  let q : (Ideal (𝓞 K))⁰ := ⟨ψ.𝔪 * diff K, absNorm_pos_iff_mem_nonZeroDivisors.1 (N ▸ ψ.level_pos)⟩
  obtain ⟨r, rc, re⟩ : ∃ r : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰, (∀ k, IsCoprime (r k).1 ψ.𝔪) ∧ ∀ k, mk0 (r k) = k :=
    ⟨fun k => i (Function.surjInv ClassGroup.mk0_surjective k⁻¹), fun _ => cop _, fun k => inv_injective <| by
      rw [← e, Function.surjInv_eq ClassGroup.mk0_surjective]⟩
  have H' := H (fun k => i (q * r k)) (fun _ => cop _) (Finite.injective_iff_bijective.1 fun a b h => by
    simpa [← e, re] using congrArg (·⁻¹) h)
  refine ⟨W, c, pole, fun y => mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := torsion K)).ne') ?_⟩
  rw [← H r rc (by simp [Function.comp_def, re]), mul_left_comm, ← conj_natCast, ← map_mul, ← H',
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨δ, h, f⟩ := ClassGroup.mk0_eq_mk0_inv_iff.1 (e (q * r k))
  have pos (𝔞 : (Ideal (𝓞 K))⁰) : (0 : ℝ) < 𝔞.1.absNorm := mod_cast absNorm_pos_of_nonZeroDivisors 𝔞
  have j (x) : -join (y - Real.log (r k).1.absNorm) x - lg (δ : K) =
      join (-y - Real.log ψ.level - Real.log (i (q * r k)).1.absNorm) (-res (lg (δ : K)) - x) := by
    rw [← join_res (-_ - _)]
    simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_join, sum_log_eq_log_absNorm h, map_sub, map_neg,
      res_join, ← f, Submonoid.coe_mul, map_mul, Nat.cast_mul]
    rw [Real.log_mul (mul_pos (pos _) (pos _)).ne' (pos _).ne', Real.log_mul (pos _).ne' (pos _).ne', N]
    congr 1 <;> abel
  have L (x) : ψ.theta _ _ = _ := (law h ((mul_assoc ..).symm.trans f) (rc k) (cop _) (join (y - Real.log (r k).1.absNorm) x)).tsum_eq
  simp only [L, j, sum_join, integral_div, integral_const_mul, integral_conj, Real.exp_sub, Real.exp_log (pos _)]
  rw [integral_reflect T (g := fun x => ψ.theta _ (join _ x)) (ψ.theta_periodic _ _), map_mul, conj_conj,
    ← inv_eq_conj (ψ.norm_eq _ (nonZeroDivisors.coe_ne_zero _) (rc k))]
  have := ψ.ne_zero_iff.2 ⟨nonZeroDivisors.coe_ne_zero _, rc k⟩
  have : ((r k).1.absNorm : ℂ) ≠ 0 := mod_cast (pos _).ne'
  push_cast; field_simp

end GaussianFoundations.Statement.Hecke
