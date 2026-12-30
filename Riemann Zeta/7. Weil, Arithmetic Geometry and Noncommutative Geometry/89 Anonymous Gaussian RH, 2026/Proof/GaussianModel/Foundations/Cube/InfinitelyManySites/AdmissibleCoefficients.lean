-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.LargeMatrices
import GaussianModel.Foundations.CostComplexityMeasures.Defs

noncomputable section
namespace GaussianFoundations.Cube
open NumberField IsDedekindDomain Filter GaussianFoundations.Cost Matrix
open scoped Nat

variable {K s β : Type} [Field K] [Fintype s] [DecidableEq s] [Fintype β] [DecidableEq β]

/-- Construction for admissible coefficients used in `Cube.onSite_one`, `Cube.onSite_add`. -/
def onSite (x : s) (a : Matrix β β K) : Matrix (s → β) (s → β) K :=
  .of fun i j => if Function.update i x (j x) = j then a (i x) (j x) else 0

variable (K β) in
/-- Construction for admissible coefficients used in `Cube.moveIndex_id`, `Cube.moveIndex_comp`. -/
def moveIndex (σ : s → s) : Matrix (s → β) (s → β) K := .of fun i j => if i ∘ σ = j then 1 else 0

theorem onSite_mulVec (x : s) (a : Matrix β β K) (f i) :
    (onSite x a *ᵥ f) i = ∑ b, a (i x) b * f (Function.update i x b) :=
  (Fintype.sum_of_injective _ (Function.update_injective i x) _ _
    (fun j h => by simp [onSite, show _ ≠ j from fun e => h ⟨j x, e⟩]) (by simp [onSite])).symm

theorem moveIndex_mulVec (σ : s → s) (f i) : (moveIndex K β σ *ᵥ f) i = f (i ∘ σ) := by
  simp [moveIndex, mulVec, dotProduct]

omit [DecidableEq β] in
private theorem ext' {a b : Matrix β β K} (h : ∀ f i, (a *ᵥ f) i = (b *ᵥ f) i) : a = b :=
  ext_iff_mulVec.2 fun f => funext (h f)

theorem onSite_one (x : s) : onSite x (1 : Matrix β β K) = 1 := ext' (by simp [onSite_mulVec, one_apply])
theorem onSite_add (x : s) (a b : Matrix β β K) : onSite x (a + b) = onSite x a + onSite x b :=
  ext' (by simp [onSite_mulVec, add_mulVec, add_mul, Finset.sum_add_distrib])
theorem onSite_mul (x : s) (a b : Matrix β β K) : onSite x (a * b) = onSite x a * onSite x b := ext' fun f i => by
  simp only [← mulVec_mulVec, onSite_mulVec, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem onSite_comm {x y : s} (h : x ≠ y) (a b : Matrix β β K) : onSite x a * onSite y b = onSite y b * onSite x a :=
  ext' fun f i => by
    simp only [← mulVec_mulVec, onSite_mulVec, Function.update_of_ne h, Function.update_of_ne h.symm,
      Function.update_comm h, Finset.mul_sum, mul_left_comm (a _ _)]
    exact Finset.sum_comm
theorem moveIndex_id : moveIndex K β (id : s → s) = 1 := ext' (by simp [moveIndex_mulVec])
theorem moveIndex_comp (σ τ : s → s) : moveIndex K β (σ ∘ τ) = moveIndex K β σ * moveIndex K β τ :=
  ext' fun f i => by simp only [← mulVec_mulVec, moveIndex_mulVec]; rfl
theorem moveIndex_onSite (σ : Equiv.Perm s) (x : s) (a : Matrix β β K) :
    moveIndex K β σ * onSite x a = onSite (σ x) a * moveIndex K β σ := ext' fun f i => by
  simp only [← mulVec_mulVec, moveIndex_mulVec, onSite_mulVec, Function.update_comp_eq_of_injective _ σ.injective]; rfl

variable [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- Construction for admissible coefficients used in `Cube.one_le_prod`, `Cube.Adm`. -/
def outside : Subring K where
  carrier := {x | ∀ p ∉ S, HeightOneSpectrum.adicAbv K p x ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' h h' p m := (HeightOneSpectrum.isNonarchimedean_adicAbv K p _ _).trans (max_le (h p m) (h' p m))
  mul_mem' h h' p m := by rw [map_mul]; exact (mul_le_of_le_one_left (by positivity) (h p m)).trans (h' p m)

variable (s) in
/-- Construction for admissible coefficients used in `Cube.small`, `Cube.covers`. -/
def Adm : Subring (∀ n, Matrix (s → Fin n !) (s → Fin n !) K) where
  carrier := {a | Admissible a ∧ ∀ n i j, a n i j ∈ outside S}
  zero_mem' := ⟨.of_zero_one (by simp), by simp⟩
  one_mem' := ⟨.of_zero_one fun n i j => by rw [Pi.one_apply, one_apply]; split <;> simp,
    fun n i j => by rw [Pi.one_apply, one_apply]; split <;> simp⟩
  neg_mem' h := ⟨h.1.neg, fun n i j => neg_mem (h.2 n i j)⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun n i j => add_mem (h.2 n i j) (h'.2 n i j)⟩
  mul_mem' h h' := ⟨h.1.mul h'.1 (Fintype.card s) fun n => by
      rw [Real.exp_nat_mul]; simp; gcongr; linarith [Real.add_one_le_exp n !],
    fun n i j => sum_mem fun k _ => mul_mem (h.2 n i k) (h'.2 n k j)⟩

variable (s) in
/-- Construction for admissible coefficients used in `Cube.small`, `Cube.covers`. -/
def coeffs : Coeffs K (Adm s S) where
  U := hyperfilter ℕ
  N := Nat.factorial
  tendsto := factorial_tendsto_atTop.mono_left Nat.hyperfilter_le_atTop
  I n := s → Fin n !
  card := ⟨Fintype.card s, .of_forall fun n => by simpa using Nat.one_le_pow _ _ n.factorial_pos⟩
  val a := a.1
  val_one := .of_forall fun _ => rfl
  val_add _ _ := .of_forall fun _ => rfl
  val_mul _ _ := .of_forall fun _ => rfl

/-- Construction for admissible coefficients used in `Cube.small`, `Cube.covers`. -/
def places : (K →+* ℂ) ⊕ S → AbsoluteValue K ℝ := Sum.elim place fun p => HeightOneSpectrum.adicAbv K p.1

theorem one_le_prod {x : K} (h : x ∈ outside S) (h0 : x ≠ 0) : 1 ≤ ∏ p, places S p x := by
  classical
  rw [← prod_abs_eq_one h0, Fintype.prod_sum_type]
  refine mul_le_mul (le_of_eq ?_) ?_ (finprod_nonneg fun _ => by positivity) (by positivity)
  · rw [← Finset.prod_fiberwise (.univ : Finset (K →+* ℂ)) InfinitePlace.mk]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
    exact Finset.prod_congr (by congr!) fun τ m => by rw [← (Finset.mem_filter.1 m).2]; rfl
  have e p : FinitePlace.equivHeightOneSpectrum.symm p x = HeightOneSpectrum.adicAbv K p x := by
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]
  have f := Set.Finite.preimage (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn
    (FinitePlace.hasFiniteMulSupport h0)
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    finprod_eq_prod_of_mulSupport_subset (s := S ∪ f.toFinset) _ fun p hp => by simp_all]
  simp only [e, places, Sum.elim_inr]
  rw [Finset.prod_coe_sort S fun p => HeightOneSpectrum.adicAbv K p x]
  exact Finset.prod_le_prod_of_subset_of_le_one₀ Finset.subset_union_left (fun _ _ => by positivity) fun p _ => h p

open Classical in
/-- Construction for admissible coefficients used in `Cube.sum_part`, `Cube.small`. -/
def part (p : (K →+* ℂ) ⊕ S) : (Spot K → ℝ) →ₗ[ℝ] ℝ :=
  p.elim (fun _ => (Module.finrank ℚ K : ℝ)⁻¹ • .proj none) fun p => .proj (some p.1)

theorem small {a : Adm s S} {D : Spot K →₀ ℝ} (h : SizeLe a.1 D) (p) :
    (coeffs s S).Small (places S p) a (part S p D) := fun b hb => by
  refine Nat.hyperfilter_le_atTop ?_
  obtain τ | p := p; swap; exact h (some p.1) b hb
  have pos := Module.finrank_pos (R := ℚ) (M := K)
  refine (h none (Module.finrank ℚ K * b) ((inv_mul_lt_iff₀ (by positivity)).1 hb)).mono fun n h i j => ?_
  have h := h i j
  rw [mul_assoc, Real.exp_nat_mul] at h
  exact (norm_embedding_le_house _ τ).trans (le_of_pow_le_pow_left₀ pos.ne' (Real.exp_nonneg _) h)

theorem covers : (coeffs s S).Covers (places S) where
  nonempty := inferInstance
  bounded p a := let ⟨D, h⟩ := a.2.1
    ⟨_, small S (D := D) (fun v c l => .of_forall fun n i j => (h v n i j).trans (by gcongr)) p⟩
  integral := ⟨outside S, fun _ => one_le_prod S, fun a => .of_forall a.2.2⟩

theorem eventually_onSite (a : Large K) : ∀ᶠ S in atTop, ∀ (s : Type) [Fintype s] [DecidableEq s] (x : s),
    (fun n => onSite x (a.1 n)) ∈ Adm s S := by
  obtain ⟨D, h⟩ := a.2
  filter_upwards [eventually_ge_atTop D.support.eraseNone] with S hS s _ _ x
  refine ⟨⟨D, fun v n i j => ?_⟩, fun n i j p m => ?_⟩ <;> simp only [onSite, of_apply] <;> split
  exacts [h .., by simp [Real.exp_nonneg], (h (some p) ..).trans (by
    simp [show D (some p) = 0 by simpa using mt (@hS p) m]), by simp]

theorem sizeLe_onSite {a : Large K} {D} (h : SizeLe a.1 D) (x : s) : SizeLe (fun n => onSite x (a.1 n)) D :=
  fun v c l => (h v c l).mono fun n h i j => by simp only [onSite, of_apply]; split <;> simp [h, Real.exp_nonneg]

omit [DecidableEq s] in
theorem sizeLe_moveIndex (σ : s → s) : SizeLe (fun n => moveIndex K (Fin n !) σ) 0 :=
  fun v c (l : 0 < c) => .of_forall fun n i j => by simp only [moveIndex, of_apply]; split <;> simp <;> positivity

/-- Construction for admissible coefficients in terms of `Cube.Adm`, `Cube.moveIndex`. -/
def index (σ : s → s) : Adm s S := ⟨fun n => moveIndex K (Fin n !) σ,
  .of_zero_one fun n i j => by simp only [moveIndex, of_apply]; split <;> simp,
  fun n i j => by simp only [moveIndex, of_apply]; split <;> simp⟩

variable (K) in
/-- Construction for admissible coefficients used in `Cube.degree_divisor`, `Cube.divisor`. -/
def finsuppDivisors : Divisors where
  P := Spot K
  group := LinearMap.range Finsupp.lcoeFun
  sup_mem := by rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩; exact ⟨D ⊔ E, rfl⟩
  degree := Finsupp.linearCombination ℝ (fun _ => 1) ∘ₗ
    (LinearEquiv.ofInjective Finsupp.lcoeFun DFunLike.coe_injective).symm.toLinearMap
  degree_nonneg D h := by
    obtain ⟨D, rfl⟩ := (LinearEquiv.ofInjective Finsupp.lcoeFun DFunLike.coe_injective).surjective D
    simpa [Finsupp.linearCombination_apply] using Finsupp.sum_nonneg (f := D) (h₁ := fun _ x => x) fun p _ => h p

/-- `.ofInjective Finsupp.lcoeFun DFunLike.coe_injective`, as used in `Cube.degree_divisor`. -/
def divisor : (Spot K →₀ ℝ) ≃ₗ[ℝ] (finsuppDivisors K).group := .ofInjective Finsupp.lcoeFun DFunLike.coe_injective

omit [NumberField K] in
theorem degree_divisor (D : Spot K →₀ ℝ) : (finsuppDivisors K).degree (divisor D) = D.sum fun _ x => x :=
  (congrArg (Finsupp.linearCombination ℝ fun _ => (1 : ℝ)) (divisor.symm_apply_apply D)).trans
    (by simp [Finsupp.linearCombination_apply])

theorem sum_part {D : Spot K →₀ ℝ} (h : D.support.eraseNone ⊆ S) : ∑ p, part S p D = D.sum fun _ x => x := by
  rw [D.sum_of_support_subset (s := S.insertNone) (fun p m => Finset.mem_insertNone.2 fun q e =>
    h (by simp_all)) _ (by simp)]
  simp [part, Embeddings.card, Module.finrank_pos.ne', Finset.sum_attach S fun p => D (some p)]

end GaussianFoundations.Cube
