-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.TensorProduct
import GaussianModel.Foundations.Defs.TensorSubobjectAxioms

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] {A W : C} {ι κ P : Type} [Finite ι] [Finite κ]

/-- Construction for ideals used in `Bridge.divisors`. -/
def finsupps (P : Type) : Submodule ℝ (P → ℝ) :=
  ⟨⟨⟨{D | (support D).Finite}, fun h k => (h.union k).subset (support_add _ _)⟩, by simp⟩,
    fun c D h => Set.Finite.subset h (support_const_smul_subset c D)⟩

/-- Construction for ideals used in `Bridge.ideal_add`, `Bridge.ideal_inf`. -/
@[reducible] def divisors (P : Type) : Divisors where
  P := P
  group := finsupps P
  sup_mem h k := (Set.Finite.union h k).subset (support_sup _ _)
  degree := ⟨⟨fun D => ∑ᶠ p, D.1 p, fun D E => finsum_add_distrib D.2 E.2⟩, fun c D => (smul_finsum c D.1).symm⟩
  degree_nonneg _ h := finsum_nonneg h

/-- `(divisors P).group`, as used in `Bridge.ideal_add`, `Bridge.ideal_inf`. -/
abbrev DivisorGroup (P : Type) : Type := (divisors P).group

instance : Lattice (DivisorGroup P) := (fun 𝒟 : Divisors => (inferInstance : Lattice 𝒟.group)) (divisors P)

/-- `(divisors P).degree`, as used in `Bridge.dd_prime_eq_one`, `Bridge.size_ideal`. -/
def dd : DivisorGroup P →ₗ[ℝ] ℝ := (divisors P).degree

/-- `⟨Finsupp.single p (1 : ℝ), Finsupp.hasFiniteSupport _⟩`, as used in `Bridge.ideal_prime`, `Bridge.dd_prime_eq_one`. -/
def prime (p : P) : DivisorGroup P := ⟨Finsupp.single p (1 : ℝ), Finsupp.hasFiniteSupport _⟩

@[simp] theorem dd_prime_eq_one (p : P) : dd (prime p) = 1 := (finsum_eq_single _ p fun q h => by simp [prime, h]).trans (by simp [prime])

theorem exists_bound (D : ι → DivisorGroup P) : ∃ N, ∀ i, D i ≤ N := Finite.exists_le D

theorem im_image (f : A ⟶ W) : (im fun _ : Unit => (imageSubobject f).arrow) = im fun _ => f :=
  (im_eq_im (factorThruImageSubobject f) (by simp)).symm

/-- Construction for ideals used in `Bridge.ideal_prime`, `Bridge.shf_eq_im_arrow`. -/
def auxiliaryTransform : Subobject W ≃o SumSubobject W Unit := RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun Y => im fun _ => Y.arrow) fun X Y =>
  ⟨fun l => (exists_lift (ev_unit_inj _) l).elim fun u h => Subobject.le_of_comm u (congrFun h ()),
    fun l => im_le_im (X.ofLE Y l) (by simp)⟩) fun X => by obtain ⟨A, f, rfl⟩ := exists_im_unit X; exact ⟨_, im_image f⟩

theorem shf_eq_im_arrow (Y : Subobject W) : auxiliaryTransform Y = im fun _ => Y.arrow := rfl

@[simp] theorem size_ofSubobject (χ : C → ℝ) [Adds χ] (Y : Subobject W) : size χ (auxiliaryTransform Y) = χ Y := size_im χ (ev_unit_inj _)

theorem isQuot_ofSubobject_cokernel (Y : Subobject W) : IsQuot (auxiliaryTransform Y) ⊤ (cokernel Y.arrow) :=
  ⟨le_top, W, _, cokernel.π _, ev_unit_inj (𝟙 W), im_epi _, inferInstance, fun a =>
    (elements_exact_of_exact (ShortComplex.exact_cokernel Y.arrow) a).trans (by simp [shf_eq_im_arrow, mem_im, funext_iff])⟩

variable [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] (τ : Twists C P) {D E : DivisorGroup P}

theorem ofSubobject_twist (I : Subobject (𝟙_ C)) (Y : Subobject W) : auxiliaryTransform (twist I Y) = act (auxiliaryTransform I) (auxiliaryTransform Y) := by
  simp only [shf_eq_im_arrow, act, im_times, push_im]; exact im_image _

/-- `if 0 < Δ then auxiliaryTransform (τ.O p Δ) else 1`, as used in `Bridge.power_zero`, `Bridge.size_power`. -/
def power (p : P) (Δ : ℝ) : UnitSubobject C := if 0 < Δ then auxiliaryTransform (τ.O p Δ) else 1

@[simp] theorem power_zero (p : P) : power τ p 0 = 1 := by simp [power]
@[simp] theorem rank_one_ideal : rnk (1 : UnitSubobject C) = 1 := (size_top _).trans (by simp [Spectator.unit.rank])
@[simp] theorem ideal_degree_one : dgr (1 : UnitSubobject C) = 0 := (size_top _).trans (by simp [Spectator.unit.degree])

theorem size_power (p : P) {Δ : ℝ} (h : 0 ≤ Δ) : rnk (power τ p Δ) = 1 ∧ dgr (power τ p Δ) = -Δ := by
  obtain rfl | h := h.eq_or_lt
  · simp
  have := τ.length p h
  rw [(isQuot_ofSubobject_cokernel _).size rank, (isQuot_ofSubobject_cokernel _).size degree, show (⊤ : UnitSubobject C) = 1 from rfl, rank_one_ideal, ideal_degree_one] at this
  rw [power, ite_eq_left h]; constructor <;> linarith

/-- `∏ᶠ p, power τ p (D.1 p)`, as used in `Bridge.ideal_add`, `Bridge.ideal_inf`. -/
def ideal (D : DivisorGroup P) : UnitSubobject C := ∏ᶠ p, power τ p (D.1 p)

theorem support_power (D : DivisorGroup P) : (mulSupport fun p => power τ p (D.1 p)) ⊆ support D.1 := fun p h e => h (by simp [e])

@[simp] theorem ideal_zero : ideal τ 0 = ⊤ := finprod_eq_one_of_forall_eq_one (power_zero τ)

theorem ideal_prime (p : P) {Δ : ℝ} (h : 0 < Δ) : ideal τ (Δ • prime p) = auxiliaryTransform (τ.O p Δ) :=
  (finprod_eq_single _ p fun q h => by simp [prime, h]).trans (by simp [prime, power, h])

theorem ideal_add (h : 0 ≤ D) (k : 0 ≤ E) : ideal τ (D + E) = ideal τ D * ideal τ E := by
  refine (finprod_congr fun p => ?_).trans (finprod_mul_distrib (.subset D.2 (support_power τ D)) (.subset E.2 (support_power τ E)))
  obtain e | h := (show 0 ≤ D.1 p from h p).eq_or_lt
  · simp [← e]
  obtain e | k := (show 0 ≤ E.1 p from k p).eq_or_lt
  · simp [← e]
  simp only [power, Submodule.coe_add, Pi.add_apply, h, k, add_pos h k, ite_true, ← τ.add p h k, ofSubobject_twist]; rfl

theorem size_ideal (h : 0 ≤ D) : rnk (ideal τ D) = 1 ∧ dgr (ideal τ D) = -dd D := by
  obtain ⟨s, e⟩ := Set.Finite.exists_finset_coe (s := support D.1) D.2
  rw [ideal, finprod_eq_prod_of_mulSupport_subset _ (e ▸ support_power τ D), show dd D = _ from finsum_eq_sum_of_support_subset _ e.ge]
  clear e
  induction s using Finset.cons_induction with
  | empty => simp
  | cons p s _ k =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact ⟨(subobjectRank_act Rules.bundle_unit).trans (by simp [k, size_power τ p (h p)]),
      (degree_act₂ Rules.bundle_unit).trans (by simp [k, size_power τ p (h p)])⟩

theorem coprime_finprod {I : P → UnitSubobject C} {K : UnitSubobject C} (h : ∀ p, I p ⊔ K = ⊤) : (∏ᶠ p, I p) ⊔ K = ⊤ := by
  refine finprod_induction (· ⊔ K = ⊤) (top_sup_eq K) (fun I J h k => top_le_iff.1 (k.ge.trans (sup_le ?_ le_sup_right))) h
  calc J = act I J ⊔ act J K := by rw [show act J K = act K J from mul_comm J K, ← sup_act, h, top_act]
    _ ≤ _ := sup_le_sup_left (act_le ..) _

theorem ideal_inf (h : 0 ≤ D) (k : 0 ≤ E) : ideal τ (D ⊓ E) = ideal τ D ⊔ ideal τ E := by
  have e {F} (l : D ⊓ E ≤ F) : ideal τ F = act (ideal τ (F - D ⊓ E)) (ideal τ (D ⊓ E)) := by
    have := ideal_add τ (sub_nonneg.2 l) (le_inf h k); rwa [sub_add_cancel] at this
  suffices ideal τ (D - D ⊓ E) ⊔ ideal τ (E - D ⊓ E) = ⊤ by rw [e inf_le_left, e inf_le_right, ← sup_act, this, top_act]
  refine coprime_finprod fun p => (sup_comm ..).trans (coprime_finprod fun q => ?_)
  unfold power; split_ifs with a b
  · rw [← (auxiliaryTransform (W := 𝟙_ C)).map_sup, τ.sup _ a b, (auxiliaryTransform (W := 𝟙_ C)).map_top]
    rintro rfl
    change 0 < E.1 q - min (D.1 q) (E.1 q) at a; change 0 < D.1 q - min (D.1 q) (E.1 q) at b; grind
  exacts [sup_top_eq _, top_sup_eq _, top_sup_eq _]

theorem ideal_anti (h : 0 ≤ D) (l : D ≤ E) : ideal τ E ≤ ideal τ D := by rw [← sup_eq_left, ← ideal_inf τ h (h.trans l), inf_eq_left.2 l]

variable (W) in
/-- Construction for ideals used in `Bridge.ambient_sum_elim`, `Bridge.act_ideal_ambient`. -/
def amb (D : ι → DivisorGroup P) (N : DivisorGroup P) : SumSubobject W ι := lat W fun i => ideal τ (N - D i)

variable {D E : ι → DivisorGroup P} {N M : DivisorGroup P}

@[simp] theorem ambient_self_eq_top : amb W τ (fun _ : ι => N) N = ⊤ := by ext; simp [amb, lat]

theorem act_ideal_ambient (h : ∀ i, D i ≤ N) (l : N ≤ M) : act (ideal τ (M - N)) (amb W τ D N) = amb W τ D M := by
  simp only [amb, act_lat, ← ideal_add τ (sub_nonneg.2 l) (sub_nonneg.2 (h _)), sub_add_sub_cancel]

theorem ambient_tensor_ambient {W' : C} {E : κ → DivisorGroup P} (h : ∀ i, D i ≤ N) (k : ∀ i, E i ≤ M) :
    amb W τ D N ⊠ amb W' τ E M = amb (W ⊗ W') τ (fun p => D p.1 + E p.2) (N + M) := by
  simp only [amb, lat_tensor, ← ideal_add τ (sub_nonneg.2 (h _)) (sub_nonneg.2 (k _)), sub_add_sub_comm]

theorem ambient_sum_elim (E : κ → DivisorGroup P) : amb W τ (Sum.elim D E) N = (amb W τ D N).prod (amb W τ E N) := by ext; simp [amb, lat]

theorem ambient_le_comap_of_integral {E : κ → DivisorGroup P} {f : Mat ι κ} (h : f.Integral D E) (l : ∀ k, E k ≤ N) : amb W τ D N ≤ (amb W τ E N).comap f := by
  classical
  have := Fintype.ofFinite ι
  refine fun x hx => mem_box.2 fun k => ?_
  rw [Mat.app_eq_sum]; refine fun_sum_mem fun i _ => ?_
  by_cases e : D i ≤ E k
  · exact zsmul_mem (act_mono (ideal_anti τ (sub_nonneg.2 (l k)) (sub_le_sub_left e N)) le_rfl (mem_box.1 hx i)) (f.row k i)
  · have : f.row k i = 0 := by simpa [Mat.app_single] using h k (Pi.single i 1) fun j l => Pi.single_eq_of_ne (fun h : j = i => e (h ▸ l)) _
    simp [this]

end GaussianFoundations.Bridge
