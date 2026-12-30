import GaussianModel.Foundations.ArtinReciprocity.Defs
import GaussianModel.Foundations.Hecke.Frobenius
import GaussianModel.Foundations.Hecke.WeilInequality
import GaussianModel.Foundations.Hecke.Zeta

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Statement Filter Topology Set Complex Module

variable [Artin.Reciprocity] [∀ (K : Type) [Field K] [NumberField K], Ideles.Facts K]
  (W : ∀ (K : Type) [Field K] [NumberField K], WeilBound K)
  {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
include W

theorem exists_poles_cyclic [IsGalois F K] [IsCyclic Gal(K/F)] (g : Gal(K/F)) : ∃ r, Poles (frobWeight (K := K) (g • ·)) r ∧
    ∀ β ∈ Ioo (1 / 2 : ℝ) 1, (∀ σ ∈ Ioo β 1, (1 : Hecke F).residue σ = 0) → (r β).re ≤ 0 := by
  classical
  have n₀ : 0 < finrank F K := finrank_pos
  have := NeZero.of_pos n₀
  obtain ⟨χ, inj⟩ : ∃ χ : Gal(K/F) →* ℂ, Function.Injective χ :=
    let e := mulEquivOfCyclicCardEq ((IsGalois.card_aut_eq_finrank F K).trans (Complex.card_rootsOfUnity _).symm)
    ⟨(Units.coeHom ℂ).comp ((Subgroup.subtype _).comp e.toMonoidHom), Units.val_injective.comp (Subtype.val_injective.comp e.injective)⟩
  have root (g) : χ g ^ finrank F K = 1 := by rw [← map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one', map_one]
  obtain ⟨ψ, -, -, art⟩ := Artin.Reciprocity.exists_hecke F K χ
  have order (v : Ideles.Place F) (c : IsCoprime v.asIdeal ψ.𝔪) : ψ.χ v.asIdeal ^ finrank F K = 1 := by
    obtain ⟨P, m, ⟨e⟩⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    obtain ⟨g, h⟩ := exists_frob F P
    rw [e, art P g m (e ▸ c) h, root]
  obtain ⟨_, -, -, P⟩ := poles_value ψ n₀ order (root g)
  refine ⟨_, P.congr (ψ.eventually_coprime.mono fun p c hp => ?_), fun β m z => (W F).residue_nonpos z ψ m.1 m.2 n₀ order (root g) P⟩
  simpa only [Finset.mul_sum, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Fintype.sum_ite_eq'] using
    (sum_frobWeight hp (fun 𝔞 => if ψ.χ 𝔞 = χ g then 1 else 0) (fun h => if h = g then 1 else 0) fun P h m e f => by
      simp [art P h m (c hp _ e) f, inj.eq_iff]).symm

variable (F K) in
theorem residue_subfield [IsGalois ℚ K] (σ : ℝ) (mem : σ ∈ Ioo (1 / 2) 1) : (1 : Hecke F).residue σ = 0 := by
  have (g : Gal(K/ℚ)) : ∃ r, Poles (frobWeight (K := K) (g • ·)) r ∧ ∀ β ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ σ ∈ Ioo β 1, (1 : Hecke (IntermediateField.fixedField (.zpowers g))).residue σ = 0) → (r β).re ≤ 0 :=
    let e := IntermediateField.subgroupEquivAlgEquiv (.zpowers g)
    have := e.isCyclic.1 inferInstance
    exists_poles_cyclic W (e ⟨g, Subgroup.mem_zpowers g⟩)
  choose r P neg using this
  have sum (F : Type) [Field F] [NumberField F] [Algebra F K] {σ : ℝ} (l : 1 / 2 < σ) :
      ∑ g : Gal(K/F), (r (g.restrictScalars ℚ) σ).re = finrank F K * ((1 : Hecke F).residue σ).re := by
    have := IsGalois.tower_top_of_isGalois ℚ F K
    simpa using congrArg re ((Poles.sum (fun g : Gal(K/F) => P (g.restrictScalars ℚ)) .univ).unique
      ((1 : Hecke F).poles.const_mul (finrank F K)) (.of_forall fun _ => sum_frobWeight_one F K) (s := σ) l)
  let S := {σ : ℝ | ∃ g, (r g σ).re ≠ 0}
  have zero (F : Type) [Field F] [NumberField F] [Algebra F K] {σ : ℝ} (l : 1 / 2 < σ) (n : σ ∉ S) : (1 : Hecke F).residue σ = 0 :=
    Complex.ext (by simpa [not_exists_not.1 n, finrank_pos.ne'] using sum F l) (Hecke.residue_im _ l)
  refine zero F mem.1 fun m => ?_
  obtain ⟨T, -, cover⟩ := isCompact_Icc.elim_nhds_subcover (fun x => {y | y ∈ S → y = x}) fun x (k : x ∈ Icc σ 1) =>
    (continuous_ofReal.continuousAt.eventually (eventually_all.2 fun g => (P g).2.eventually_zero (ρ := x) (mem.1.trans_le k.1))).mono
      fun y z ⟨g, n⟩ => by_contra fun e => n (congrArg re (z g (mod_cast e)))
  obtain ⟨β, ⟨⟨g, n⟩, l, u⟩, max⟩ := exists_max_image (S ∩ Ico σ 1) id (T.finite_toSet.subset fun y k => by
    obtain ⟨x, a, b⟩ := mem_iUnion₂.1 (cover (Ico_subset_Icc_self k.2))
    exact b k.1 ▸ a) ⟨σ, m, le_rfl, mem.2⟩
  have half := mem.1.trans_le l
  have total := sum ℚ half
  rw [residue_rat β ⟨half, u⟩, zero_re, mul_zero] at total
  exact n ((Finset.sum_eq_zero_iff_of_nonpos fun g _ => neg _ β ⟨half, u⟩ fun x k =>
    zero _ (half.trans k.1) fun m => k.1.not_ge (max x ⟨m, l.trans k.1.le, k.2⟩)).1 total g (Finset.mem_univ g))

theorem riemannHypothesis : Statement.RiemannHypothesis := fun F _ _ ψ => by
  let K := IntermediateField.normalClosure ℚ F (AlgebraicClosure F)
  have : NumberField K := .of_module_finite ℚ K
  have : IsAlgClosure ℚ (AlgebraicClosure F) := .ofAlgebraic ℚ F _
  have : IsGalois ℚ K := .normalClosure ℚ F (AlgebraicClosure F)
  exact ψ.riemannHypothesis_of_residue_eq_zero fun _ => (W F).residue_eq_zero (@residue_subfield _ _ W F K _ _ _ _ _ this) ψ le_rfl

end GaussianFoundations.HeckeCharacters₂
