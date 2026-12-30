import GaussianModel.Foundations.Categories.FirstLimit.Distance

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
variable {C P ι : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] [Finite ι]
  {W : C} {I J : UnitSubobject C} {ε : ℝ}

section
variable {X B : SumSubobject W ι}

theorem gap_mul (h : I ⊔ J = ⊤) (X Y : SumSubobject W ι) : gap (act (I * J) ⊤) X Y = gap (act I ⊤) X Y + gap (act J ⊤) X Y := by
  have split (Y : SumSubobject W ι) : act I Y ⊔ act J Y = Y := by rw [← sup_act, h, top_act]
  have le (I J) (X : SumSubobject W ι) : act I (X ⊔ act J ⊤) ≤ X ⊔ act (I * J) ⊤ := by
    rw [mul_act, act, times_sup, push_sup]; exact sup_le_sup_right (act_le ..) _
  have key (X : SumSubobject W ι) : dgr (X ⊔ act (I * J) ⊤) = dgr (X ⊔ act I ⊤) + dgr (X ⊔ act J ⊤) - dgr (⊤ : SumSubobject W ι) := by
    rw [← size_modular, ← sup_sup_distrib_left, split, sup_top_eq, add_sub_cancel_left]
    refine congrArg _ (le_antisymm (le_inf (sup_le_sup_left ?_ _) (sup_le_sup_left ?_ _)) ((split _).ge.trans (sup_le
      ((act_mono le_rfl inf_le_right).trans (le ..)) ((act_mono le_rfl inf_le_left).trans (mul_comm I J ▸ le ..))))) <;> rw [mul_act]
    exacts [act_mono le_rfl le_top, act_le ..]
  simp only [gap_eq, key]; ring

variable (b : IsBundle W) (r : rnk I = 1)
include b r

theorem degree_sup_le_of_sat (s : Sat X ⊤) (l : act I ⊤ ≤ B) (Y : SumSubobject W ι) : dgr (Y ⊔ B) ≤ dgr (X ⊔ B) - dgr I * (rnk (X ⊔ Y) - rnk X) := by
  have full {Y : SumSubobject W ι} (l' : B ≤ Y) (Y' : SumSubobject W ι) : rnk Y' ≤ rnk Y :=
    (subobjectRank_mono le_top).trans (by simpa only [subobjectRank_act b, r, one_mul] using subobjectRank_mono (l.trans l'))
  have sub : act I (X ⊔ Y) ≤ (X ⊔ Y) ⊓ (X ⊔ B) := le_inf (act_le ..) (((act_mono le_rfl le_top).trans l).trans le_sup_right)
  have e : X ⊓ act I (X ⊔ Y) = act I X := le_antisymm (((s.mono le_sup_left le_top).act b I).le_of_null inf_le_right
    (by rw [subobjectRank_act b, r, one_mul]; exact subobjectRank_mono (sup_le (act_le ..) inf_le_left))) (le_inf (act_le ..) (act_mono le_rfl le_sup_left))
  have h := size_modular degree X (act I (X ⊔ Y))
  rw [e, degree_act₂ b, degree_act₂ b, r] at h
  linarith [size_modular degree (X ⊔ Y) (X ⊔ B), dgr_le_of_le_of_rnk_le (show Y ⊔ B ≤ (X ⊔ Y) ⊔ (X ⊔ B) by order) (full le_sup_right _),
    dgr_le_of_le_of_rnk_le (sup_le (le_inf le_sup_left le_sup_left) sub)
      ((subobjectRank_mono inf_le_left).trans (by simpa only [subobjectRank_act b, r, one_mul] using subobjectRank_mono (le_sup_right (a := X) (b := act I (X ⊔ Y)))))]

theorem dist_gap_le {X' Y Y' : SumSubobject W ι} (s : Sat X ⊤) (s' : Sat X' ⊤) (t : Sat Y ⊤) (t' : Sat Y' ⊤) :
    dist (gap (act I ⊤) X Y) (gap (act I ⊤) X' Y') ≤ -2 * dgr I * (dist X X' + dist Y Y') := by
  have one {X X' : SumSubobject W ι} (s : Sat X ⊤) (s' : Sat X' ⊤) Y : gap (act I ⊤) Y X' ≤ gap (act I ⊤) X Y - 2 * dgr I * dist X X' := by
    simp only [gap_eq, sup_comm Y X', sup_assoc, dist_excess, excess]
    nlinarith [degree_sup_le_of_sat b r s (le_sup_right (a := Y)) X', degree_sup_le_of_sat b r s' le_rfl X, dgr_nonpos_of_isConstant Spectator.unit.const I, subobjectRank_mono (le_sup_left (a := X') (b := X))]
  have := one s' s Y'; have := one t' t X
  rw [dist_comm] at *
  rw [Real.dist_eq, abs_le]; constructor <;> linarith [one s s' Y, one t t' X']

end

variable (τ : Twists C P) {X Y : Subobject W}

theorem gap_ideal_le {V : DivisorGroup P} (v : 0 ≤ V) (h : ∀ p, 0 < V.1 p → τ.distance p (V.1 p) X Y ≤ ε) :
    gap (act (ideal τ V) ⊤) (auxiliaryTransform X) (auxiliaryTransform Y) ≤ ε * dd V := by
  obtain ⟨s, e⟩ := Set.Finite.exists_finset_coe (s := support V.1) V.2
  rw [ideal, finprod_eq_prod_of_mulSupport_subset _ (e ▸ support_power τ V), show dd V = _ from finsum_eq_sum_of_support_subset _ e.ge]
  clear e
  induction s using Finset.cons_induction with
  | empty => simp [gap, show (1 : UnitSubobject C) = ⊤ from rfl]
  | cons p s n k =>
    rw [Finset.prod_cons, Finset.sum_cons, gap_mul, mul_add]
    · refine add_le_add ?_ k
      obtain e | l := (show 0 ≤ V.1 p from v p).eq_or_lt
      · simp [← e, gap, show (1 : UnitSubobject C) = ⊤ from rfl]
      · simpa only [power, l, ite_true, distance_eq_gap, div_le_iff₀ l] using h p l
    rw [sup_comm, ← s.prod_coe_sort, ← finprod_eq_prod_of_fintype]
    refine coprime_finprod fun q => ?_
    unfold power; split_ifs with a b
    · rw [← (auxiliaryTransform (W := 𝟙_ C)).map_sup, τ.sup (ne_of_mem_of_not_mem q.2 n) a b, (auxiliaryTransform (W := 𝟙_ C)).map_top]
    exacts [sup_top_eq _, top_sup_eq _, top_sup_eq _]

end GaussianFoundations.Cat
