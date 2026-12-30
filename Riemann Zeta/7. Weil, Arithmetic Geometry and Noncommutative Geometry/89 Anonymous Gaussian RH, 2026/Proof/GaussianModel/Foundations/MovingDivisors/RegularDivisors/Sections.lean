-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Operations
import GaussianModel.Foundations.RiemannRoch.Basic

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {α : Type} {I I' : ℕ → L.Sheaf Unit} {J J' : L.Place → ℝ}

protected theorem Sheaf.TendsTo.H0 (h : TendsTo I J) (w) : Tendsto (fun n => H0 ⊥ (I n) w) atTop (𝓝 (max (w - ∫ v, J v) 0)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ((h.rk.const_mul w).sub h.height).max (tendsto_const_nhds (x := 0)))
    (by simpa using h.lenMod.const_add (max (w - ∫ v, J v) 0)) (fun n => ?_) fun n => H0_le bot_le fun G _ l => ?_
  · exact max_le (by linarith [H0_bot (I n) w, H1_nonneg (bot_le (a := I n)) w]) (H0_nonneg bot_le w)
  simp only [height_bot, Lax.map_bot, rk_bot]
  nlinarith [add_le_height h.1 G, hiddenDegree_nonneg G, lenMod_mono h.1 l, rk_le_one (sat G), rk_nonneg (sat G), le_max_left (w - ∫ v, J v) 0,
    le_max_right (w - ∫ v, J v) 0]

protected theorem Sheaf.TendsTo.H1 (h : TendsTo I J) : Tendsto (fun n => H1 ⊥ (I n) (∫ v, J v)) atTop (𝓝 0) := by
  simpa [H0_bot] using (h.H0 (∫ v, J v)).sub ((h.rk.const_mul (∫ v, J v)).sub h.height)

namespace Vanishing
variable {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) {j k : ℕ} {w : ℝ}

theorem exists_dom (r : C.Regular A J) {S : Set Site} (c : S.Countable) : ∃ I, (∀ n, σ.Dom (I n)) ∧ TendsTo I J ∧ ∀ n, Lies Sᶜ (I n) := by
  obtain ⟨I, r, h⟩ := r
  obtain ⟨T, d, l⟩ := exists_lies_family I
  obtain ⟨g, e⟩ := Site.exists_disjoint d (σ.countable.union c)
  rw [Set.disjoint_union_left] at e
  exact ⟨_, fun n => σ.dom_of_lies (C.sheaves_move g (r n)) (Lies.image (l n) g) e.1, h.move _, fun n => Lies.compl (Lies.image (l n) g) e.2⟩

section
variable {σ} (d : ∀ n, σ.Dom (I n)) (h : TendsTo I J)
include d h

theorem tendsto_dist (d' : ∀ n, σ.Dom (I' n)) (h' : TendsTo I' J) (k) : Tendsto (fun n => dist (σ.Γ k (I n)) (σ.Γ k (I' n))) atTop (𝓝 0) := by
  have t := (sup_inf h h').2.H0 k
  have u := (sup_inf h' h).2.H0 k
  simpa [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, ← σ.Γ_inf, σ.rk_Γ, Class.inf, d, d'] using ((h.H0 k).sub t).add ((h'.H0 k).sub u)

theorem cauchySeq_Γ (k) : CauchySeq fun n => σ.Γ k (I n) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, tendsto_iff_seq_tendsto, ← prod_atTop_atTop_eq]
  exact fun x t => tendsto_dist (fun _ => d _) (h.comp t.fst) (fun _ => d _) (h.comp t.snd) k

theorem tendsto_van (k) : Tendsto (fun n => (σ.Γ k (I n)).reindex (.prodPUnit _)) atTop (𝓝 (σ.van k J)) := by
  have e : ∃ I, (∀ n, σ.Dom (I n)) ∧ TendsTo I J := ⟨I, d, h⟩
  rw [Sections.van, dite_eq_left e]
  obtain ⟨d', h'⟩ := e.choose_spec
  exact (CauchySeq.tendsto_limUnder (by simpa [Metric.cauchySeq_iff] using cauchySeq_Γ d' h' k)).congr_dist (by simpa using tendsto_dist d' h' d h k)

theorem tendsto_pow (k) (ι : Type) [Finite ι] : Tendsto (fun n => σ.Γ k ((I n).pow ι)) atTop (𝓝 ((σ.van k J).left ι)) :=
  (tendsto_left (tendsto_van d h k)).congr fun n => by ext; simp [σ.mem_Γ_pow (d n)]

theorem tendsto_Γ (k) : Tendsto (fun n => σ.Γ k (I n)) atTop (𝓝 ((σ.van k J).left Unit)) := by simpa using tendsto_pow d h k Unit

end

private theorem van_cases (J) : (∀ k, σ.van k J = ⊤) ∨ ∃ I, (∀ n, σ.Dom (I n)) ∧ TendsTo I J := or_iff_not_imp_right.2 fun n _ => dite_eq_right n

theorem const_van (k J) : C (σ.van k J) := by
  obtain e | ⟨I, d, h⟩ := van_cases σ J
  · simp [e]
  · exact (C.closed _).mem_of_tendsto (tendsto_van d h k) (.of_forall fun _ => C.reindex (σ.const_Γ ..))

theorem on_van (k J) : On σ.sites (σ.van k J) := by
  obtain e | ⟨I, d, h⟩ := van_cases σ J
  · simp [e]
  refine (on_iff σ.countable).2 fun g e => tendsto_nhds_unique (((perm g).continuous.tendsto _).comp (tendsto_van d h k)) ?_
  simpa [Function.comp_def, σ.Γ_move k _ e] using tendsto_van (fun n => σ.dom_move (d n) e) (h.move fun _ => g) k

theorem van_congr (e : J =ᵐ[volume] J') (k) : σ.van k J = σ.van k J' := by
  obtain a | ⟨I, d, h⟩ := van_cases σ J
  · obtain b | ⟨I, d, h⟩ := van_cases σ J'
    · rw [a, b]
    · exact tendsto_nhds_unique (tendsto_van d (h.congr e.symm) k) (tendsto_van d h k)
  · exact tendsto_nhds_unique (tendsto_van d h k) (tendsto_van d (h.congr e) k)

theorem comap_van (l : j ≤ k) (J) : (σ.van k J).comap (.widen l) = σ.van j J := by
  obtain e | ⟨I, d, h⟩ := van_cases σ J
  · simp [e]
  rw [← left_inj (κ := Unit), left_comap]
  exact tendsto_nhds_unique (tendsto_comapSub _ (tendsto_Γ d h k)) (by simpa only [σ.comap_widen] using tendsto_Γ d h j)

variable (r : C.Regular A J)
include r

theorem rk_van_inf_T (l : w ≤ k) : rk (σ.van k J ⊓ σ.T k w) = max (w - ∫ v, J v) 0 := by
  obtain ⟨I, d, h, -⟩ := exists_dom σ r Set.countable_empty
  obtain p | p := le_total w 0
  · simp [σ.T_eq_bot p, p.trans h.integral_nonneg]
  have t := (continuous_rk.tendsto _).comp ((tendsto_Γ d h k).inf_nhds (tendsto_const_nhds (x := (σ.T k w).left Unit)))
  exact tendsto_nhds_unique (by simpa [Function.comp_def, σ.rk_inf_T (d _) p l, ← left_inf] using t) (h.H0 w)

theorem rk_van (k : ℕ) : rk (σ.van k J) = max (k - ∫ v, J v) 0 := by simpa using rk_van_inf_T σ r (le_refl (k : ℝ))

theorem van_sup (r' : C.Regular A J') (k) : σ.van k (J ⊔ J') = σ.van k J ⊓ σ.van k J' := by
  obtain ⟨I, d, h, -⟩ := exists_dom σ r Set.countable_empty
  obtain ⟨I', d', h', -⟩ := exists_dom σ r' Set.countable_empty
  refine tendsto_nhds_unique (tendsto_van (fun n => σ.Dom.inf (d n) (d' n)) (sup_inf h h').2 k) ?_
  simpa only [σ.Γ_inf k (d _) (d' _), reindex_inf] using (tendsto_van d h k).inf_nhds (tendsto_van d' h' k)

theorem excess_vanishing_le_integral (r' : C.Regular A J') (k) : exc (σ.van k J) (σ.van k J') ≤ ∫ v, max (J' v - J v) 0 := by
  have ⟨I, d, h⟩ := r
  have ⟨I', d', h'⟩ := r'
  have e v : max (J' v - J v) 0 = (J ⊔ J') v - J v := by simp; grind
  have l := integral_mono h.1 (h.1.sup h'.1) le_sup_left
  simp only [e, integral_sub (h.1.sup h'.1) h.1]
  rw [excess_eq_rank_sub_rank_inf₂, ← van_sup σ r r', rk_van σ r, rk_van σ ⟨_, fun n => Class.inf _ (d n) (d' n), (sup_inf h h').2⟩]; grind

end Vanishing
end GaussianFoundations
