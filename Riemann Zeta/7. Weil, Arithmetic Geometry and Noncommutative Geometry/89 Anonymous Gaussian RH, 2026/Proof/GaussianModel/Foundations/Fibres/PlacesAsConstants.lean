import GaussianModel.Foundations.Fibres.SortedChains
import GaussianModel.Foundations.MovingDivisors.Basic
import GaussianModel.Foundations.Sheaves.Slopes.Product

noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset MeasureTheory
variable {L : Lin} [World L] [Sheaves L] {ι κ α β : Type} [Finite ι] [Finite κ] {C : Constants L} {A : α → L.Sub Unit} {σ : Sections C A}
  {s : Finset β} {k : ℕ} {X : L.Sub Unit}

theorem Γ_inf_pow {Q : L.Sub κ} (h : C Q) (o : On σ.sitesᶜ Q) (x : Off σ X) : σ.Γ k (sheaf (X.pow κ ⊓ Q)) = (sec σ k X).tens Q := by
  rw [sheaf_inf (Bdl.pow x.2.1) (C.bundle_of_constant h), sheaf_pow x.2.1, σ.Γ_inf_const (Class.pow _ (Off.dom x)) h o, tens]
  congr 1; ext; simp [σ.mem_Γ_pow (Off.dom x), sec]

theorem sec_const (h : C X) (o : On σ.sitesᶜ X) : sec σ k X = X.pow (Fin k) := by rw [sec, σ.Γ_const k h o, pow_eq_right]

theorem map_sumFst_finset {L : Lin} (s : Finset β) (F : β → L.Sub ι) : (Lin.Sub.pi fun a : s => F a).map (.sumFst s) = s.sup F := by
  rw [map_sumFst_pi]; exact sup_attach ..

theorem map_Γ_pi_le {F : β → L.Sheaf ι} (h : ∀ a ∈ s, σ.Dom (F a)) :
    (σ.Γ k (.pi fun a : s => F a)).map ((Mat.sumFst s).right (Fin k)) ≤ s.sup fun a => σ.Γ k (F a) := by
  rintro _ ⟨x, m, rfl⟩
  simpa using fun_sum_mem (X := s.sup fun a => σ.Γ k (F a)) (s := univ) fun (a : s) _ =>
    le_sup (f := fun a => σ.Γ k (F a)) a.2 ((σ.mem_Γ_pi fun a : s => h a a.2).1 m a)

theorem generation_sup {Y : β → L.Sub ι} {N : L.Sub ι} {w : ℝ} (h : ∀ a ∈ s, Off σ (Y a)) (H : ∀ a ∈ s, H1 ⊥ (sheaf (Y a)) w ≤ 0)
    (n : C N) (o : On σ.sitesᶜ N) (p : 0 ≤ w) (l : w ≤ k) :
    (k - w) * exc (s.sup Y) N ≤ exc (s.sup fun a => σ.Γ k (sheaf (Y a))) ((σ.T k w).left ι ⊔ N.right (Fin k)) := by
  have := σ.generation_mod (F := .pi fun a : s => sheaf (Y a)) (.sumFst s) n o (Class.pi _ fun a => Off.dom (h a a.2)) p l le_rfl
  have e := H1_pi (F' := fun _ : s => ⊥) (F := fun a => sheaf (Y a)) (by simp) w
  rw [pi_bot] at e
  grw [σ.Γw_self, map_Γ_pi_le fun a m => Off.dom (h a m), e, sum_nonpos fun (a : s) _ => H a a.2] at this
  simpa only [Lax.map_pi, fun a : s => sat_sheaf (h a a.2).2.1, map_sumFst_finset, sub_zero] using this

theorem H1_inf_pow {Q : L.Sub κ} {a w : ℝ} (b : Bdl X) (n : Neutral Q) (i : Indep X Q) (H : SlopesGe 0 ⊥ X a) (l : -w ≤ a) :
    H1 ⊥ (sheaf (X.pow κ ⊓ Q)) w ≤ 0 := by
  rw [← above_sheaf ⟨Bdl.bot, b, bot_le⟩, sheaf_bot] at H
  have := H.smul (F := sheaf Q) (b := 0) fun G _ _ => by simp [height_neutral n]
  rw [sheaf_smul (apart_sheaf i), above_iff bot_le, ← sheaf_pow b, ← sheaf_inf n.1 (Bdl.pow b), inf_comm] at this
  exact (H1_anti bot_le (by linarith)).trans this

variable [Places L] {J : L.Place → ℝ} {F : L.Sheaf ι} {θ : ℝ}

theorem le_lenMod (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (h : ∀ᵐ v, J v ≠ 0 → share F v ≤ θ) :
    (Nat.card ι - θ) * ∫ v, J v ≤ lenMod J F := by
  rw [← integral_const_mul]
  refine integral_mono_ae (i.const_mul _) (integrable_lenTo F i) ?_
  filter_upwards [p, h] with v (p : 0 ≤ J v) h
  by_cases e : J v = 0; · simp [e]
  grw [← le_lenTo F v p, tail_le_share, h e, mul_comm]

variable [RegularDivisors L]

theorem lenMod_le_excess_add {Y : β → L.Sub Unit} (h : ∀ a ∈ s, Off σ (Y a)) (r : C.Regular A J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, lenMod J (s.sup fun a => sheaf (Y a)) ≤ exc (s.sup fun a => sec σ k (Y a)) (σ.van k J) + ε := by
  have d a m := Off.dom (h a m)
  have t := (σ.tendsto_excess_sections_map (.sumFst s) (Class.pi _ fun a : s => d a a.2)).add <|
    (tendsto_H1 (bot_le (a := s.sup fun a => sheaf (Y a)))).comp (tendsto_atTop_add_const_right _ (-∫ v, J v) tendsto_natCast_atTop_atTop)
  rw [add_zero, map_sumFst_finset s fun a => sheaf (Y a)] at t
  filter_upwards [t.eventually_le_const hε] with k t
  grw [map_Γ_pi_le d, Function.comp, ← sub_eq_add_neg] at t
  have e a : (sec σ k (Y a)).left Unit = σ.Γ k (sheaf (Y a)) := by ext; simp [sec, Unique.forall_iff]
  have := excess_left₂ (κ := Unit) (s.sup fun a => sec σ k (Y a)) (σ.van k J)
  simp only [left_finsetSup, e, Nat.card_unique, Nat.cast_one] at this
  grw [σ.vanLaws.lenMod_le (Class.finsetSup _ d) r k, excess_triangle₄ _ (s.sup fun a => σ.Γ k (sheaf (Y a)))]
  linarith

theorem share_le_of_regular {Z : Flow} (c : Curve L Z) [MovingDivisors c] [PurePlaces c] (f : c.CurveSheaves F)
    (h : ∀ J, c.Regular J → (Nat.card ι - θ) * ∫ v, J v ≤ lenMod J F) (v) : share F v ≤ θ := by
  have l : sheafCorank F ≤ θ := by
    obtain ⟨D, _, p, -⟩ := c.exists_pure (z := 1) univ_mem
    obtain ⟨y, e⟩ := D.mass_eq.exists
    have := le_of_mul_le_mul_right ((h _ (D.regular y)).trans (lenMod_le_rk (D.integrable y) (.of_forall (D.nonneg y)) F)) (e ▸ p)
    rw [sheafCorank]; linarith
  refine le_of_forall_gt_imp_ge_of_dense fun t lt => ?_
  replace l := l.trans_lt lt
  have i := integrable_quantile l
  have a : lenMod (quantile F t) F ≤ (Nat.card ι - t) * ∫ v, quantile F t v := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_lenTo F i) (i.const_mul _) fun v => ?_
    dsimp only
    rw [lenTo, integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_mono_on ((integrableOn_sub_tail ..).mono_set Set.Ioo_subset_Ioc_self) (by simp) measurableSet_Ioo
      fun a m => sub_le_sub_left (lt_tail_of_lt_quantile m.1.le m.2).le _).trans ?_
    simp [quantile_nonneg, mul_comm]
  have z := (integral_eq_zero_iff_of_nonneg (quantile_nonneg F t) i).1 <|
    le_antisymm (by nlinarith [h _ (c.C.regularLaws.quantile f l)]) (integral_nonneg (quantile_nonneg F t))
  refine closure_minimal le_rfl (isClosed_le (continuous_share F) continuous_const) (Measure.dense_of_ae (μ := volume) ?_ v)
  filter_upwards [z, ae_lt_quantile_iff F, ae_tail_zero F] with v z q e
  rw [← e, ← not_lt, ← q t l 0 le_rfl, z]; simp

end GaussianFoundations.Fibres
