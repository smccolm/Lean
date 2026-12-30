import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Sections

noncomputable section
namespace GaussianFoundations.Vanishing
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
variable {L : Lin} [World L] {α ι : Type} [Finite ι]

theorem comap_left_sup_right {j k : ℕ} (l : j ≤ k) {Z : L.Sub (Fin k)} {X : L.Sub ι} (i : Indep Z X) :
    (Z.left ι ⊔ X.right (Fin k)).comap ((Mat.widen l).left ι) ≤ (Z.comap (.widen l)).left ι ⊔ X.right (Fin j) := by
  have e := layer_tens_inf (X := Lin.Sub.map (.widen l) ⊤) (X' := Z) (Y := ⊤) (by simp) (by indep) (by simp) i le_top
  simp only [tens_top, ← map_comap_eq, left_map] at e
  intro x m
  obtain ⟨a, ha, _, ⟨z, hz, rfl⟩, q⟩ := Lin.Sub.mem_sup.1 (e.ge ⟨SetLike.le_def.1 le_sup_right (mem_map_of_mem _ (by simp : x ∈ left ι ⊤)),
    SetLike.le_def.1 (sup_comm ..).le (Lin.Sub.mem_comap.1 m)⟩)
  rw [eq_sub_of_add_eq q, ← map_sub, mem_right] at ha
  exact Lin.Sub.mem_sup.2 ⟨z, hz, x - z, mem_right.2 fun b => by simpa using ha (b.castLE l), by simp⟩

variable [Sheaves L] [Places L] {F : L.Sheaf ι} {J J' : L.Place → ℝ}

theorem abs_height_inf_le {I : L.Sheaf Unit} (s : Sheaf.Apart I F) (i : Integrable J) (p : 0 ≤ᵐ[volume] J) :
    |height (F ⊓ I.pow ι) - rk (sat I) * (height F + lenMod J F)| ≤ rk (sat F) * (waste J I + lenMod J I) := by
  have b : ∀ᵐ v, ‖locLen (F ⊓ I.pow ι) v - rk (sat I) * (locLen F v + lenTo F v (J v))‖ ≤
      rk (sat F) * (locLen I v - rk (sat I) * J v + 2 * lenTo I v (J v)) := by
    filter_upwards [p, ae_integrableOn_tail I, ae_integrableOn_tail F, ae_integrableOn_tail (F ⊓ I.pow ι)] with v p x y z
    let χ {κ : Type} [Finite κ] (G : L.Sheaf κ) := (Ioc 0 (J v)).indicator fun a => Nat.card κ - tail G v a
    have j {κ : Type} [Finite κ] (G : L.Sheaf κ) : Integrable (χ G) (volume.restrict (Ioi 0)) :=
      ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_sub_tail ..)).integrableOn
    have e {κ : Type} [Finite κ] (G : L.Sheaf κ) : ∫ a in Ioi 0, χ G a = lenTo G v (J v) := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, lenTo]
    have := norm_integral_le_of_norm_le (((Integrable.sub' x ((j (⊤ : L.Sheaf Unit)).const_mul (rk (sat I)))).fun_add ((j I).const_mul 2)).const_mul
      (rk (sat F))) (f := fun a => (tail (F ⊓ I.pow ι) v a - sheafCorank (F ⊓ I.pow ι)) - rk (sat I) * (tail F v a - sheafCorank F + χ F a)) <| .of_forall fun a => by
        have u := sub_nonneg.2 (tail_le_card F v a)
        have u' := sub_nonneg.2 (corank_le_tail F v a)
        have w := sub_nonneg.2 (tail_le_one I v a)
        have w' := sub_nonneg.2 (corank_le_tail I v a)
        simp only [tail_inf_pow s, sheafCorank, Hom.map_inf, Lax.map_pow, rk_inf_pow s.symm.indep, χ, indicator_apply, Real.norm_eq_abs, abs_le, tail_top,
          Nat.card_unique, Nat.cast_one] at u' w' ⊢
        split_ifs <;> constructor <;> linarith [mul_nonneg u w, mul_nonneg u w', mul_nonneg u' w, mul_nonneg u' w']
    rwa [integral_sub z ((Integrable.fun_add y (j F)).const_mul _), integral_const_mul, integral_const_mul, integral_add y (j F),
      integral_add (Integrable.sub' x ((j _).const_mul _)) ((j I).const_mul 2), integral_sub x ((j _).const_mul _), integral_const_mul,
      integral_const_mul, e, e, e, lenTo_top v p, Nat.card_unique, Nat.cast_one, one_mul] at this
  have x := (integrable_locLen I).sub' (i.const_mul (rk (sat I)))
  have y := (integrable_lenTo I i).const_mul 2
  have c := norm_integral_le_of_norm_le ((x.fun_add y).const_mul _) b
  rw [integral_sub (integrable_locLen _) (((integrable_locLen F).fun_add (integrable_lenTo F i)).const_mul _), integral_const_mul, integral_const_mul,
    integral_add x y, integral_add (integrable_locLen F) (integrable_lenTo F i), integral_sub (integrable_locLen I) (i.const_mul _)] at c
  simp only [integral_const_mul, integral_locLen, hiddenDegree_inf_pow s, Real.norm_eq_abs, abs_le, waste, lenMod] at c ⊢
  constructor <;> linarith [c.1, c.2, mul_nonneg (rk_nonneg (sat F)) (hiddenDegree_nonneg I)]

theorem tendsto_height_inf {I : ℕ → L.Sheaf Unit} (h : TendsTo I J) (s : ∀ n, Sheaf.Apart (I n) F) :
    Tendsto (fun n => height (F ⊓ (I n).pow ι)) atTop (𝓝 (height F + lenMod J F)) := by
  refine Tendsto.congr_dist (by simpa using h.rk.mul_const (height F + lenMod J F)) ?_
  exact squeeze_zero (by simp) (fun n => (dist_comm ..).trans_le (abs_height_inf_le (s n) h.1 h.2))
    (by simpa using (h.waste.add h.lenMod).const_mul (rk (sat F)))

variable {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A)

theorem exc_le_lenMod_and_lenMod_le (f : σ.Dom F) (r : C.Regular A J) {k : ℕ} {w : ℝ} (p : 0 ≤ w) (l : w ≤ k) :
    exc (σ.Γw k w F) ((σ.van k J).left ι) ≤ lenMod J F ∧ lenMod J F ≤ exc (σ.Γw k w F) ((σ.van k J).left ι) + H1 ⊥ F (w - ∫ v, J v) := by
  obtain ⟨S, c, o⟩ := exists_lies F
  obtain ⟨I, d, h, o'⟩ := exists_dom σ r c
  have s n := (Lies.apart_compl o (o' n)).symm
  have e n : exc (σ.Γw k w F) (σ.Γ k ((I n).pow ι)) = H0 ⊥ F w - H0 ⊥ (F ⊓ (I n).pow ι) w := by
    rw [excess_eq_rank_sub_rank_inf₂, σ.rk_Γw f p l, ← σ.rk_inf_T (by in_class) p l (F := _ ⊓ _), σ.Γ_inf k f (by in_class), inf_right_comm]; rfl
  have t := ((continuous_excess₃ (continuous_const (y := σ.Γw k w F)) continuous_id).tendsto _).comp (tendsto_pow d h k ι)
  simp only [Function.comp_def, id, e] at t
  have u x : Tendsto (fun n => H0 (F ⊓ (I n).pow ι) F x - H1 (F ⊓ (I n).pow ι) F x) atTop (𝓝 (lenMod J F)) := by
    simpa [H0_sub_H1, rk_inf_pow (s _).symm.indep] using
      ((tendsto_height_inf h s).sub_const (height F)).add (((h.rk.const_mul (rk (sat F))).const_sub (rk (sat F))).const_mul x)
  constructor
  · refine ge_of_tendsto (by simpa using (tendsto_H1 (bot_le (a := F))).const_add (lenMod J F)) ((eventually_ge_atTop w).mono fun x l => ?_)
    refine le_of_tendsto_of_tendsto' t ((u x).add_const _) fun n => ?_
    have i : F ⊓ (I n).pow ι ≤ F := inf_le_left
    linarith [H0_subadd bot_le i w, H0_mono i l, H1_quot_le bot_le i x]
  have t' := t.add ((h.H1.const_mul (rk (sat F))).add (h.rk.mul_const (H1 ⊥ F (w - ∫ v, J v))))
  rw [mul_zero, zero_add, one_mul] at t'
  refine le_of_tendsto_of_tendsto' (u w) t' fun n => ?_
  have a := H1_product_le (I n) F (∫ v, J v) (w - ∫ v, J v)
  rw [add_sub_cancel, ← H1_smul] at a
  rw [H0_sub_H1, H0_bot, H0_bot]
  linarith [H1_le_of_sat_le bot_le (le_inf (smul_le_self (I n) F) (smul_le_pow ..)) (by simp [sat_smul (s n)]) w, H1_nonneg (bot_le (a := F)) w]

theorem excess_le_lenMod (f : σ.Dom F) (r : C.Regular A J) (k) : exc (σ.Γ k F) ((σ.van k J).left ι) ≤ lenMod J F := by
  simpa using (exc_le_lenMod_and_lenMod_le σ f r k.cast_nonneg le_rfl).1

theorem lenMod_le (f : σ.Dom F) (r : C.Regular A J) (k : ℕ) : lenMod J F ≤ exc (σ.Γ k F) ((σ.van k J).left ι) + H1 ⊥ F (k - ∫ v, J v) := by
  simpa using (exc_le_lenMod_and_lenMod_le σ f r k.cast_nonneg le_rfl).2

theorem layer {B X : L.Sub ι} (f : σ.Dom (sheaf B)) (c : C X) (o : On σ.sitesᶜ X) (r' : C.Regular A J') (r : C.Regular A J) (l : J' ≤ᵐ[volume] J) (k) :
    exc (σ.Γ k (sheaf B) ⊓ (σ.van k J').left ι) ((σ.van k J).left ι ⊔ X.right (Fin k)) ≤
      lenMod (J - J') (sheaf B ⊔ sheaf X) - rk X * ∫ v, (J - J') v := by
  wlog big : ∫ v, J v ≤ k generalizing k
  · have l := le_max_left k ⌈∫ v, J v⌉₊
    refine le_trans ?_ ((excess_comap_le₄ ((Mat.widen l).left ι) _ _).trans (this _ (Nat.ceil_le.1 (le_max_right ..))))
    grw [comap_left_sup_right l (On.indep_compl (on_van σ _ J) o), Lin.Sub.comap_inf, σ.comap_widen, ← left_comap, comap_van, comap_van]
  obtain ⟨S, n, a, b⟩ := Site.exists_large ((eventually_lies (sheaf B)).and (eventually_lies (sheaf X)))
  obtain ⟨I, d, h, s⟩ := exists_dom σ r' n
  have sG n := (Lies.apart_compl ((Lies S).sup a b) (s n)).symm
  have sX n := (Lies.apart_compl b (s n)).symm
  have sF n := (Lies.apart_compl a (s n)).symm
  have i := r.choose_spec.2.integrable
  have x := σ.dom_const c o
  have e := lenMod_le σ x r k
  rw [(above_of_height (height_neutral (C.neutral c)) ⊥).H1_eq bot_le (by linarith)] at e
  have t := ((continuous_excess₃ (continuous_const (y := σ.Γ k (sheaf B)) |>.inf continuous_id)
    (continuous_const (y := (σ.van k J).left ι ⊔ X.right (Fin k)))).tendsto _).comp (tendsto_pow d h k ι)
  have u := ((h.lenMod.const_mul (Nat.card ι : ℝ)).add_const (lenMod (J - J') (sheaf B ⊔ sheaf X))).sub
    (((h.rk.mul_const (∫ v, J v)).sub h.height).const_mul (rk X))
  rw [mul_zero, zero_add, one_mul, ← integral_sub' i h.1] at u
  refine le_of_tendsto_of_tendsto' t u fun n => ?_
  have g : σ.Dom (I n • (sheaf B ⊔ sheaf X) ⊔ sheaf X) :=
    σ.Dom.sup ⟨C.sheaves_smul (d n).1 (σ.Dom.sup f x).1, Lies.smul (d n).2 (σ.Dom.sup f x).2⟩ x
  have m := lenMod_smul_le (sG n) h.1 (i.sub h.1) h.2 (l.mono fun _ => sub_nonneg.2)
  have q := lenMod_sup_sub_le i (smul_le_smul_right (sG n) le_sup_right) (sheaf X)
  rw [add_sub_cancel] at m
  rw [sup_eq_right.2 (smul_le_self (I n) (sheaf X)), smul_def _ (sheaf X), lenMod_reindex, lenMod_product_sheaf (C.bundle_of_constant c) (sX n)] at q
  have y := excess_le_lenMod σ g r k
  have z := mul_le_mul_of_nonneg_left (add_le_height i (I n)) (rk_nonneg X)
  simp only [Function.comp, id]
  rw [← σ.Γ_inf k f (by in_class), ← σ.Γ_const k c o]
  refine (excess_mono₃ (σ.Γ_mono (by in_class) g (le_sup_of_le_left ((smul_sheaf (sF n)).ge.trans (smul_le_smul_right (sG n) le_sup_left)))) le_rfl).trans ?_
  unfold exc at *
  rw [sup_comm ((σ.van k J).left ι), ← sup_assoc, sup_eq_left.2 (σ.Γ_mono x g le_sup_right)]
  linarith [mul_nonneg (rk_nonneg X) (hiddenDegree_nonneg (I n))]

end GaussianFoundations.Vanishing
