-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Length
import GaussianModel.Foundations.Places.WordSheaves

noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} {I I' : L.Sheaf Unit} {X : L.Sub ι}
  {Y : L.Sub κ} {Q : L.Sub Unit}

@[simp] theorem sheafCorank_move (g) (F : L.Sheaf ι) : sheafCorank (move g F) = sheafCorank F := by simp [sheafCorank]
@[simp] theorem cork_pow_eq_card_mul (I : L.Sheaf Unit) : sheafCorank (I.pow ι) = Nat.card ι * sheafCorank I := by simp [sheafCorank]; ring

theorem sheafCorank_sup_pow (h : Sheaf.Apart I F) : sheafCorank (F ⊔ I.pow ι) = sheafCorank F * sheafCorank I := by
  simp [sheafCorank, rk_sup_pow h.symm.indep]; ring

theorem cork_sup_add_cork_inf (F G : L.Sheaf ι) : sheafCorank (F ⊔ G) + sheafCorank (F ⊓ G) = sheafCorank F + sheafCorank G := by
  simp only [sheafCorank, Hom.map_sup, Hom.map_inf]; linarith [rk_sup_add_inf (sat F) (sat G)]

section
variable [Smith L]

@[simp] theorem locLen_move (g) (F : L.Sheaf ι) : locLen (move g F) = locLen F := by ext; simp [locLen]
@[simp] theorem hiddenDegree_move (g) (F : L.Sheaf ι) : hid (move g F) = hid F := by simp [hid]

theorem law_sheaf (h : Bdl X) (v : L.Place) :
    law (sheaf X) v = (rk X).toNNReal • .dirac 0 + (Nat.card ι - rk X).toNNReal • .dirac ∞ := by
  refine ext_of_real_Ioi ((measureReal_eq_measureReal_iff).1 ?_) fun a _ => (tail_sheaf X v a).trans ?_ <;>
    simp [measureReal_add_apply, rk_le_card X, sheafCorank_sheaf h]

theorem ae_law_finite (F : L.Sheaf ι) : ∀ᵐ v : L.Place,
    law F v {∞}ᶜ = .ofReal (rk (sat F)) ∧ ∫⁻ e in {∞}ᶜ, e ∂law F v = .ofReal (locLen F v) := by
  filter_upwards [ae_tendsto_tail F, ae_integrableOn_tail F] with v t i
  have c : (law F v).real {∞} = sheafCorank F := by
    have := (ENNReal.tendsto_toReal (measure_ne_top (law F v) _)).comp (tendsto_measure_iInter_atTop (s := fun a : ℝ => Ioi (ENNReal.ofReal a))
      (fun _ => nullMeasurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi (by gcongr)) ⟨0, by simp⟩)
    rw [← tendsto_nhds_unique this t, Measure.real]; congr; ext e
    exact ⟨by simp +contextual, fun h => by_contra fun n : e ≠ ∞ => by simpa [n] using mem_iInter.1 h e.toReal⟩
  refine ⟨by rw [← ofReal_measureReal, measureReal_compl (by simp), c]; simp [sheafCorank], ?_⟩
  have l := lintegral_eq_lintegral_meas_lt ((law F v).restrict {∞}ᶜ) (f := ENNReal.toReal) (.of_forall (by simp)) (by fun_prop)
  rw [locLen, ofReal_integral_eq_lintegral_ofReal i (.of_forall fun a => sub_nonneg.2 (corank_le_tail F v a))]
  refine ((setLIntegral_congr_fun (s := {∞}ᶜ) (by simp) fun e h => (ENNReal.ofReal_toReal h).symm).trans l).trans
    (setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_)
  rw [← c, tail, ← measureReal_sdiff (by simp) (by simp), ofReal_measureReal, Measure.restrict_apply' (by simp)]
  congr 1; ext e; exact and_congr_left fun h => (ENNReal.ofReal_lt_iff_lt_toReal ha.le h).symm

theorem hiddenDegree_sup_add_inf {G : L.Sheaf ι} (h : ∀ v a, tail (F ⊔ G) v a + tail (F ⊓ G) v a = tail F v a + tail G v a) :
    hid (F ⊔ G) + hid (F ⊓ G) = hid F + hid G := by
  have : ∫ v, (locLen (F ⊔ G) v + locLen (F ⊓ G) v) = ∫ v, (locLen F v + locLen G v) := integral_congr_ae <| by
    filter_upwards [ae_integrableOn_tail (F ⊔ G), ae_integrableOn_tail (F ⊓ G), ae_integrableOn_tail F, ae_integrableOn_tail G] with v a b c d
    simp only [locLen, ← integral_add a b, ← integral_add c d]
    congr; ext x; linarith [h v x, cork_sup_add_cork_inf F G]
  simp only [integral_add, integrable_locLen, integral_locLen] at this
  linarith [height_sup_add_inf F G]

theorem product_of_law (h : Sheaf.Apart F G) (l : ∀ v : L.Place, law (F ⊠ G) v = law F v ∗ law G v) :
    hid (F ⊠ G) = rk (sat G) * hid F + rk (sat F) * hid G := by
  have : ∫ v, locLen (F ⊠ G) v = ∫ v, (locLen F v * rk (sat G) + rk (sat F) * locLen G v) := integral_congr_ae <| by
    filter_upwards [ae_law_finite (F ⊠ G), ae_law_finite F, ae_law_finite G] with v a b c
    have m : MeasurableSet ({∞}ᶜ : Set ℝ≥0∞) := by simp
    have e (x y : ℝ≥0∞) : indicator {∞}ᶜ (fun e => e) (x + y) = indicator {∞}ᶜ (fun x => indicator {∞}ᶜ (x + ·) y) x := by
      by_cases x = ∞ <;> by_cases y = ∞ <;> simp [*]
    have e' (x : ℝ≥0∞) : ∫⁻ y, indicator {∞}ᶜ (fun x => indicator {∞}ᶜ (x + ·) y) x ∂law G v =
        indicator {∞}ᶜ (fun x => x * .ofReal (rk (sat G)) + .ofReal (locLen G v)) x := by
      by_cases hx : x = ∞ <;> simp [hx]
      rw [lintegral_add_left measurable_const]; simp [c]
    rw [← ENNReal.ofReal_eq_ofReal_iff (by simp) (by have := locLen_nonneg F v; have := locLen_nonneg G v; simp [add_nonneg, mul_nonneg]), ← a.2, l,
      ← lintegral_indicator m, Measure.lintegral_conv (measurable_id'.indicator m)]
    simp only [e, e']
    rw [lintegral_indicator m, lintegral_add_right _ measurable_const, lintegral_mul_const _ measurable_id']
    simp [b, ENNReal.ofReal_add, mul_nonneg, ENNReal.ofReal_mul, mul_comm]
  rw [integral_add ((integrable_locLen F).mul_const _) ((integrable_locLen G).const_mul _), integral_mul_const, integral_const_mul] at this
  simp only [integral_locLen, height_product h] at this
  linarith

end

variable [Places L]

theorem law_smul (h : Sheaf.Apart I F) (v : L.Place) : law (I • F) v = law I v ∗ law F v := by rw [smul_def, law_reindex, law_product h]
theorem law_mul (h : Sheaf.Apart I I') (v : L.Place) : law (I * I') v = law I v ∗ law I' v := law_smul h v

theorem tail_sup_pow (h : Sheaf.Apart I F) (v a) : tail (F ⊔ I.pow ι) v a = tail F v a * tail I v a := by
  obtain ⟨S, h, k⟩ := h
  simpa using tail_sup_inf h k (Class.top _) le_top v a

theorem tail_inf_pow (h : Sheaf.Apart I F) (v a) : tail (F ⊓ I.pow ι) v a = tail F v a + (Nat.card ι - tail F v a) * tail I v a := by
  obtain ⟨S, h, k⟩ := h
  simpa using tail_sup_inf h (Class.bot _) k bot_le v a

@[simp] theorem tail_pow (I : L.Sheaf Unit) (v a) : tail (I.pow ι) v a = Nat.card ι * tail I v a := by
  simpa using tail_sup_pow (F := (⊥ : L.Sheaf ι)) (I := I) (by simp) v a

theorem tail_sup (h : Sheaf.Apart I I') (v a) : tail (I ⊔ I') v a = tail I v a * tail I' v a := by
  simpa [pow_unit] using tail_sup_pow h.symm v a

theorem tail_inf (h : Sheaf.Apart I I') (v a) : tail (I ⊓ I') v a = 1 - (1 - tail I v a) * (1 - tail I' v a) := by
  have := tail_inf_pow h.symm v a
  simp [pow_unit] at this; linarith

theorem hiddenDegree_product (h : Sheaf.Apart F G) : hid (F ⊠ G) = rk (sat G) * hid F + rk (sat F) * hid G := product_of_law h (law_product h)
theorem hiddenDegree_smul (h : Sheaf.Apart I F) : hid (I • F) = rk (sat F) * hid I + rk (sat I) * hid F := by rw [smul_def, hiddenDegree_reindex, hiddenDegree_product h]
theorem hiddenDegree_mul (h : Sheaf.Apart I I') : hid (I * I') = rk (sat I') * hid I + rk (sat I) * hid I' := hiddenDegree_smul h
@[simp] theorem hiddenDegree_pow (I : L.Sheaf Unit) : hid (I.pow ι) = Nat.card ι * hid I := by simpa using hiddenDegree_smul (I := I) (F := (⊤ : L.Sheaf ι)) (by simp)

theorem hiddenDegree_inf_pow (h : Sheaf.Apart I F) : hid (F ⊓ I.pow ι) = rk (sat F) * hid I + rk (sat I) * hid F := by
  have := hiddenDegree_sup_add_inf (F := F) (G := I.pow ι) fun v a => by rw [tail_sup_pow h, tail_inf_pow h, tail_pow]; ring
  simp [hiddenLength_sup_pow h, sheafCorank] at this; linarith

theorem hiddenPart_sup (h : Sheaf.Apart I I') : hid (I ⊔ I') = sheafCorank I' * hid I + sheafCorank I * hid I' := by simpa [pow_unit] using hiddenLength_sup_pow h.symm

theorem hiddenDegree_inf (h : Sheaf.Apart I I') : hid (I ⊓ I') = rk (sat I') * hid I + rk (sat I) * hid I' := by
  simpa [pow_unit, add_comm] using hiddenDegree_inf_pow h.symm

theorem tail_sheaf_product (hX : Bdl X) (h : Sheaf.Apart (sheaf X) G) (v a) :
    Nat.card (ι × κ) - tail (sheaf X ⊠ G) v a = rk X * (Nat.card κ - tail G v a) := by
  rw [tail, law_product h, law_sheaf hX, Measure.add_conv, ENNReal.smul_def, ENNReal.smul_def, Measure.conv_smul_left, Measure.conv_smul_left,
    Measure.dirac_zero_conv, Measure.dirac_conv, ← ENNReal.smul_def, ← ENNReal.smul_def, measureReal_add_apply]
  simp [rk_le_card X]; simp [tail, Measure.real]; ring

theorem tail_sheaf_smul (hQ : Bdl Q) (h : Sheaf.Apart (sheaf Q) F) (v a) : Nat.card ι - tail (sheaf Q • F) v a = rk Q * (Nat.card ι - tail F v a) := by
  simpa [smul_def] using tail_sheaf_product hQ h v a

theorem lenTo_sheaf_product (hX : Bdl X) (h : Sheaf.Apart (sheaf X) G) (v a) : lenTo (sheaf X ⊠ G) v a = rk X * lenTo G v a := by
  simp only [lenTo, tail_sheaf_product hX h, integral_const_mul]

theorem lenMod_sheaf_product (hX : Bdl X) (h : Sheaf.Apart (sheaf X) G) (J) : lenMod J (sheaf X ⊠ G) = rk X * lenMod J G := by
  simp only [lenMod, lenTo_sheaf_product hX h, integral_const_mul]

theorem lenMod_product_sheaf (hY : Bdl Y) (h : Sheaf.Apart F (sheaf Y)) (J) : lenMod J (F ⊠ sheaf Y) = rk Y * lenMod J F := by
  rw [product_comm, lenMod_reindex, lenMod_sheaf_product hY h.symm]

theorem lenMod_sheaf_smul (hQ : Bdl Q) (h : Sheaf.Apart (sheaf Q) F) (J) : lenMod J (sheaf Q • F) = rk Q * lenMod J F := by
  rw [smul_def, lenMod_reindex, lenMod_sheaf_product hQ h]

@[simp] theorem lenMod_left (J) (F : L.Sheaf ι) : lenMod J (F.left κ) = Nat.card κ * lenMod J F := by
  simpa using lenMod_product_sheaf (F := F) (Y := (⊤ : L.Sub κ)) (by simp) (by simp) J

@[simp] theorem lenMod_right (J) (F : L.Sheaf ι) : lenMod J (F.right κ) = Nat.card κ * lenMod J F := by
  simpa using lenMod_sheaf_product (G := F) (X := (⊤ : L.Sub κ)) (by simp) (by simp) J

end GaussianFoundations.Places
