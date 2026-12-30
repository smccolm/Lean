-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Tail

noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {F G : L.Sheaf ι} {X Y : L.Sub ι} {a b : ℝ}

theorem lintegral_min_eq (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] (a : ℝ) :
    ∫⁻ e, min e (.ofReal a) ∂ν = .ofReal (∫ b in Ioc 0 a, ν.real (Ioi (.ofReal b))) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((antitone_real_Ioi ν).intervalIntegrable (a := 0) (b := a)).1 (.of_forall fun _ => by simp)]
  have m : MeasurableSet {p : ℝ × ℝ≥0∞ | ENNReal.ofReal p.1 < p.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  convert (Measure.prod_apply_symm (μ := volume.restrict (Ioc 0 a)) (ν := ν) m).symm.trans (Measure.prod_apply m) with e b
  · rw [← restrict_Ioo_eq_restrict_Ioc, Measure.restrict_apply' measurableSet_Ioo]
    obtain rfl | he := eq_or_ne e ∞
    · simp
    rw [show _ ∩ Ioo 0 a = Ioo 0 (min e.toReal a) by
      ext x; by_cases h : 0 < x <;> simp [h]; simp [ENNReal.ofReal_lt_iff_lt_toReal h.le he]]
    simp [he]
  · exact ofReal_measureReal

section
variable [Orders L] {v : L.Place}

theorem integrableOn_sub_tail (F : L.Sheaf ι) (c v a b) : IntegrableOn (fun x => c - tail F v x) (Ioc a b) :=
  (integrableOn_const (by simp)).sub (integrableOn_tail F v a b)

@[simp] theorem lenTo_nonneg (F : L.Sheaf ι) (v a) : 0 ≤ lenTo F v a := integral_nonneg fun _ => by simp
theorem lenTo_of_nonpos (h : a ≤ 0) : lenTo F v a = 0 := by simp [lenTo, h]
@[simp] theorem lenTo_zero (F : L.Sheaf ι) (v) : lenTo F v 0 = 0 := lenTo_of_nonpos le_rfl

theorem lenTo_eq (F : L.Sheaf ι) (v) (h : 0 ≤ a) : lenTo F v a = Nat.card ι * a - ∫ b in Ioc 0 a, tail F v b := by
  rw [lenTo, integral_sub (integrable_const _) (integrableOn_tail F v 0 a)]; simp [h, mul_comm]

theorem lintegral_min_law (F : L.Sheaf ι) (v) (h : 0 ≤ a) : ∫⁻ e, min e (.ofReal a) ∂law F v = .ofReal (Nat.card ι * a - lenTo F v a) := by
  rw [lintegral_min_eq, lenTo_eq F v h, sub_sub_cancel]; rfl

theorem lenTo_sub (F : L.Sheaf ι) (v) (h0 : 0 ≤ a) (h : a ≤ b) : lenTo F v b - lenTo F v a = ∫ x in Ioc a b, (Nat.card ι - tail F v x) := by
  rw [lenTo, ← Ioc_union_Ioc_eq_Ioc h0 h, setIntegral_union (by simp) measurableSet_Ioc (integrableOn_sub_tail ..) (integrableOn_sub_tail ..),
    lenTo, add_sub_cancel_left]

theorem le_lenTo_sub (F : L.Sheaf ι) (v) (h0 : 0 ≤ a) (h : a ≤ b) : (b - a) * (Nat.card ι - tail F v a) ≤ lenTo F v b - lenTo F v a := by
  rw [lenTo_sub F v h0 h]
  refine le_trans (by simp [h]) (setIntegral_mono_on (integrableOn_const (by simp)) (integrableOn_sub_tail ..) measurableSet_Ioc
    fun x hx => sub_le_sub_left (antitone_tail F v hx.1.le) _)

theorem lenTo_sub_le (F : L.Sheaf ι) (v) (h0 : 0 ≤ a) (h : a ≤ b) : lenTo F v b - lenTo F v a ≤ (b - a) * (Nat.card ι - tail F v b) := by
  rw [lenTo_sub F v h0 h]
  refine le_trans (setIntegral_mono_on (integrableOn_sub_tail ..) (integrableOn_const (by simp)) measurableSet_Ioc
    fun x hx => sub_le_sub_left (antitone_tail F v hx.2) _) (by simp [h])

theorem le_lenTo (F : L.Sheaf ι) (v) (h : 0 ≤ a) : a * (Nat.card ι - tail F v 0) ≤ lenTo F v a := by simpa using le_lenTo_sub F v le_rfl h
theorem lenTo_le (F : L.Sheaf ι) (v) (h : 0 ≤ a) : lenTo F v a ≤ a * (Nat.card ι - tail F v a) := by simpa using lenTo_sub_le F v le_rfl h

theorem lenTo_max_zero (F : L.Sheaf ι) (v a) : lenTo F v (max a 0) = lenTo F v a := by
  obtain h | h := le_total a 0 <;> simp [h, lenTo_of_nonpos]

theorem monotone_lenTo (F : L.Sheaf ι) (v) : Monotone (lenTo F v) := fun a b h => by
  rw [← lenTo_max_zero F v a, ← lenTo_max_zero F v b, ← sub_nonneg]
  have l := max_le_max_right 0 h
  exact (mul_nonneg (sub_nonneg.2 l) (by simp)).trans (le_lenTo_sub F v (le_max_right ..) l)

theorem hasDerivWithinAt_lenTo (F : L.Sheaf ι) (v) (h : 0 ≤ a) : HasDerivWithinAt (lenTo F v) (Nat.card ι - tail F v a) (Ici a) a := by
  have m : Monotone fun x => Nat.card ι - tail F v x := fun _ _ h => sub_le_sub_left (antitone_tail F v h) _
  refine (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici a) (t := Ioi a) (a := 0) m.intervalIntegrable
    m.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousWithinAt_const.sub ((continuousWithinAt_tail F v a).mono Ioi_subset_Ici_self))).congr_of_mem (fun x hx => ?_) self_mem_Ici
  exact (intervalIntegral.integral_of_le (h.trans hx)).symm

theorem lenMod_congr {J K : L.Place → ℝ} (h : J =ᵐ[volume] K) (F : L.Sheaf ι) : lenMod J F = lenMod K F :=
  integral_congr_ae (h.mono fun v h => by simp only [h])

@[simp] theorem lenMod_nonneg (J) (F : L.Sheaf ι) : 0 ≤ lenMod J F := integral_nonneg fun _ => by simp
@[simp] theorem lenMod_zero (F : L.Sheaf ι) : lenMod 0 F = 0 := by simp [lenMod]

end

variable [Smith L] {v : L.Place} {J K : L.Place → ℝ}

@[fun_prop] theorem _root_.Measurable.lenTo {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v)
    (ha : Measurable a) : Measurable fun x => lenTo F (v x) (a x) := by
  simp only [Places.lenTo, ← integral_indicator measurableSet_Ioc]
  refine (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_)).measurable
  exact Measurable.indicator (s := {p : α × ℝ | 0 < p.2 ∧ p.2 ≤ a p.1}) (f := fun p => Nat.card ι - tail F (v p.1) p.2) (by fun_prop)
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop)))

theorem lenTo_sub_le_rk (F : L.Sheaf ι) (v) (h : a ≤ b) : lenTo F v b - lenTo F v a ≤ rk (sat F) * (b - a) := by
  rw [← lenTo_max_zero F v a, ← lenTo_max_zero F v b, mul_comm]
  refine (lenTo_sub_le F v (le_max_right ..) (max_le_max_right 0 h)).trans (mul_le_mul (by grind) ?_ (by simp) (sub_nonneg.2 h))
  exact sub_le_comm.1 (corank_le_tail ..)

theorem abs_lenTo_sub_le (F : L.Sheaf ι) (v a b) : |lenTo F v a - lenTo F v b| ≤ rk (sat F) * |a - b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this _ _ (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (monotone_lenTo F v h))]; exact lenTo_sub_le_rk F v h

@[fun_prop] theorem continuous_lenTo (F : L.Sheaf ι) (v) : Continuous (lenTo F v) :=
  (LipschitzWith.of_dist_le' (abs_lenTo_sub_le F v)).continuous

theorem lenTo_le_rk (F : L.Sheaf ι) (v) (h : 0 ≤ a) : lenTo F v a ≤ rk (sat F) * a := by simpa using lenTo_sub_le_rk F v h
theorem lenTo_sheaf (hX : Bdl X) (v) (h : 0 ≤ a) : lenTo (sheaf X) v a = rk X * a := by simp [lenTo, tail_sheaf, sheafCorank_sheaf hX, h, mul_comm]
theorem lenTo_top (v) (h : 0 ≤ a) : lenTo (⊤ : L.Sheaf ι) v a = Nat.card ι * a := by simp [lenTo, h, mul_comm]
@[simp] theorem lenTo_bot (v a) : lenTo (⊥ : L.Sheaf ι) v a = 0 := by simp [lenTo]
@[simp] theorem lenTo_move (g) (F : L.Sheaf ι) : lenTo (move g F) = lenTo F := by ext; simp [lenTo]
@[simp] theorem lenTo_reindex (e : ι ≃ κ) (F : L.Sheaf ι) : lenTo (F.reindex e) = lenTo F := by ext; simp [lenTo, Nat.card_congr e]

@[gcongr] theorem lenTo_mono (h : F ≤ G) (v) (l : a ≤ b) : lenTo F v a ≤ lenTo G v b :=
  (integral_mono (integrableOn_sub_tail ..) (integrableOn_sub_tail ..) fun x => sub_le_sub_left (tail_anti h v x) _).trans (monotone_lenTo G v l)

@[simp] theorem lenTo_prod (F : L.Sheaf ι) (G : L.Sheaf κ) (v a) : lenTo (F.prod G) v a = lenTo F v a + lenTo G v a := by
  rw [lenTo, lenTo, lenTo, ← integral_add (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
  congr; ext; simp [tail_prod, Nat.card_sum]; ring

theorem lenTo_sup_sub_le (h : F ≤ G) (H : L.Sheaf ι) (v a) : lenTo (G ⊔ H) v a - lenTo (F ⊔ H) v a ≤ lenTo G v a - lenTo F v a := by
  simpa [← Lin.Sub.sup_eq_map] using lenTo_map_le (.fst + .snd) (F := F.prod H) (G := G.prod H) (inf_le_inf_right _ (Lin.Sub.comap_mono _ h)) v a

theorem lenTo_sup_add_inf (F G : L.Sheaf ι) (v a) : lenTo (F ⊔ G) v a + lenTo (F ⊓ G) v a ≤ lenTo F v a + lenTo G v a := by
  have := lenTo_sup_sub_le (inf_le_left : F ⊓ G ≤ F) G v a
  rw [sup_eq_right.2 (inf_le_right (a := F))] at this; linarith

theorem lenTo_map_sheaf_le (f : Mat ι κ) (hX : Bdl X) (hY : Bdl Y) (v) (h : 0 ≤ a) :
    lenTo ((sheaf X).map f) v a ≤ lenTo ((sheaf Y).map f) v a + exc X Y * a := by
  rw [← sub_le_iff_le_add', lenTo, lenTo, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
  refine (integral_mono (g := fun _ => exc X Y) ((integrableOn_sub_tail ..).sub (integrableOn_sub_tail ..)) (integrableOn_const (by simp))
    fun x => ?_).trans (by simp [h, mul_comm])
  dsimp; linarith [tail_map_le f hY hX v x]

theorem ae_rk_mul_le (F : L.Sheaf ι) : ∀ᵐ v : L.Place, ∀ a, rk (sat F) * a ≤ lenTo F v a + locLen F v := by
  filter_upwards [ae_integrableOn_tail F] with v h a
  obtain ha | ha := le_total a 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by simp) ha).trans (add_nonneg (by simp) (by simp))
  have : ∫ b in Ioc 0 a, (tail F v b - sheafCorank F) ≤ locLen F v := setIntegral_mono_set h (.of_forall fun a => sub_nonneg.2 (corank_le_tail F v a))
    (Ioc_subset_Ioi_self : Ioc 0 a ⊆ _).eventuallyLE
  rw [integral_sub (integrableOn_tail ..) (integrable_const _)] at this
  simp [ha, sheafCorank] at this
  rw [lenTo_eq F v ha]; linarith

theorem integrable_lenTo (F : L.Sheaf ι) (h : Integrable J) : Integrable fun v => lenTo F v (J v) :=
  (h.abs.const_mul (rk (sat F))).mono' ((measurable_fst.lenTo (F := F) measurable_snd).comp_aemeasurable
    (aemeasurable_id.prodMk h.aemeasurable)).aestronglyMeasurable (.of_forall fun v => by simpa using abs_lenTo_sub_le F v (J v) 0)

@[simp] theorem lenMod_bot (J) : lenMod J (⊥ : L.Sheaf ι) = 0 := by simp [lenMod]
@[simp] theorem lenMod_move (J g) (F : L.Sheaf ι) : lenMod J (move g F) = lenMod J F := by simp [lenMod]
@[simp] theorem lenMod_reindex (J) (e : ι ≃ κ) (F : L.Sheaf ι) : lenMod J (F.reindex e) = lenMod J F := by simp [lenMod]

theorem lenMod_sheaf (h0 : 0 ≤ᵐ[volume] J) (h : Bdl X) : lenMod J (sheaf X) = rk X * ∫ v, J v := by
  rw [← integral_const_mul]; exact integral_congr_ae (h0.mono fun v => lenTo_sheaf h v)

theorem lenMod_top (h0 : 0 ≤ᵐ[volume] J) : lenMod J (⊤ : L.Sheaf ι) = Nat.card ι * ∫ v, J v := by
  simpa using lenMod_sheaf h0 (X := (⊤ : L.Sub ι)) (by simp)

variable (hJ : Integrable J)
include hJ

theorem lenMod_mono (h : F ≤ G) : lenMod J F ≤ lenMod J G :=
  integral_mono (integrable_lenTo F hJ) (integrable_lenTo G hJ) fun v => lenTo_mono h v le_rfl

theorem lenMod_mono_left (h : K ≤ᵐ[volume] J) (F : L.Sheaf ι) : lenMod K F ≤ lenMod J F :=
  integral_mono_of_nonneg (.of_forall fun _ => by simp) (integrable_lenTo F hJ) (h.mono fun v h => monotone_lenTo F v h)

theorem lenMod_le_rk (h0 : 0 ≤ᵐ[volume] J) (F : L.Sheaf ι) : lenMod J F ≤ rk (sat F) * ∫ v, J v :=
  (lenMod_mono hJ (le_sheaf_sat F)).trans_eq (lenMod_sheaf h0 (isBundle_sat F))

theorem abs_lenMod_sub_le (hK : Integrable K) (F : L.Sheaf ι) : |lenMod J F - lenMod K F| ≤ rk (sat F) * ∫ v, |J v - K v| := by
  rw [lenMod, lenMod, ← integral_sub (integrable_lenTo F hJ) (integrable_lenTo F hK), ← integral_const_mul]
  exact norm_integral_le_of_norm_le (G := ℝ) ((hJ.sub hK).abs.const_mul _) (.of_forall fun v => abs_lenTo_sub_le F v _ _)

theorem lenMod_prod (F : L.Sheaf ι) (G : L.Sheaf κ) : lenMod J (F.prod G) = lenMod J F + lenMod J G := by
  simpa [lenMod] using integral_add (integrable_lenTo F hJ) (integrable_lenTo G hJ)

theorem lenMod_sub (F G : L.Sheaf ι) : lenMod J G - lenMod J F = ∫ v, (lenTo G v (J v) - lenTo F v (J v)) :=
  (integral_sub (integrable_lenTo G hJ) (integrable_lenTo F hJ)).symm

theorem lenMod_map_sub_le (f : Mat ι κ) (h : F ≤ G) : lenMod J (G.map f) - lenMod J (F.map f) ≤ lenMod J G - lenMod J F := by
  simp only [lenMod_sub hJ]
  exact integral_mono ((integrable_lenTo _ hJ).sub (integrable_lenTo _ hJ)) ((integrable_lenTo _ hJ).sub (integrable_lenTo _ hJ))
    fun v => lenTo_map_le f h v _

theorem lenMod_map_le (f : Mat ι κ) (F : L.Sheaf ι) : lenMod J (F.map f) ≤ lenMod J F := by simpa using lenMod_map_sub_le hJ f (bot_le (a := F))

theorem lenMod_sup_sub_le (h : F ≤ G) (H : L.Sheaf ι) : lenMod J (G ⊔ H) - lenMod J (F ⊔ H) ≤ lenMod J G - lenMod J F := by
  simpa [← Lin.Sub.sup_eq_map, lenMod_prod hJ] using
    lenMod_map_sub_le hJ (.fst + .snd) (F := F.prod H) (G := G.prod H) (inf_le_inf_right _ (Lin.Sub.comap_mono _ h))

theorem lenMod_sup_add_inf (F G : L.Sheaf ι) : lenMod J (F ⊔ G) + lenMod J (F ⊓ G) ≤ lenMod J F + lenMod J G := by
  have := lenMod_sup_sub_le hJ (inf_le_left : F ⊓ G ≤ F) G
  rw [sup_eq_right.2 (inf_le_right (a := F))] at this; linarith

theorem lenMod_sup_le (F G : L.Sheaf ι) : lenMod J (F ⊔ G) ≤ lenMod J F + lenMod J G := by
  linarith [lenMod_sup_add_inf hJ F G, lenMod_nonneg J (F ⊓ G)]

theorem lenMod_map_sheaf_le (h0 : 0 ≤ᵐ[volume] J) (f : Mat ι κ) (hX : Bdl X) (hY : Bdl Y) :
    lenMod J ((sheaf X).map f) ≤ lenMod J ((sheaf Y).map f) + exc X Y * ∫ v, J v := by
  rw [← integral_const_mul, lenMod, lenMod, ← integral_add (integrable_lenTo _ hJ) (hJ.const_mul _)]
  exact integral_mono_ae (integrable_lenTo _ hJ) ((integrable_lenTo _ hJ).add (hJ.const_mul _)) (h0.mono fun v => lenTo_map_sheaf_le f hX hY v)

theorem add_le_height (F : L.Sheaf ι) : hid F + rk (sat F) * (∫ v, J v) - lenMod J F ≤ height F := by
  have := integral_mono_ae (hJ.const_mul (rk (sat F))) ((integrable_lenTo F hJ).add (integrable_locLen F))
    ((ae_rk_mul_le F).mono fun v h => h (J v))
  rw [integral_add' (integrable_lenTo F hJ) (integrable_locLen F), integral_const_mul, integral_locLen] at this
  rw [lenMod]; linarith

theorem ht_add_le_height (F : L.Sheaf ι) : ht (sat F) + rk (sat F) * (∫ v, J v) - lenMod J F ≤ height F := by
  linarith [add_le_height hJ F, ht_sat_le_hiddenDegree F]

end GaussianFoundations.Places
