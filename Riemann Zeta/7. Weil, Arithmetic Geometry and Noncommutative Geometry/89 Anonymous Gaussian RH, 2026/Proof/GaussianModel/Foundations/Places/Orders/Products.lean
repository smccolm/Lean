-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Orders.SmithSheafOrder
import GaussianModel.Foundations.Places.QuotientProducts

noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} {I I' X Y Q : L.Sheaf Unit}

theorem real_add {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s) :
    (μ + ν).real s = μ.real s + ν.real s := measureReal_add_apply

/-- `lat I (sheaf (sat I))`, as used in `Places.Proof.own_mul_inf_sub_formulas`, `Places.Proof.height_sup`. -/
def own (I : L.Sheaf Unit) : Lat L := lat I (sheaf (sat I))

theorem isLat_sheaf_sat (h : I ≠ ⊥) : IsLat I (sheaf (sat I)) := ⟨le_sheaf_sat I, by simp, (rk_nonneg _).lt_of_ne' (by simpa)⟩

theorem cut_top_eq_cork_mul_add (I : L.Sheaf Unit) (z) : cut I ⊤ z = sheafCorank I * z.col + rk (sat I) * (own I ⊓ z).col := by
  obtain rfl | h := eq_or_ne I ⊥
  · simp [cut_bot]
  · rw [cut_top, own, (isLat_sheaf_sat h).col_inf, sat_sheaf (isBundle_sat I), mul_div_cancel₀ _ (by simpa)]

theorem tail_of_dens {x : Lat L} {σ} (d : Density True (fun z => col (Lim.of x ⊓ z)) σ) (e : I ≠ ⊥ → own I = x) (v a) :
    tail I v a = sheafCorank I + rk (sat I) * σ v (max a 0) := by
  simpa [tail_max] using (dens_tail I).unique ((Dens.one.mul (sheafCorank I)).add (Dens.mul (ψ := fun z => (x ⊓ z).col) (rk (sat I)) ⟨_, d, fun z => (Lim.of x ⊓ z).tendsto⟩))
    (fun z => by rw [cut_top_eq_cork_mul_add]; by_cases h : I = ⊥ <;> simp [h, e]) v (le_max_right a 0)

theorem tail_eq_cork_add_rk_mul_tails (I : L.Sheaf Unit) (v a) : tail I v a = sheafCorank I + rk (sat I) * tails (rand (Lim.of (own I))) v a := by
  rw [tail_of_dens (density _) fun _ => rfl]; simp [tails]

theorem law_eq_smul_dirac_add_smul_rand (I : L.Sheaf Unit) (v) : law I v = (sheafCorank I).toNNReal • .dirac ∞ + (rk (sat I)).toNNReal • rand (Lim.of (own I)) v := by
  refine ext_of_real_Ioi (by simp [← ENNReal.coe_add, ← Real.toNNReal_add]; simp [sheafCorank]) fun a _ => (tail_eq_cork_add_rk_mul_tails I v a).trans ?_
  rw [measureReal_add_apply]; simp [tails]

theorem own_mul_inf_sub_formulas (h : Sheaf.Apart I I') (n : I ≠ ⊥) (n' : I' ≠ ⊥) : own (I * I') = own I + own I' ∧ own (I ⊓ I') = own I ⊔ own I' ∧
    own I - own I' = lat (I ⊓ I') (sheaf (sat I) ⊓ I') ∧ IsLat (I ⊓ I') (sheaf (sat I) ⊓ I') := by
  have a := apart_sat h
  have b := (apart_sat h.symm).symm
  have c := apart_sat b
  have e : I * sheaf (sat I') ⊓ sheaf (sat I) * I' = I ⊓ I' := by
    rw [mul_sheaf a, sheaf_mul b]; have := le_sheaf_sat I; have := le_sheaf_sat I'; order
  have d := (isLat_sheaf_sat n).diff (isLat_sheaf_sat n')
  simp only [own, lat_add (isLat_sheaf_sat n) (isLat_sheaf_sat n'), lat_sup (isLat_sheaf_sat n) (isLat_sheaf_sat n'), lat_sub (isLat_sheaf_sat n) (isLat_sheaf_sat n'), e] at d ⊢
  simpa [sat_mul h, sheaf_inf, sheaf_mul b, sheaf_mul c] using d

theorem law_mul (h : Sheaf.Apart I I') (v : L.Place) : law (I * I') v = law I v ∗ law I' v := by
  refine ext_of_real_Ioi (by simp) fun a p => (tail_of_dens (x := own I + own I') (Lim.of_add (own I) _ ▸ density_add ..)
    (fun n => (own_mul_inf_sub_formulas h (by rintro rfl; simp at n) (by rintro rfl; simp at n)).1) v a).trans ?_
  simp only [law_eq_smul_dirac_add_smul_rand, Measure.add_conv, Measure.conv_add, ENNReal.smul_def, Measure.conv_smul_left, Measure.conv_smul_right]
  simp only [← ENNReal.smul_def]
  simp only [real_add, measureReal_nnreal_smul_apply, sheafCorank, rk_mul h]
  simp [rk_le_one, tails, Measure.dirac_conv, Measure.conv_dirac]; simp [Measure.real]; ring

theorem tail_inf (h : Sheaf.Apart I I') (v a) : tail (I ⊓ I') v a = 1 - (1 - tail I v a) * (1 - tail I' v a) := by
  rw [tail_of_dens (x := own I ⊔ own I') (Lim.of_sup (own I) _ ▸ density_sup ..)
    (fun n => (own_mul_inf_sub_formulas h (by rintro rfl; simp at n) (by rintro rfl; simp at n)).2.1), tail_eq_cork_add_rk_mul_tails I, tail_eq_cork_add_rk_mul_tails I']
  simp [sheafCorank, h.indep.rk_inf, tails]; ring

theorem isLat_mod (h : IsLat Y X) (I : L.Sheaf Unit) : IsLat (X * I ⊔ Y) X := h.upper le_sup_right (sup_le ((mul_le_inf ..).trans inf_le_left) h.le)

theorem cut_top_lat (h : IsLat Y X) (a : Sheaf.Apart Y I := by off_sites) (b : Sheaf.Apart X I := by off_sites) :
    cut I ⊤ (lat Y X) = (lat (X * I ⊔ Y) X).col := by
  simp (disch := off_sites) only [h.cut, ← Sheaf.mul_def, Sheaf.mul_top, (isLat_mod h I).col, len_of_ge (isLat_mod h I).le]

theorem cut_sup_top (h : Sheaf.Apart I I') (z) : cut (I ⊔ I') ⊤ z = sheafCorank I' * cut I ⊤ z + rk (sat I') * cut I ⊤ (own I' ⊓ z) := by
  obtain rfl | n := eq_or_ne I' ⊥
  · simp
  have := apart_sat h
  have o := isLat_sheaf_sat n
  fresh z Y X k (I.prod (I'.prod (sheaf (sat I'))))
  have m := isLat_mod k I
  convert cut_top_eq_cork_mul_add I' (lat (X * I ⊔ Y) X) using 1
  · simp (disch := off_sites) only [k.cut, m.cut, ← Sheaf.mul_def, Sheaf.mul_top, Sheaf.Apart.mul_sup]; congr 2; ac_rfl
  · rw [cut_top_lat k, own, lat_inf o k, lat_inf o m, cut_top_lat (o.min k)]
    simp (disch := off_sites) only [Sheaf.Apart.mul_sup]; congr 4; ac_rfl

theorem tail_sup (h : Sheaf.Apart I I') (v a) : tail (I ⊔ I') v a = tail I v a * tail I' v a := by
  have d : Dens (fun z => (own I ⊓ own I' ⊓ z).col) _ :=
    ⟨_, density_inf (Lim.of (own I)) (Lim.of (own I')), fun z => (Lim.of (own I) ⊓ Lim.of (own I') ⊓ z).tendsto⟩
  rw [← tail_max, (dens_tail (I ⊔ I')).unique (((dens_tail I).mul (sheafCorank I')).add ((((Dens.lat (own I')).mul (sheafCorank I)).add (d.mul (rk (sat I)))).mul (rk (sat I'))))
    (fun z => by rw [cut_sup_top h, cut_top_eq_cork_mul_add I (_ ⊓ _), Lattices.inf_assoc]) v (le_max_right a 0)]
  simp [tail_eq_cork_add_rk_mul_tails, tails]; ring

theorem height_sup (h : Sheaf.Apart I I') :
    height (I ⊔ I') = sheafCorank I' * height I + sheafCorank I * height I' + rk (sat I) * rk (sat I') * (own I ⊓ own I').col := by
  obtain rfl | n := eq_or_ne I ⊥; simp
  obtain rfl | n' := eq_or_ne I' ⊥; simp
  have c := apart_sat (apart_sat h.symm).symm
  have e := col_sup (own I) (own I')
  have m := height_mul c
  have p : rk (sat I) ≠ 0 := by simpa
  have q : rk (sat I') ≠ 0 := by simpa
  have k := isLat_sheaf_sat (I := I ⊓ I') fun e => mul_ne_zero p q (by rw [← h.indep.rk_inf, ← Hom.map_inf, e]; simp)
  rw [← (own_mul_inf_sub_formulas h n n').2.1] at e
  rw [sheaf_mul c] at m
  generalize own I ⊓ own I' = x at e
  simp only [col_eq, own, k.col, (isLat_sheaf_sat n).col, (isLat_sheaf_sat n').col] at e
  simp [sheaf_inf, m, h.indep.rk_inf] at e
  field_simp at e; rw [sheafCorank_unit, sheafCorank_unit]; linarith [height_sup_add_inf I I']

theorem hiddenPart_sup (h : Sheaf.Apart I I') : hid (I ⊔ I') = sheafCorank I' * hid I + sheafCorank I * hid I' := by
  have l := lintegral_tails_mul (Lim.of (own I)) (Lim.of (own I'))
  obtain ⟨a, b, c⟩ := integral_of_lintegral (α := L.Place) (σ := fun v a => tails (rand (Lim.of (own I))) v a * tails (rand (Lim.of (own I'))) v a)
    (density_inf (p := True) (Lim.of (own I)) (Lim.of (own I'))).measurable
    (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg) (l.trans_ne (by simp))
  replace c := c.trans ((congrArg _ l).trans (ENNReal.toReal_ofReal (col_nonneg _)))
  have e : ∫ v, locLen (I ⊔ I') v = ∫ v, (sheafCorank I' * locLen I v + sheafCorank I * locLen I' v +
      rk (sat I) * rk (sat I') * ∫ a in Ioi 0, tails (rand (Lim.of (own I))) v a * tails (rand (Lim.of (own I'))) v a) := integral_congr_ae <| by
    filter_upwards [a, ae_integrable I, ae_integrable I'] with v a i j
    simp only [locLen, ← integral_const_mul]
    rw [← integral_add (i.const_mul _) (j.const_mul _), ← integral_add ((i.const_mul _).fun_add (j.const_mul _)) (a.const_mul _)]
    congr; ext x; rw [tail_sup h, ← pow_unit I', sheafCorank_sup_pow h.symm, pow_unit, tail_eq_cork_add_rk_mul_tails, tail_eq_cork_add_rk_mul_tails]; ring
  rw [integral_add (((integrable I).const_mul _).fun_add ((integrable I').const_mul _)) (b.const_mul _),
    integral_add ((integrable I).const_mul _) ((integrable I').const_mul _)] at e
  simp only [integral_const_mul, c, integral_locLen, ← Lim.of_inf, Lim.col_of, col_eq] at e
  linarith [height_sup h]

theorem ae_rand_finite (x : Lat L) : ∀ᵐ v : L.Place, ∀ᵐ e ∂rand (Lim.of x) v, e < ∞ := by
  have l := lintegral_tails_le (Lim.of x)
  simp only [tails, lintegral_real_Ioi] at l
  exact (ae_lt_top ((random (p := True) _).lintegral measurable_id' measurable_snd) (ne_top_of_le_ne_top (by simp) l)).mono
    fun _ h => ae_lt_top measurable_id' h.ne

theorem tail_inf_comap (f : Mat ι Unit) {Y : L.Sub ι} (b : Bdl Y) (h : Sheaf.Apart I (sheaf Y)) {x : ℝ} (q : 0 ≤ x) : ∀ᵐ v : L.Place,
    tail (sheaf Y ⊓ I.comap f) v x = Nat.card ι - rk Y + ((law ((sheaf Y).map f) v).prod (law I v)).real {e | .ofReal x < e.2 - e.1} := by
  have e z : cut (sheaf Y ⊓ I.comap f) ⊤ z = (Nat.card ι - rk Y) * z.col + cut I ((sheaf Y).map f) z := by
    rw [cut_top, cut_map, ← cut_inf z (I.comap f), inf_comm (I.comap f), cut_sat z (inf_le_left (a := sheaf Y)),
      inf_eq_right.2 (sheaf_mono b ((le_sheaf_iff b).1 inf_le_left)), sat_sheaf b, sheafCorank]; ring
  replace h := apart_map f h
  generalize (sheaf Y).map f = I' at e h
  have e' z : cut I I' z = sheafCorank I * rk (sat I') * z.col + rk (sat I) * rk (sat I') * ((own I - own I') ⊓ z).col := by
    obtain rfl | n := eq_or_ne I ⊥; simp [cut_bot]
    obtain rfl | n' := eq_or_ne I' ⊥; rw [← cut_inf]; simp
    obtain ⟨-, -, a, k⟩ := own_mul_inf_sub_formulas h n n'
    have p : 0 < rk (sat I) * rk (sat I') := by simpa [h.indep.rk_inf] using k.pos
    rw [a, k.col_inf, ← cut_inf, cut_sat z inf_le_right, Hom.map_inf, sheaf_inf (isBundle_sat _) (isBundle_sat _), inf_left_comm, inf_eq_left.2 (le_sheaf_sat I')]
    simp [h.indep.rk_inf, mul_div_cancel₀ _ p.ne', sheafCorank, sub_mul]
  obtain ⟨Ψ, d, t⟩ := dens_tail (sheaf Y ⊓ I.comap f)
  filter_upwards [d.weaken.ae_unique ((Density.one.mul (Nat.card ι - rk Y)).add ((Density.one.mul (sheafCorank I * rk (sat I'))).add
    ((density_sub (Lim.of (own I)) (Lim.of (own I'))).mul (rk (sat I) * rk (sat I'))))) (fun z => tendsto_nhds_unique
      ((t z).congr fun _ => by rw [e, e']; rfl) ((z.tendsto.const_mul _).add ((z.tendsto.const_mul _).add ((Lim.tendsto _).const_mul _)))) q,
    ae_rand_finite (own I')] with v k z
  have m : MeasurableSet {e : ℝ≥0∞ × ℝ≥0∞ | .ofReal x < e.2 - e.1} := measurableSet_lt measurable_const (by fun_prop)
  have z : rand (Lim.of (own I')) v {e | e < ∞} = 1 := (mem_ae_iff_prob_eq_one measurableSet_Iio).1 z
  have u (μ : Measure ℝ≥0∞) [SFinite μ] : ((Measure.dirac ∞).prod μ).real {e | .ofReal x < e.2 - e.1} = 0 := by
    simp [Measure.dirac_prod, map_measureReal_apply measurable_prodMk_left m]
  have w : ((rand (Lim.of (own I')) v).prod (.dirac ∞)).real {e | .ofReal x < e.2 - e.1} = 1 := by
    rw [Measure.prod_dirac, map_measureReal_apply measurable_prodMk_right m, Measure.real, ENNReal.toReal_eq_one_iff, ← z]
    apply congrArg; ext e; obtain rfl | l := eq_top_or_lt_top e; simp; simp [l, l.ne]
  rw [k, tails, map_measureReal_apply (by fun_prop) measurableSet_Ioi, ← Measure.prod_swap,
    map_measureReal_apply measurable_swap (measurableSet_Ioi.preimage (by fun_prop))]
  simp only [law_eq_smul_dirac_add_smul_rand, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left, Measure.prod_smul_right]
  simp [real_add, u, w, preimage]; ring

section
variable {Ψ : L.Sheaf (ι ⊕ κ)} (h : IsConstantBasePacking Ψ Q) (b : Sheaf.Apart F Ψ)
include h b

theorem tail_pack (v a) : tail (pack Ψ F) v a = rk (sat Q) * tail F v a := by
  simpa [tail_max] using (dens_tail (pack Ψ F)).unique ((dens_tail F).mul (rk (sat Q))) (fun z => by rw [← h.cut b (by simp), h.pack_top]) v (le_max_right a 0)

omit b in
theorem card_pack : (Nat.card κ : ℝ) = rk (sat Q) * Nat.card ι := by simpa [h.pack_top] using (h.height_rk (F := ⊤) (by simp)).2

theorem law_pack (v : L.Place) : law (pack Ψ F) v = (rk (sat Q)).toNNReal • law F v :=
  ext_of_real_Ioi ((measureReal_eq_measureReal_iff).1 (by simp [card_pack h])) fun a _ => by simpa [tail] using tail_pack h b v a

theorem sheafCorank_pack_and_hid_pack : sheafCorank (pack Ψ F) = rk (sat Q) * sheafCorank F ∧ hid (pack Ψ F) = rk (sat Q) * hid F := by
  simp only [hid, locLen, sheafCorank, h.height_rk b, tail_pack h b, card_pack h, ← mul_sub, integral_const_mul, and_self]

end

theorem tail_empty [IsEmpty ι] (F : L.Sheaf ι) (v a) : tail F v a = 0 := le_antisymm ((tail_le_card ..).trans (by simp)) (by simp)
theorem law_empty [IsEmpty ι] (F : L.Sheaf ι) (v : L.Place) : law F v = 0 := Measure.measure_univ_eq_zero.1 (by rw [law_univ]; simp)

theorem pow_laws (h : Sheaf.Apart I F) : (∀ v : L.Place, law (I • F) v = law I v ∗ law F v) ∧ Pure F (I.pow ι) ∧
    (∀ v a, tail (F ⊔ I.pow ι) v a = tail F v a * tail I v a) ∧ hid (F ⊔ I.pow ι) = sheafCorank I * hid F + sheafCorank F * hid I := by
  cases isEmpty_or_nonempty ι
  · obtain rfl : F = ⊤ := top_unique fun x _ => Subsingleton.elim 0 x ▸ zero_mem F
    simp [law_empty, Pure, tail_empty]
  obtain ⟨Φ, Q, p, -, r, k⟩ := exists_packer ι Unit (I.prod F)
  obtain ⟨a, b⟩ := prod_apart.1 k
  have q : 0 < rk (sat Q) := r ▸ inv_pos.2 (mod_cast Nat.card_pos)
  have c := apart_pack a h
  have d : Sheaf.Apart (I.pow ι) Φ := (ApartFrom Φ).pow a
  have e : pack Φ (I.pow ι) = I := by simpa [p.pack_top, pow_unit] using p.smul (F := ⊤) (by simp) a (by simp)
  refine ⟨fun v => MulAction.injective₀ (Real.toNNReal_pos.2 q).ne' ?_, fun v x => mul_left_cancel₀ q.ne' ?_,
    fun v x => mul_left_cancel₀ q.ne' ?_, mul_left_cancel₀ q.ne' ?_⟩
  · dsimp only
    rw [← law_pack p (a.smul_left b), p.smul b a h, ← Sheaf.mul_def, law_mul c, law_pack p b]; exact Measure.conv_smul_right ..
  · simp only [mul_add, ← tail_pack p b, ← tail_pack p d, ← tail_pack p (b.sup_left d), ← tail_pack p (b.inf_left d), p.sup b d, p.pack_inf, e,
      tail_sup c.symm, tail_inf c.symm]; ring
  · rw [← tail_pack p (b.sup_left d), p.sup b d, e, tail_sup c.symm, tail_pack p b, mul_assoc]
  · rw [← (sheafCorank_pack_and_hid_pack p (b.sup_left d)).2, p.sup b d, e, hiddenPart_sup c.symm]; simp only [sheafCorank_pack_and_hid_pack p b]; ring

theorem product_laws (h : Sheaf.Apart G F) (v : L.Place) :
    law (G ⊠ F) v = law G v ∗ law F v ∧ ∀ a, tail (G.left ι ⊔ F.right κ) v a = tail G v a * tail F v a := by
  cases isEmpty_or_nonempty ι; simp [law_empty, tail_empty]
  cases isEmpty_or_nonempty κ; simp [law_empty, tail_empty]
  obtain ⟨Φ, Q, p, p', r, k⟩ := exists_packer ι κ (F.prod G)
  obtain ⟨a, b⟩ := prod_apart.1 k
  have q : 0 < rk (sat Q) := r ▸ inv_pos.2 (mod_cast Nat.card_pos)
  obtain ⟨l, -, t, -⟩ := pow_laws (apart_pack b h).symm
  refine ⟨MulAction.injective₀ (Real.toNNReal_pos.2 q).ne' ?_, fun x => mul_left_cancel₀ q.ne' ?_⟩
  · dsimp only
    rw [← law_pack p' (apart_along (b.product_left a)), p.product p' a b h, l, Measure.conv_comm, law_pack p a]; exact Measure.conv_smul_right ..
  · have c := apart_along (κ := κ) (b.product_left (G := (⊤ : L.Sheaf ι)) (by simp))
    have d := apart_along (κ := κ) (Sheaf.Apart.product_left (F := (⊤ : L.Sheaf κ)) (by simp) a)
    rw [← product_top, ← top_product, ← tail_pack p' (c.sup_left d), p'.sup c d, p.product p' (by simp) b (by simp), p.product p' a (by simp) (by simp),
      p.pack_top, Sheaf.top_smul, Sheaf.smul_top, t, tail_pack p a]; ring

end GaussianFoundations.Places.Proof
