import GaussianModel.Foundations.Places.Ideal.LatticeOrder

noncomputable section
namespace GaussianFoundations.Places
open Filter Topology Set MeasureTheory
open scoped ENNReal
variable {Λ : Type} [Limits Λ] {p : Prop} (x y : Λ) {z w : Λ} (v : Spot Λ)

theorem IdealMonoid₂.mk_add (h : Below z z) (k : Below w w) : mk (h.add k) = mk h + mk k := rfl

theorem IdealMonoid₂.mk_inf (h : Below z z) (k : Below w w) : mk (h.inf_inf k) = mk h ⊓ mk k :=
  Quotient.sound (And.intro ((rep_mk h).2.inf_inf (rep_mk k).2) ((rep_mk h).1.inf_inf (rep_mk k).1))

theorem IdealMonoid₂.mk_sup (h : Below z z) (k : Below w w) : mk (h.sup_sup k) = mk h ⊔ mk k :=
  Quotient.sound (And.intro ((rep_mk h).2.sup_sup (rep_mk k).2) ((rep_mk h).1.sup_sup (rep_mk k).1))

theorem ofReal_col (h : Below z z) : .ofReal (col z) = ∫⁻ v, ord (.mk h) v := by rw [lintegral_ord, IdealMonoid₂.col_congr (IdealMonoid₂.rep_mk h)]

theorem ofReal_col_inf (h : Below z z) (k : Below w w) : .ofReal (col (z ⊓ w)) = ∫⁻ v, min (ord (.mk h) v) (ord (.mk k) v) := by
  simp [ofReal_col (h.inf_inf k), IdealMonoid₂.mk_inf h k]

theorem Affine.left (y : Λ) : Affine fun x => col (x ⊓ y) := (right y).congr fun _ => col_comm ..

theorem ofReal_col_inf_ideal (h : Below z z) : .ofReal (col (x ⊓ z)) = ∫⁻ v, ∫⁻ e, min e (ord (.mk h) v) ∂rand x v :=
  (Affine.left z).eq_lintegral (g := fun v e => min e (ord (.mk h) v)) (fun _ => col_nonneg _) (by fun_prop) (fun _ _ _ => min_le_min_right _)
    (fun J => by rw [ofReal_col_inf J.below h, IdealMonoid₂.mk_rep]) x

theorem density : Density p (fun z => col (x ⊓ z)) (tails (rand x)) := (random x).density (fun _ => col_nonneg _) fun _ => ofReal_col_inf_ideal x

theorem Affine.eq_lintegral₂ {Ψ : Λ → Λ → ℝ} (h : ∀ y, Affine (Ψ · y)) (k : ∀ x, Affine (Ψ x)) (n : ∀ x y, 0 ≤ Ψ x y)
    {g : Spot Λ → ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (m : Measurable g.uncurry) (l : ∀ v, Monotone (g v))
    (e : ∀ J K : IdealMonoid₂ Λ, .ofReal (Ψ J.rep K.rep) = ∫⁻ v, g v (ord J v, ord K v)) : .ofReal (Ψ x y) = ∫⁻ v, ∫⁻ e, g v e ∂(rand x v).prod (rand y v) :=
  ((h y).eq_lintegral (n · y) (g := fun v a => ∫⁻ b, g v (a, b) ∂rand y v) ((random (p := True) y).lintegral measurable_fst (by fun_prop))
    (fun v _ _ h => lintegral_mono fun _ => l v ⟨h, le_rfl⟩)
    (fun J => (k _).eq_lintegral (g := fun v b => g v (ord J v, b)) (n _) (by fun_prop) (fun v _ _ h => l v ⟨le_rfl, h⟩) (e J) y) x).trans
    (lintegral_congr fun v => (lintegral_prod _ (by fun_prop)).symm)

theorem ofReal_col_add_inf (h : Below z z) :
    .ofReal (col ((x + y) ⊓ z)) = ∫⁻ v, ∫⁻ e, min (e.1 + e.2) (ord (.mk h) v) ∂(rand x v).prod (rand y v) := by
  have a x : Affine fun y => col ((x + y) ⊓ z) := ((Affine.right (z - x)).add (.const (col (z ⊓ x)))).congr fun y => by simp [col_sub_inf, col_comm z]
  refine Affine.eq_lintegral₂ x y (fun y => (a y).congr fun x => by rw [add_comm]) a (fun _ _ => col_nonneg _) (by fun_prop)
    (fun _ _ _ h => min_le_min_right _ (add_le_add h.1 h.2)) fun J K => ?_
  simp [ofReal_col_inf (J.below.add K.below) h, IdealMonoid₂.mk_add J.below K.below, IdealMonoid₂.mk_rep]

theorem density_add : Density p (fun z => col ((x + y) ⊓ z)) (tails fun v => rand x v ∗ rand y v) :=
  ((random x).map₂ (random y) measurable_add (fun _ => continuous_add) fun _ _ h _ => add_mem h).density (fun _ => col_nonneg _) fun _ h =>
    (ofReal_col_add_inf x y h).trans (lintegral_congr fun _ => (lintegral_map (f := (min · _)) (by fun_prop) measurable_add).symm)

theorem tails_min (a) : tails (fun v => ((rand x v).prod (rand y v)).map fun e => min e.1 e.2) v a = tails (rand x) v a * tails (rand y) v a := by
  simp only [tails]; rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi, ← measureReal_prod_prod]; apply congrArg; ext; simp

theorem density_inf : Density p (fun z => col (x ⊓ y ⊓ z)) fun v a => tails (rand x) v a * tails (rand y) v a := by
  refine (((random x).map₂ (random y) (by fun_prop) (fun _ => continuous_min) fun u _ h _ k => min_rec' (· ∈ grid u) h k).density
    (fun _ => col_nonneg _) fun z h => ?_).congr (fun _ => rfl) fun v a => (tails_min x y v a).symm
  have a x : Affine fun y => col (x ⊓ y ⊓ z) := (Affine.right (z ⊓ x)).congr fun y => by rw [col_comm, Lattices.inf_assoc]
  refine (Affine.eq_lintegral₂ x y (g := fun v e => min (min e.1 e.2) (ord (.mk h) v)) (fun y => (a y).congr fun x => by rw [Lattices.inf_comm x]) a
    (fun _ _ => col_nonneg _) (by fun_prop) (fun _ _ _ h => min_le_min_right _ (min_le_min h.1 h.2)) fun J K => ?_).trans
    (lintegral_congr fun _ => by rw [lintegral_map (by fun_prop) (by fun_prop)])
  simp [ofReal_col_inf (J.below.inf_inf K.below) h, IdealMonoid₂.mk_inf J.below K.below, IdealMonoid₂.mk_rep]

theorem density_sup : Density p (fun z => col ((x ⊔ y) ⊓ z)) fun v a => 1 - (1 - tails (rand x) v a) * (1 - tails (rand y) v a) := by
  refine (((random x).map₂ (random y) (by fun_prop) (fun _ => continuous_max) fun u _ h _ k => max_rec' (· ∈ grid u) h k).density
    (fun _ => col_nonneg _) fun z h => ?_).congr (fun _ => rfl) fun v a => ?_
  · have a x : Affine fun y => col ((x ⊔ y) ⊓ z) :=
      (((Affine.right (z ⊔ x)).add ((Affine.right x).mul (-1))).add (.const (col (z ⊓ x)))).congr fun y => by
        have := congrArg col (Lattices.sup_assoc z x y)
        simp only [col_sup] at this; linarith [col_comm z (x ⊔ y)]
    refine (Affine.eq_lintegral₂ x y (g := fun v e => min (max e.1 e.2) (ord (.mk h) v)) (fun y => (a y).congr fun x => by rw [Lattices.sup_comm x]) a
      (fun _ _ => col_nonneg _) (by fun_prop) (fun _ _ _ h => min_le_min_right _ (max_le_max h.1 h.2)) fun J K => ?_).trans
      (lintegral_congr fun _ => by rw [lintegral_map (by fun_prop) (by fun_prop)])
    simp [ofReal_col_inf (J.below.sup_sup K.below) h, IdealMonoid₂.mk_sup J.below K.below, IdealMonoid₂.mk_rep]
  · simp only [tails]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi, ← probReal_compl_eq_one_sub measurableSet_Ioi,
      ← probReal_compl_eq_one_sub measurableSet_Ioi, ← measureReal_prod_prod, ← probReal_compl_eq_one_sub (.prod (by simp) (by simp))]
    congr; ext; simp [or_iff_not_imp_left, -Iic_prod_Iic]

theorem ofReal_col_inf_eq : .ofReal (col (x ⊓ y)) = ∫⁻ v, ∫⁻ e, min e.1 e.2 ∂(rand x v).prod (rand y v) :=
  Affine.eq_lintegral₂ x y Affine.left Affine.right (fun _ _ => col_nonneg _) (by fun_prop) (fun _ _ _ h => min_le_min h.1 h.2)
    fun J K => by simp [ofReal_col_inf J.below K.below, IdealMonoid₂.mk_rep]

theorem density_sub : Density False (fun z => col ((x - y) ⊓ z)) (tails fun v => ((rand x v).prod (rand y v)).map fun e => e.1 - e.2) := by
  refine ((random x).map₂ (random y) (by fun_prop) False.elim fun _ _ h _ => sub_mem_grid h).density (fun _ => col_nonneg _) fun z h => ?_
  have := Affine.eq_lintegral₂ x y (Ψ := fun x y => col (x ⊓ (y + z))) (g := fun v e => min e.1 (e.2 + ord (.mk h) v)) (fun _ => .left _)
    (fun x => ((Affine.right (x - z)).add (.const (col (x ⊓ z)))).congr fun y => by simp [col_sub_inf, add_comm z]) (fun _ _ => col_nonneg _)
    (by fun_prop) (fun _ _ _ h => min_le_min h.1 (add_le_add_left h.2 _))
    fun J K => by simp [ofReal_col_inf J.below (K.below.add h), IdealMonoid₂.mk_add K.below h, IdealMonoid₂.mk_rep]
  rw [← ENNReal.add_left_inj (a := .ofReal (col (x ⊓ y))) (by simp), ← ENNReal.ofReal_add (col_nonneg _) (col_nonneg _), col_sub_inf, sub_add_cancel,
    this, ofReal_col_inf_eq, ← lintegral_add_left (((random x).map₂ (random y) (by fun_prop) False.elim fun _ _ h _ => sub_mem_grid h).lintegral
      measurable_id' (by fun_prop))]
  refine lintegral_congr fun v => ?_
  rw [lintegral_map (by fun_prop) (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun e => ?_
  obtain l | l := le_total e.1 e.2
  · simp [l, tsub_eq_zero_of_le l, le_add_right l]
  · rw [min_eq_right l, min_add, tsub_add_cancel_of_le l, add_comm]

theorem lintegral_real_Ioi (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] : ∫⁻ a in Ioi 0, .ofReal (ν.real (Ioi (.ofReal a))) = ∫⁻ e, e ∂ν := by
  have m : MeasurableSet {p : ℝ × ℝ≥0∞ | ENNReal.ofReal p.1 < p.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  convert (Measure.prod_apply (μ := volume.restrict (Ioi 0)) (ν := ν) m).symm.trans (Measure.prod_apply_symm m) with a e
  · exact ofReal_measureReal
  rw [Measure.restrict_apply' measurableSet_Ioi]
  obtain rfl | he := eq_or_ne e ∞
  · simp
  rw [show _ ∩ Ioi 0 = Ioo 0 e.toReal by ext x; by_cases h : 0 < x <;> simp [h]; simp [ENNReal.ofReal_lt_iff_lt_toReal h.le he]]
  simp [he]

theorem lintegral_tails_mul : ∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (tails (rand x) v a * tails (rand y) v a) = .ofReal (col (x ⊓ y)) := by
  simp only [← tails_min, ofReal_col_inf_eq]
  exact lintegral_congr fun v => (lintegral_real_Ioi _).trans (lintegral_map measurable_id (by fun_prop))

theorem lintegral_tails_le : ∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (tails (rand x) v a) ≤ .ofReal (col x) := by
  let J (n : ℕ) := level x (1 / (n + 1))
  have l v : Monotone fun n e => min e (ord (J n) v) := fun _ _ h _ => min_le_min_left _ (ord_mono (level_anti x (by positivity) (by gcongr)) v)
  have e v : ∫⁻ e, e ∂rand x v ≤ ⨆ n, ∫⁻ e, min e (ord (J n) v) ∂rand x v := by
    rw [← lintegral_iSup (by fun_prop) (l v), lintegral_rand x v (by fun_prop), lintegral_rand x v (by fun_prop)]
    exact setLIntegral_mono' measurableSet_Ioc fun t h => (exists_nat_one_div_lt h.1).elim fun n k =>
      le_iSup_of_le n (le_min le_rfl ((antitone_levelAt x v k.le).trans (levelAt_le x v (by positivity))))
  refine (lintegral_mono fun v => (lintegral_real_Ioi _).trans_le (e v)).trans ?_
  rw [lintegral_iSup (fun n => (random (p := True) x).lintegral measurable_id' (by fun_prop)) fun _ _ h v => lintegral_mono (l v h)]
  exact iSup_le fun n => by simpa only [ofReal_col_inf_ideal x (J n).below, IdealMonoid₂.mk_rep] using ENNReal.ofReal_le_ofReal (col_inf_le_left x (J n).rep)

theorem tails_rand (a) : tails (rand x) v a = volume.real ({t | .ofReal a < levelAt x v t} ∩ Ioc 0 1) := by
  simp [tails, rand, map_measureReal_apply (antitone_levelAt x v).measurable]; rfl

theorem tails_le_of_ord {t a} (q : 0 < t) (e : ord (level x t) v ≤ .ofReal a) : tails (rand x) v a ≤ t := by
  rw [tails_rand]
  exact (measureReal_mono (s₂ := Ioc 0 t) (fun s k => ⟨k.2.1,
    ((antitone_levelAt x v).reflect_lt (((levelAt_le x v q).trans e).trans_lt k.1)).le⟩) (by simp)).trans (by simp [q.le])

theorem ord_level_le {t a} (q : t ≤ 1) (h : tails (rand x) v a < t) : ord (level x t) v ≤ .ofReal a := not_lt.1 fun e => h.not_ge <| by
  rw [tails_rand]
  exact le_trans (by simp) (measureReal_mono (s₁ := Ioo 0 t) (fun s k => ⟨e.trans_le (le_levelAt x v k.1.le k.2), k.1, k.2.le.trans q⟩)
    (measure_inter_ne_top_of_right_ne_top (by simp)))

theorem ord_level_ne {t} (q : 0 < t) (h : t < tails (rand x) v 0) : ord (level x t) v ≠ 0 := fun e => h.not_ge (tails_le_of_ord x v q (by simp [e]))
theorem ord_level_eq {t} (q : t ≤ 1) (h : tails (rand x) v 0 < t) : ord (level x t) v = 0 := by simpa using ord_level_le x v q h

theorem col_rep_eq_zero {J : IdealMonoid₂ Λ} : col J.rep ≤ 0 ↔ ∀ᵐ v, ord J v = 0 := by
  rw [← ENNReal.ofReal_eq_zero, ← lintegral_ord, lintegral_eq_zero_iff (measurable_ord J)]; rfl

theorem col_inf_le_of_share {t} (q : 0 < t) {N : IdealMonoid₂ Λ} (h : ∀ᵐ v, ord N v ≠ 0 → tails (rand x) v 0 < t) (b : Below z N.rep) :
    col (x ⊓ z) ≤ t * col z := by
  obtain l | l := le_total 1 t
  · exact (col_inf_le_right ..).trans (le_mul_of_one_le_left (col_nonneg _) l)
  have e : col (level x t ⊓ N).rep ≤ 0 := col_rep_eq_zero.2 <| h.mono fun v h => by
    by_cases k : ord N v = 0; simp [k]; simp [ord_level_eq x v l (h k)]
  rw [IdealMonoid₂.col_congr (IdealMonoid₂.rep_inf ..)] at e
  rw [col_comm, col_inf_eq_integral, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right l) fun s k => ?_]
  · exact (integral_mono (integrable_level x z le_rfl) (integrable_const (col z)) fun _ => col_inf_le_left ..).trans (by simp [q.le])
  · exact le_antisymm ((Below.col_inf_le (level_anti x q (by grind)) z).trans ((col_comm ..).trans_le ((b.col_inf_le _).trans e))) (col_nonneg _)

theorem le_col_inf_of_below {t} (q : 0 < t) (l : t ≤ 1) (b : Below z (level x t).rep) : t * col z ≤ col (x ⊓ z) := by
  rw [col_comm, col_inf_eq_integral]
  refine le_trans ?_ (setIntegral_mono_set (integrable_level x z le_rfl) (.of_forall fun _ => col_nonneg _) (s := Ioc 0 t) (.of_forall (Ioc_subset_Ioc_right l)))
  rw [setIntegral_congr_fun measurableSet_Ioc fun s k => (b.trans (level_anti x k.1 k.2)).col_inf]; simp [q.le]

theorem exists_thin {α : Type*} (x : α → Λ) {s : α → Spot Λ → ℝ} (c : ∀ a, Continuous (s a)) (e : ∀ a, ∀ᵐ v, tails (rand (x a)) v 0 = s a v)
    {ε : α → ℝ} (q : ∀ a, 0 < ε a) (T : Finset α) :
    ∃ N : IdealMonoid₂ Λ, 0 < col N.rep ∧ ∀ a ∈ T, ∀ z, Below z N.rep → |col (x a ⊓ z) - s a v * col z| ≤ ε a * col z := by
  suffices ∀ U ∈ 𝓝 v, ∃ N : IdealMonoid₂ Λ, (∀ᵐ w, ord N w ≠ 0 → w ∈ U) ∧ 0 < col N.rep ∧
    ∀ a ∈ T, ∀ z, Below z N.rep → |col (x a ⊓ z) - s a v * col z| ≤ ε a * col z from (this _ univ_mem).imp fun _ => And.right
  induction T using Finset.cons_induction with
  | empty =>
    intro U h
    obtain ⟨J, w, k⟩ := (idealSpectrum Λ).exists_ord_ne isOpen_interior ⟨v, mem_interior_iff_mem_nhds.2 h⟩
    obtain ⟨N, e⟩ := (idealSpectrum Λ).exists_restrict J (measurableSet_interior (s := U))
    refine ⟨N, e.mono fun w e h => interior_subset (mem_of_indicator_ne_zero (e.symm.trans_ne h)), lt_of_not_ge fun z => ?_, by simp⟩
    refine (isOpen_interior.inter (isOpen_ne.preimage (continuous_ord J))).measure_ne_zero volume ⟨w, k⟩ (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [e, col_rep_eq_zero.1 z] with w e z ⟨a, b⟩ using b (by rwa [ord, e, indicator_of_mem a] at z)
  | cons a T _ ih =>
    intro U h
    obtain ⟨N, u, n, k⟩ := ih _ (inter_mem h ((c a).tendsto v (Ioo_mem_nhds (sub_lt_self _ (q a)) (lt_add_of_pos_right _ (q a)))))
    have m : ∀ᵐ w, ord N w ≠ 0 → tails (rand (x a)) w 0 ∈ Ioo (s a v - ε a) (s a v + ε a) := by
      filter_upwards [u, e a] with w u e z using e ▸ (u z).2
    obtain ⟨w, hw⟩ := ((not_eventually.1 (mt col_rep_eq_zero.2 n.not_ge)).mp m).exists
    obtain ⟨N', l, n', k'⟩ : ∃ N' ≤ N, 0 < col N'.rep ∧ ∀ z, Below z N'.rep → (s a v - ε a) * col z ≤ col (x a ⊓ z) := by
      obtain l | l := le_or_gt (s a v - ε a) 0
      · exact ⟨N, le_rfl, n, fun z _ => (mul_nonpos_of_nonpos_of_nonneg l (col_nonneg _)).trans (col_nonneg _)⟩
      refine ⟨N ⊓ level (x a) (s a v - ε a), inf_le_left, lt_of_not_ge fun z => n.not_ge (col_rep_eq_zero.2 ?_), fun z b =>
        le_col_inf_of_below _ l (hw.1.le.trans measureReal_le_one) (b.trans (inf_le_right (a := N)))⟩
      filter_upwards [m, col_rep_eq_zero.1 z] with w m z using by_contra fun h => by simp [h, ord_level_ne _ w l (m h).1] at z
    refine ⟨N', u.mono fun w u z => (u fun e => z (nonpos_iff_eq_zero.1 (e ▸ ord_mono l w))).1, n',
      (Finset.forall_mem_cons ..).2 ⟨fun z b => abs_le.2 ⟨by linarith [k' z b], ?_⟩, fun a h z b => k a h z (b.trans l)⟩⟩
    linarith [col_inf_le_of_share (x a) (measureReal_nonneg.trans_lt hw.2) (m.mono fun _ h z => (h z).2) (b.trans l)]

end GaussianFoundations.Places
