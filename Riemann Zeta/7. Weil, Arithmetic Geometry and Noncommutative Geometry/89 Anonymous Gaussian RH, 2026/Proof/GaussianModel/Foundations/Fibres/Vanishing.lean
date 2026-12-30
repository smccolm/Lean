-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Fibres.PlacesAsConstants
import GaussianModel.Foundations.Fibres.Words

noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset MeasureTheory Equiv
open scoped ENNReal

theorem pi_count (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] (a : ℝ≥0∞) (m k : ℕ) :
    (Measure.pi fun _ : Fin m => μ).real {e | k ≤ #{i | a < e i}} = binTail (μ.real (.Ioi a)) m k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    rcases k with _ | k; · simp
    have ms k : MeasurableSet {e : Fin m → ℝ≥0∞ | k ≤ #{i | a < e i}} := by
      simp only [card_filter]
      exact measurableSet_le measurable_const (measurable_sum _ fun i _ =>
        .ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const)
    have := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).measureReal_preimage
      (((measurableSet_Ioi (a := a)).compl.prod (ms (k + 1))).union ((measurableSet_Ioi (a := a)).prod (ms k))).nullMeasurableSet
    rw [measureReal_union (Set.disjoint_prod.2 (.inl disjoint_compl_left)) (measurableSet_Ioi.prod (ms k)), measureReal_prod_prod, measureReal_prod_prod,
      ih, ih, probReal_compl_eq_one_sub measurableSet_Ioi] at this
    rw [binTail_succ, ← this]
    congr 1; ext e
    by_cases h : a < e 0 <;> simp [Fin.card_filter_univ_succ, h, -Set.compl_Ioi, Fin.tail] <;> rfl

theorem le_wordOrder {m k n : ℕ} {a : ℝ≥0∞} {e : Fin m → ℝ≥0∞} (h : m + n - k ≤ #{i | a < e i}) : n * a ≤ wordOrder k e :=
  le_wordOrder_iff.2 fun t ht => by
    set u : Finset (Fin m) := {i | a < e i}
    have : n ≤ #(t ∩ u) := by have := card_union_add_card_inter t u; have := card_finset_fin_le (t ∪ u); omega
    grw [this, ← sum_le_sum_of_subset (inter_subset_left (s₂ := u)), ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (by simp +contextual [u, le_of_lt])

variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem lenTo_words_le {I : L.Sheaf Unit} {g : ℕ → Perm Site} {j : ℕ} (s : Separate (fun i => move (g i) I) j) {t : ℝ} (t0 : 0 ≤ t) (K n : ℕ) (v) :
    lenTo (words (fun i => move (g i) I) j K) v (n * quantile I t v) ≤ (1 - binTail t j (j + n - K)) * (n * quantile I t v) := by
  rw [lenTo, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_mono_on (g := fun _ => 1 - binTail t j (j + n - K)) ((integrableOn_sub_tail ..).mono_set Set.Ioo_subset_Ioc_self)
    (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun b ⟨b0, l⟩ => ?_).trans (by simp [mul_nonneg, quantile_nonneg, mul_comm])
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_left (b0.trans l) (quantile_nonneg ..)
  obtain ⟨a, lo, hi⟩ := exists_between ((div_lt_iff₀' n0).2 l)
  have a0 : 0 < a := lt_trans (by positivity) lo
  grw [binTail_mono t0 (lt_tail_of_lt_quantile a0.le hi).le measureReal_le_one]
  rw [tail, tail, law_words s, ← pi_count, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  simp only [law_move, Nat.card_unique, Nat.cast_one]
  refine sub_le_sub_left (measureReal_mono fun e h => lt_of_lt_of_le ?_ (le_wordOrder h)) _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n0.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact (div_lt_iff₀' n0).1 lo

omit [Places L] in
theorem sheaf_word_le {P : Type} {a b : P → L.Sub Unit} {S : P → Set Site} (hS : Pairwise fun p q => Disjoint (S p) (S q))
    (ha : ∀ p, Bdl (a p) ∧ On (S p) (a p)) (hb : ∀ p, Bdl (b p) ∧ On (S p) (b p)) {Y : L.Sheaf Unit} (u : Finset P)
    (h : ∀ p ∈ u, Y ≤ sheaf (a p) ∨ Y ≤ sheaf (b p)) : Y ≤ ∏ p ∈ u, (sheaf (a p) ⊔ sheaf (b p)) := by
  have l p := Class.sup _ (lies_sheaf (ha p).2) (lies_sheaf (hb p).2)
  induction u using Finset.cons_induction with
  | empty => exact le_top
  | cons q u n ih =>
    rw [forall_mem_cons] at h
    have ap {F : L.Sheaf Unit} (f : Lies (S q) F) : Sheaf.Apart F (∏ p ∈ u, (sheaf (a p) ⊔ sheaf (b p))) :=
      .prod_right fun p m => Lies.apart f (l p) (hS (ne_of_mem_of_not_mem m n).symm)
    have pa := ap (lies_sheaf (ha q).2)
    have pb := ap (lies_sheaf (hb q).2)
    rw [prod_cons, pa.sup_mul pb, sheaf_mul pa, sheaf_mul pb]
    have := ih h.2
    obtain h | h := h.1 <;> order

variable [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] {r : ℝ}

theorem words_vanish {T : Set Site} {g : ℕ → Perm Site} (cp : Copies c.σ.sites T g) (o : On T (c.A 1)) (r0 : 0 < r) (l : r < c.gap) {j K : ℕ} (lK : K ≤ j) (n w : ℕ) :
    ∃ G, c.Alg G ∧ exc G ((n • c.N r 1 1).K w) ≤ binTail (rk (c.A 1) + r / 2) j (K - n) * (n • c.N r 1 1).mass ∧
      ∀ s ⊆ range j, ∀ t ⊆ range j, K ≤ #(s ∪ t) →
        sec c.σ w (s.inf fun i => perm (g i) (c.A 1)) ⊓ (t.inf fun i => perm (g i) (c.A 1)).pow (Fin w) ≤ G := by
  set a := fun i => perm (g i) (c.A 1)
  set D := n • c.N r 1 1
  have e : ∀ᶠ y in c.generic, (∀ i, y.Dom (a i)) ∧ ∀ s : Finset ℕ, y.Dom (sec c.σ w (s.inf a)) := by
    simp only [eventually_and, eventually_countable_forall]
    exact ⟨fun i => c.eventually_dom (by simp [a]), fun s => c.eventually_dom (c.alg_of_const (const_sec ..))⟩
  obtain ⟨y, ⟨dA, dS⟩, good, mul, q⟩ := (e.and (D.good.and (((c.N r 1 1).coe_nsmul n).and (c.coe_N l 1 1)))).exists
  let W := {u ∈ (range j).powerset ×ˢ (range j).powerset | K ≤ #(u.1 ∪ u.2)}
  have d : y.Dom (W.sup fun u => sec c.σ w (u.1.inf a) ⊓ (u.2.inf a).pow (Fin w)) := by in_class
  refine ⟨_, y.alg d, ?_, fun s hs t ht h => le_sup_of_le (b := (s, t)) (by simp [W, *]) le_rfl⟩
  let I := sheaf (c.A 1) ⊔ sheaf (y (c.A 1))
  have eI i : move (g i) I = sheaf (a i) ⊔ sheaf (y (a i)) := by simp [I, a]
  have lI : Lies T I := Class.sup _ (lies_sheaf o) (lies_sheaf (y.on o))
  have sep : Separate (fun i => move (g i) I) j := ⟨_, fun i _ => Lies.image lI (g i), fun _ _ _ h => cp.pairwise h.ne⟩
  have fa i : Off c.σ (a i) := Off.copy ⟨by simp, c.bdl 1, c.off 1⟩ (cp.fix i)
  have fb i : Off c.σ (y (a i)) := Off.const (y.const _) (y.on (fa i).2.2)
  have dom : c.σ.Dom (words (fun i => move (g i) I) j K) := words_rel (I' := 1) (fun F _ => c.σ.Dom F) (Class.top _) (Class.bot _)
    (Class.sup _) (fun h h' => ⟨c.C.sheaves_mul h.1 h'.1, Lies.mul h.2 h'.2⟩) (fun i _ => eI i ▸ Class.sup _ (Off.dom (fa i)) (Off.dom (fb i))) K
  have sub : y (W.sup fun u => sec c.σ w (u.1.inf a) ⊓ (u.2.inf a).pow (Fin w)) ≤
      (c.σ.Γ w (words (fun i => move (g i) I) j K)).reindex (.prodPUnit _) := by
    rw [y.emb.map_finsetSup (by intros; in_class)]
    refine Finset.sup_le fun u m => ?_
    simp only [W, mem_filter, mem_product, mem_powerset] at m
    have f : Off c.σ (u.2.inf fun i => y (a i)) := by in_class
    rw [y.emb.map_inf (dS _) (by in_class), y.map_const (const_sec ..), y.emb.map_pow (by in_class), y.emb.map_finsetInf fun i _ => dA i,
      ← sec_const (Class.finsetInf _ fun _ _ => y.const _) f.2.2, ← sec_inf (by in_class) f]
    refine reindex_mono (c.σ.Γ_mono (Off.dom (by in_class)) dom (le_trans ?_ (prod_le_words sep (union_subset m.1.1 m.1.2) m.2)))
    simp only [eI]
    exact sheaf_word_le cp.pairwise (fun i => ⟨(fa i).2.1, On.image o _⟩) (fun i => ⟨y.isBundle_point_apply _, y.on (On.image o _)⟩) _ fun i m =>
      (mem_union.1 m).imp (fun m => sheaf_mono (fa i).2.1 (inf_le_of_left_le (inf_le m)))
        fun m => sheaf_mono (y.isBundle_point_apply _) (inf_le_of_right_le (inf_le m))
  rw [← y.emb.exc_apply_apply d (good.dom w), good.apply_K, ← good.mass_eq, ← integral_const_mul,
    show c.σ.van w (D y) = ((c.σ.van w (D y)).left Unit).reindex (.prodPUnit _) by ext; simp]
  grw [sub, excess_reindex, c.σ.vanLaws.excess_le_lenMod dom (D.regular y)]
  refine integral_mono_ae (integrable_lenTo _ (D.integrable y)) ((D.integrable y).const_mul _) ?_
  filter_upwards [mul, q] with v mul q
  have t0 : 0 ≤ 1 - rk (c.A 1) - r / 2 := by linarith [c.gap_le_one_sub_rk 1, c.gap_pos]
  grw [mul, q, lenTo_words_le sep t0, one_sub_binTail, sub_sub, sub_sub_cancel]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg n.cast_nonneg (quantile_nonneg ..))
  exact binTail_antitone (by linarith [rk_nonneg (c.A 1)]) (by linarith) j (by omega)

theorem exists_cover {D : c.Div} {S : Set Z} (k : IsCompact S) (p : D.PureOn S) (r0 : 0 < r) (l : r < c.gap) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Finset Z) (n : ℕ), ∀ w, exc (U.inf fun u => c.tr u ((n • c.N r 1 1).K w)) (D.K w) ≤ ε := by
  obtain ⟨U, cover⟩ := k.elim_finite_subcover (fun u => {s | dist (c.A s) (c.A u) < r}) (fun u => isOpen_lt (by fun_prop) continuous_const)
    fun s _ => Set.mem_iUnion.2 ⟨s, by simpa⟩
  let E (n : ℕ) := U.sup fun u => n • c.N r 1 u
  have e : ∀ᶠ y in c.generic, ∀ n : ℕ, (∫ v, (E n ⊓ D) y v = (E n ⊓ D).mass) ∧ (E n ⊓ D) y =ᵐ[volume] E n y ⊓ D y ∧
      ∀ u : U, ∀ᵐ v, n * c.N r 1 u y v ≤ E n y v := by
    refine eventually_countable_forall.2 fun n => (Curve.Div.mass_eq _).and <| ((E n).coe_inf D).and <| eventually_all.2 fun u => ?_
    filter_upwards [(c.N r 1 u).coe_nsmul n, Curve.Div.le_iff.1 (le_sup (f := fun u => n • c.N r 1 u) u.2)] with y a b
    filter_upwards [a, b] with v a b using a ▸ b
  obtain ⟨y, e, pos, p, zero, mass⟩ := (e.and <| (eventually_all.2 fun u : U => c.N_pos l 1 u).and <|
    Eventually.and p (Curve.Div.coe_zero.and D.mass_eq)).exists
  have t : Tendsto (fun n => (E n ⊓ D).mass) atTop (𝓝 D.mass) := by
    simp only [← mass, ← fun n => (e n).1]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (Curve.Div.integrable ..).1) (D.integrable y)
      (fun n => (e n).2.1.mono fun v h => by rw [Real.norm_of_nonneg (by simp), h]; exact inf_le_right) ?_
    filter_upwards [ae_all_iff.2 fun n => (e n).2.1, ae_all_iff.2 fun n => ae_all_iff.2 (e n).2.2, ae_all_iff.2 pos, p, zero]
      with v inf le pos p zero
    refine tendsto_nhds_of_eventually_eq ?_
    simp only [inf, Pi.inf_apply, inf_eq_right]
    by_cases m : v ∈ y.Ω S
    · obtain ⟨s, m, pure⟩ := m
      obtain ⟨u, m, h⟩ := Set.mem_iUnion₂.1 (cover m)
      exact ((tendsto_natCast_atTop_atTop.atTop_mul_const ((pos ⟨u, m⟩).2 (by simpa [pure.dist_code] using h))).eventually_ge_atTop _).mono
        fun n h => le_trans h (le n _)
    · simp [p m, zero]
  obtain ⟨n, h⟩ := (t.eventually_const_le (sub_lt_self _ hε)).exists
  refine ⟨U, n, fun w => le_trans ?_ ((Curve.Div.excess_kernel_le_mass_sub (E n) D w).trans (by linarith [(E n).mass_sup_add_inf D]))⟩
  simp only [E, Curve.Div.K_finsetSup, ← Curve.Div.K_tr, Curve.Div.tr_nsmul, c.N_tr l, one_mul, le_rfl]

end GaussianFoundations.Fibres
