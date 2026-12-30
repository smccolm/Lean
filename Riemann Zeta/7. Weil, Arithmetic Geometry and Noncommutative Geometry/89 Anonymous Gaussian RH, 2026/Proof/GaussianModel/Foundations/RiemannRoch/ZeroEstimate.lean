import GaussianModel.Foundations.RiemannRoch.Sections
import GaussianModel.Foundations.Limit.Slopes

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Lin.Sub Filter Topology
variable {ι : Type} [Finite ι] {a u v w x : ℝ} {k : ℕ}

theorem h0_layers {L : Lin} [World L] {B' B Y : L.Sub ι} {I : L.Sub Unit} (q : IsSubbundlePair B' B) (q' : IsSubbundlePair B Y) (b : Bdl I) (i : Indep B' I)
    (j : Indep B I) (k : Indep Y I) (u v : ℝ) :
    h0 B' (Y ⊓ (B ⊔ I.pow ι)) u ≤ h0 B' Y (u - v) + h0 ⊥ I v * (rk Y - rk B') + (h0 B' B u + ht I * (rk B - rk B')) := by
  have r : IsSubbundlePair B' Y := ⟨q.1, q'.2, q.3.trans q'.3⟩
  have ⟨_, _, l⟩ := q
  have ⟨_, _, l'⟩ := q'
  have e : B' ⊔ Y ⊓ I.pow ι = Y ⊓ (B' ⊔ I.pow ι) := by rw [sup_comm, inf_sup_assoc_of_le _ r.3, sup_comm]
  have p₁ := adds_pow_sub r b
  have p₂ := adds_sup_pow q b
  have q₁ : IsSubbundlePair B' (B' ⊔ Y ⊓ I.pow ι) := ⟨q.1, by in_class, le_sup_left⟩
  have q₂ : IsSubbundlePair (B' ⊔ Y ⊓ I.pow ι) (Y ⊓ (B ⊔ I.pow ι)) := ⟨by in_class, by in_class, by order⟩
  refine (h0_subadd q₁ q₂ u).trans (add_le_add ?_ ((h0_le_of_inf q₂ p₂.isSubbundlePair_tensor inf_le_right (by rw [e]; order) u).trans ?_))
  · have := p₁.symm.h0_le_add (-v) u
    have d := p₁.ht_eq
    have d' := (adds_pow_quot r b).ht_eq
    simp only [rk_bot, ht_bot, rk_top, ht_top, Nat.card_unique, Nat.cast_one, neg_neg, neg_add_eq_sub] at this d d'
    rw [(alike_of_sup_inf p₁.isSubbundlePair_tensor q₁ (sup_comm ..) (by order) (by linarith)).h0_eq]
    nlinarith [h0_nonneg r (u - v), rk_le_one I]
  · have := p₂.symm.h0_le_add 0 u
    simp only [neg_zero, h0_top b le_rfl, zero_add, rk_top, Nat.card_unique, Nat.cast_one] at this
    nlinarith [h0_nonneg q u, rk_nonneg I]

namespace Tower
variable {Ω : Tower} {X G G' B' B₀ Y₀ : Ω.Seq ι} {B Y : Ω.L'.Sub ι} {T : Set Site}

theorem tendsto_h0_zero (b : Ω.Λ.Best B' B) (r : Ω.Rep G Y) (l : ∀ n, B' n ≤ G n) (q : IsSubbundlePair B Y) (z : h0 B Y u ≤ 0) :
    Tendsto (fun n => h0 (B' n) (G n) (Ω.c n * u) / Ω.c n) 𝓤ₙ (𝓝 0) := by
  have s n : IsSubbundlePair (B' n) (G n) := ⟨b.bdl n, r.bdl n, l n⟩
  refine tendsto_zero (fun n => div_nonneg (h0_nonneg (s n) _) (Ω.c_pos n).le) fun ε p => ?_
  filter_upwards [Ω.Λ.eventually_slopesNear (D := 0) (a := -u) b r.lim ((slopesNear_iff q).2 (by simpa using z)) p] with n h
  rw [div_le_iff₀' (Ω.c_pos n)]
  simp only [slopesNear_iff (s n), Pi.zero_apply, map_zero, mul_neg, neg_neg] at h; exact h

theorem Rep.flatten (r : Ω.Rep G Y) (o : ∀ n, On T (G n)) :
    ∃ H, Ω.Rep H Y ∧ (∀ n, G n ≤ H n) ∧ (∀ n, On T (H n)) ∧ ∀ n, SlopesLe 0 (H n) ⊤ (Ω.c n * Ω.M n) := by
  have q n := isSubbundlePair_top (r.bdl n)
  have p n := mul_pos (Ω.c_pos n) (Ω.s_pos n)
  refine ⟨fun n => step (G n) ⊤ (Ω.c n * Ω.s n), r.of_le (r.lim.congr_dist (squeeze_zero (by simp) (fun n => ?_) r.small)) (fun n => bundle_step (q n) _)
    (fun n => on_step (q n) (r.off n) (by simp) _) fun n => ?_, fun n => le_step (q n) _, fun n => on_step (q n) (o n) (by simp) _,
    fun n => (slopesLe_step (q n) _).mono (mul_le_mul_of_nonneg_left (Ω.s_le_M n) (Ω.c_pos n).le)⟩
  · rw [dist_comm, dist_of_le (le_step (q n) _), div_div, le_div_iff₀' (p n)]; exact mul_step_le_ht (q n) _
  · exact (ht_step_le_left (q n) _).trans (sub_le_self _ (mul_nonneg (p n).le (sub_nonneg.2 (rk_mono (le_step (q n) _)))))

theorem exists_plus {I : Ω.Seq Unit} {C : ℝ} (b : Ω.Λ.Best B' B) (r' : Ω.Rep B' B) (rB : Ω.Rep B₀ B) (rY : Ω.Rep Y₀ Y) (q : IsSubbundlePair B Y)
    (o' : ∀ n, On T (B' n)) (oB : ∀ n, On T (B₀ n)) (oY : ∀ n, On T (Y₀ n)) (bI : ∀ n, Bdl (I n)) (oI : ∀ n, On Tᶜ (I n)) (off : ∀ n, On Ω.Sᶜ (I n))
    (sI : ∀ n, SlopesLe 0 (I n) ⊤ (Ω.c n * Ω.M n)) (hI : ∀ᶠ n in 𝓤ₙ, ht (I n) / Ω.c n ≤ C)
    (tI : Tendsto (fun n => h0 ⊥ (I n) (Ω.c n * v) / Ω.c n) 𝓤ₙ (𝓝 0)) (z : h0 B Y (u - v) ≤ 0) (p : 0 < a + u) :
    ∃ G' G : Ω.Seq ι, Ω.Rep G' B ∧ ∀ n, IsSubbundlePair (G' n) (G n) ∧ On Ω.Sᶜ (G n) ∧ Y₀ n ⊓ (B₀ n ⊔ (I n).pow ι) ≤ G n ∧
      SlopesLe 0 (G n) ⊤ (Ω.c n * (2 * Ω.M n)) ∧ SlopesLe 0 (G' n) (G n) (Ω.c n * a) := by
  obtain ⟨B₁, rB, lB, oB, sB⟩ := (sup_idem B ▸ r'.sup rB).flatten fun n => Class.sup _ (o' n) (oB n)
  obtain ⟨Y₁, rY, lY, oY, sY⟩ := (sup_eq_right.2 q.3 ▸ rB.sup rY).flatten fun n => Class.sup _ (oB n) (oY n)
  simp only [sup_le_iff, forall_and] at lB lY
  let G n := Y₁ n ⊓ (B₁ n ⊔ (I n).pow ι)
  have qG n : IsSubbundlePair (B' n) (G n) :=
    ⟨b.bdl n, Bdl.inf (rY.bdl n) (Bdl.sup (rB.bdl n) (Bdl.pow (bI n))), le_inf ((lB.1 n).trans (lY.1 n)) (le_sup_of_le_left (lB.1 n))⟩
  have oG n : On Ω.Sᶜ (G n) := Class.inf _ (rY.off n) (Class.sup _ (rB.off n) (Class.pow _ (off n)))
  have h : Tendsto (fun n => h0 (B' n) (G n) (Ω.c n * u) / Ω.c n) 𝓤ₙ (𝓝 0) := by
    have t := ((tendsto_h0_zero b rY (fun n => (lB.1 n).trans (lY.1 n)) q z).add (tI.mul (rY.lim.tendsto_rk.sub b.lim.tendsto_rk))).add
      ((tendsto_h0_zero b rB lB.1 ⟨q.1, q.1, le_rfl⟩ (h0_self q.1 u).le).add ((rB.lim.tendsto_rk.sub b.lim.tendsto_rk).const_mul C))
    refine squeeze_zero' (.of_forall fun n => div_nonneg (h0_nonneg (qG n) _) (Ω.c_pos n).le) (hI.mono fun n h => ?_) (by simpa using t)
    have c := Ω.c_pos n
    have := sub_nonneg.2 (rk_mono (lB.1 n))
    grw [← h, h0_layers ⟨b.bdl n, rB.bdl n, lB.1 n⟩ ⟨rB.bdl n, rY.bdl n, lY.1 n⟩ (bI n) ⟨T, o' n, oI n⟩ ⟨T, oB n, oI n⟩ ⟨T, oY n, oI n⟩ _ (Ω.c n * v)]
    rw [← mul_sub]; apply le_of_eq; ring
  let G' n := step (B' n) (G n) (Ω.c n * a)
  have d : Tendsto (fun n => rk (G' n) - rk (B' n)) 𝓤ₙ (𝓝 0) := by
    refine squeeze_zero (fun n => sub_nonneg.2 (rk_mono (le_step (qG n) _))) (fun n => ?_) (by simpa using h.div_const (a + u))
    rw [le_div_iff₀ p, le_div_iff₀ (Ω.c_pos n)]; linarith [mul_step_le (qG n) (Ω.c n * a) (Ω.c n * u)]
  refine ⟨G', G, ⟨b.lim.congr_dist (d.congr fun n => by rw [dist_comm, dist_of_le (le_step (qG n) _)]), fun n => bundle_step (qG n) _,
    fun n => on_step (qG n) (r'.off n) (oG n) _, ?_⟩, fun n => ⟨subquotient_step_right (qG n) _, oG n, by grw [lB.2 n, lY.2 n], ?_, slopesLe_step (qG n) _⟩⟩
  · refine squeeze_zero (fun n => div_nonneg (div_nonneg (ht_nonneg (bundle_step (qG n) _)) (Ω.c_pos n).le) (Ω.s_pos n).le)
      (fun n => div_le_div_of_nonneg_right ?_ (Ω.s_pos n).le) ((b.tendsto_ht.sub (d.const_mul a)).div_atTop Ω.tendsto_s)
    rw [div_le_iff₀ (Ω.c_pos n), sub_mul, div_mul_cancel₀ _ (Ω.c_pos n).ne']; linarith [ht_step_le_left (qG n) (Ω.c n * a)]
  · have i : Indep (B₁ n) (I n) := ⟨T, oB n, oI n⟩
    have := (adds_sup_pow (isSubbundlePair_top (rB.bdl n)) (bI n)).le (sB n) (sI n)
    rw [top_sup_eq, ← mul_add, ← two_mul] at this
    simpa using ((sY n).mono (by nlinarith [Ω.c_pos n, Ω.M_pos n])).inf this (isSubbundlePair_top (rY.bdl n)) (isSubbundlePair_top (Bdl.sup (rB.bdl n) (Bdl.pow (bI n))))

theorem Val.exists_near (h : Ω.Val X G) (h' : Ω.Val X fun n => ((Ω.seg w n).inf (Ω.P n).I).pow ι) (q : ∀ n, IsSubbundlePair (G' n) (G n))
    (o' : ∀ n, On Ω.Sᶜ (G' n)) (o : ∀ n, On Ω.Sᶜ (G n)) (s : ∀ n, SlopesLe 0 (G n) ⊤ (Ω.c n * (2 * Ω.M n)))
    (s' : ∀ n, SlopesLe 0 (G' n) (G n) (Ω.c n * a)) (l : a < -w) : ∃ X', Ω.Val X' G' ∧ Ω.Near X X' := by
  let V := Ω.along (Ω.seg w)
  have p n : Adds (G' n) (G n) (Ω.plus (Ω.seg w) n) (V.J n) _ _ :=
    adds_pow (q n) (Ω.subq_plus_inf n) (On.indep_compl (Class.prod _ (Ω.on_plus (V.on_S n)) (V.on_S n)) (Class.prod _ (o' n) (o n))).symm
  have off n : On (Ω.P n).baseᶜ ((Ω.plus (Ω.seg w) n).pow ι) := Class.pow _ (Ω.on_plus (V.off n))
  have v := ((h.inf h').anti h.neutral (by simp)).of_slopes (δ := (-w - a) / 2) (fun n => (p n).isSubbundlePair_tensor)
    (fun n => Class.sup _ (Class.inf _ (Ω.off_base (o' n)) (h'.off n)) (Class.inf _ (h.off n) (off n))) (by linarith)
    (fun n => by simpa using (s n).inf (Ω.slopes_pow n (Ω.seg w n)) (isSubbundlePair_top (q n).2) (isSubbundlePair_top (Bdl.pow (Ω.isBundle_finset_inf ..)))) <| by
      filter_upwards [(tendsto_tolerance.add (Ω.wide_seg w)).eventually_le_const (u := (w - a) / 2) (by linarith)] with n e
      exact ((p n).le (s' n) (Ω.slopes_plus n)).mono (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (Ω.c_pos n).le)
  refine (v.mono (fun n => Class.sup _ (Ω.off_base (o' n)) (off n)) fun n => sup_le_sup inf_le_left inf_le_right).drop
    (fun n => Ω.off_base (o' n)) (fun n => ?_) ((Ω.wide_seg w).le.mono fun n => (Ω.P n).block _)
  exact (On.indep_compl (Class.pow _ (Ω.P n).on_R) (Ω.on_plus (d := Ω.seg w) (V.off n))).sup_left
    (On.indep_compl (Ω.on_plus (V.on_S n)) (o' n)).symm

theorem tendsto_h0_inf {d : ℕ → Finset ℕ} (t : Tendsto (fun n => (d n).card * Ω.D n) 𝓤ₙ (𝓝 u)) (l : v < u) :
    Tendsto (fun n => h0 ⊥ ((d n).inf (Ω.P n).I) (Ω.c n * v) / Ω.c n) 𝓤ₙ (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun n => div_nonneg (h0_nonneg (isSubbundlePair_bot (Ω.isBundle_finset_inf ..)) _) (Ω.c_pos n).le) ?_
    (by simpa using tendsto_tolerance.const_mul (max v 0))
  filter_upwards [degree_le t, (t.sub tendsto_tolerance).eventually_const_le (u := v) (by simpa)] with n b e
  have c := Ω.c_pos n
  have q := Ω.subq_plus_inf (d := d) n
  have : rk (Ω.plus d n) ≤ stageTolerance n := (le_mul_of_one_le_left (by simp) (Ω.one_le_s n)).trans ((Ω.P n).block _ b)
  grw [h0_subadd (isSubbundlePair_bot q.1) q, (Ω.slopes_plus n).h0_eq q (by nlinarith), h0_le_ht (isSubbundlePair_bot q.1), ← this]
  rw [div_le_iff₀' c, ← mul_assoc, mul_max_of_nonneg _ _ c.le]; simp

theorem zero_estimate (q : IsSubbundlePair B Y) (oB : On Ω.Sᶜ B) (oY : On Ω.Sᶜ Y) (s : SlopesLe 0 B Y a) (lt : a < -x) (l : x ≤ k) :
    Ω.Γ k Y ⊓ Ω.Δ k x B ≤ Ω.Γ k B := by
  obtain ⟨X₁, c₁, h₁, e₁⟩ := exists_sec Ω.all k oY
  obtain ⟨X₂, c₂, h₂, e₂⟩ := exists_sec (Ω.along (Ω.seg x)) k oB
  obtain ⟨Z, c, h, e⟩ := exists_sec Ω.all k oB
  obtain ⟨Y₀, rY, v₁⟩ := has_all.1 h₁
  obtain ⟨B₀, rB, v₂⟩ := h₂.locus (V' := Ω.along (Ω.arc k x)) fun n => Finset.inf_mono (Ω.arc_subset n)
  obtain ⟨H, rH, vZ⟩ := has_all.1 h
  obtain ⟨B', b, r'⟩ := exists_best q.1 oB
  obtain ⟨T, sub, t, o⟩ : ∃ T ⊆ Ω.Sᶜ, T.Countable ∧ ∀ i n, On T (![B', B₀, Y₀, H] i n) := by
    have (i : Fin 4) n : On Ω.Sᶜ (![B', B₀, Y₀, H] i n) := by fin_cases i; exacts [r'.off n, rB.off n, rY.off n, rH.off n]
    choose T sub t o using fun i n => On.exists_countable (this i n)
    exact ⟨⋃ i, ⋃ n, T i n, by simpa using sub, by simpa using t, fun i n => On.mono (o i n) (Set.subset_iUnion₂ (s := T) i n)⟩
  let pts n (d : Finset ℕ) := ⋃ i ∈ d, (Ω.P n).point i
  have pS n d : pts n d ⊆ Ω.S := Set.iUnion₂_subset fun i _ => Ω.point_subset n i
  have pI n d : On (pts n d) (d.inf (Ω.P n).I) := Class.finsetInf _ fun i m => On.mono ((Ω.P n).on_I i) (Set.subset_biUnion_of_mem m)
  have pd n : Disjoint (((Ω.P n).base ∪ pts n (Ω.seg k n)) ∪ T) (pts n (Ω.arc k x n)) := by
    refine .union_left (.union_left (by simp [pts, (Ω.P n).disjoint]) ?_) (disjoint_compl_left.mono sub (pS ..))
    exact Set.disjoint_iUnion₂_left.2 fun i m => Set.disjoint_iUnion₂_right.2 fun j m' =>
      (Ω.P n).pairwise (Finset.disjoint_iff_ne.1 (Ω.seg_disjoint le_rfl n) i m j m')
  choose g fix new using fun n => GaussianFoundations.exists_copy ((Ω.countable.mono (Set.union_subset (Ω.base_subset n) (pS ..))).union t)
    (Ω.countable.mono (pS ..)) (Ω.countable.union t) (pd n)
  have fB n s (m : s ∈ (Ω.P n).base) := fix n s (.inl (.inl m))
  have fT i n := On.fixed (o i n) fun s m => fix n s (.inr m)
  have fI n := On.fixed (pI n _) fun s m => fix n s (.inl (.inr m))
  have deg := Ω.tendsto_arc l
  obtain ⟨G', G, r, p⟩ := exists_plus (I := fun n => perm (g n) ((Ω.arc k x n).inf (Ω.P n).I)) (C := 2 * (k - x + 1)) (u := k + (-x - a) / 2)
    (v := k - x - (-x - a) / 2) (a := -k - (-x - a) / 4) b r' rB rY q (o 0) (o 1) (o 2) (fun n => (subbundle_perm_iff _).2 (Ω.isBundle_finset_inf ..))
    (fun n => On.compl (On.image (pI ..) _) ((new n).mono_left Set.subset_union_right))
    (fun n => On.compl (On.image (pI ..) _) ((new n).mono_left Set.subset_union_left))
    (fun n => by simpa only [Lax.map_top] using (Ω.slopes_inf n _).perm (isSubbundlePair_top (Ω.isBundle_finset_inf ..)) (g n))
    ((deg.eventually_le_const (lt_add_one _)).mono fun n e => by
      rw [ht_perm _ (Ω.isBundle_finset_inf ..), div_le_iff₀ (Ω.c_pos n)]
      grw [ht_finsetInf_le fun i _ => (Ω.P n).isBundle_I i, Finset.sum_le_card_nsmul _ _ _ fun i _ => (Ω.P n).ht_I i, nsmul_eq_mul]
      nlinarith [Ω.c_pos n])
    ((tendsto_h0_inf (v := k - x - (-x - a) / 2) deg (by linarith)).congr fun n => by
      rw [← h0_perm (g n) (isSubbundlePair_bot (Ω.isBundle_finset_inf ..)), Lax.map_bot])
    (s.h0_eq q (by linarith)).le (by linarith)
  simp only [forall_and] at p
  obtain ⟨qG, oG, lG, sG, sG'⟩ := p
  have cX := (c₁.inf c₂).inf (Ω.const_cuts (Ω.seg k) ι)
  have vG := (((v₁.inf v₂).anti cX.neutral fun _ => inf_le_left).perm fB).mono (fun n => Ω.off_base (oG n)) fun n => by
    rw [Hom.map_inf, Hom.map_sup, Lax.map_pow]; erw [fT 2 n, fT 1 n]; exact lG n
  have vT := (((val_cuts (Ω.wide_seg k).le).pow ι).anti cX.neutral fun _ => inf_le_right).perm fB
  simp only [Lax.map_pow, fI] at vT
  obtain ⟨X', v, near⟩ := vG.exists_near vT qG r.off oG sG sG' (by linarith)
  obtain ⟨X'', c', h', ge⟩ := (has_all.2 ⟨_, r, v⟩).const
  have max := c'.tendsto c k
  rw [← e, excess_eq_zero₂.2 h'.le_sec] at max
  have near := (((near.trans (.of_le ge)).inf (vT.near_cuts (Ω.wide_seg k).le)).trans max).perm fun n => (g n)⁻¹
  simp only [inf_idem, perm_inv_perm] at near
  have back := rH.has (V := Ω.all) (vZ.perm (g := fun n => (g n)⁻¹) fun n s m => Equiv.Perm.inv_eq_iff_eq.2 (fB n s m).symm)
    fun n => le_sup_of_le_left (by rw [← (perm (g n)).le_iff, perm_perm_inv]; exact (fT 3 n).ge)
  refine le_trans ?_ (back.le_of_near cX.neutral near)
  rw [(c₁.inf c₂).psi_inf_segmentCutSequence_pow, ψ_inf c₁ c₂, ← e₁, ← e₂]

end Tower
end GaussianFoundations.RiemannRochFamily
