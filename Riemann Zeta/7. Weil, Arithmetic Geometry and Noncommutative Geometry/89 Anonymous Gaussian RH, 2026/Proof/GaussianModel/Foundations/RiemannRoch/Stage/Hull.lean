import GaussianModel.Foundations.RiemannRoch.Stage.Defs
import GaussianModel.Foundations.Sites.Words
import GaussianModel.Foundations.Sites.Packing
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Finset Lin.Sub Filter Topology
variable {L : Lin} [World L] {ι : Type} [Finite ι] {a : ℝ}

theorem cost_card_sub_rk_add_mul_exc_nonneg (p : 0 ≤ a) (K R : L.Sub ι) : 0 ≤ Nat.card ι - rk K + a * exc K R :=
  add_nonneg (sub_nonneg.2 (rk_le_card K)) (mul_nonneg p (exc_nonneg ..))

theorem hull_le {K R : L.Sub ι} (p : 0 ≤ a) (h : Neutral K) : hull a R ≤ Nat.card ι - rk K + a * exc K R :=
  csInf_le ⟨0, Set.forall_mem_image.2 fun K _ => cost_card_sub_rk_add_mul_exc_nonneg p K R⟩ ⟨K, h, rfl⟩

theorem le_hull {R : L.Sub ι} {H : ℝ} (h : ∀ K, Neutral K → H ≤ Nat.card ι - rk K + a * exc K R) : H ≤ hull a R :=
  le_csInf ⟨_, ⊤, Neutral.top, rfl⟩ (Set.forall_mem_image.2 h)

theorem hull_nonneg (p : 0 ≤ a) (R : L.Sub ι) : 0 ≤ hull a R := le_hull fun K _ => cost_card_sub_rk_add_mul_exc_nonneg p K R

theorem exists_minimiser {R : L.Sub ι} {H : ℝ} (p : 0 ≤ a) (h : hull a R < H) :
    ∃ K, Neutral K ∧ Nat.card ι - rk K ≤ H ∧ a * exc K R ≤ H := by
  obtain ⟨_, ⟨K, n, rfl⟩, l⟩ := exists_lt_of_csInf_lt (by exact ⟨_, ⊤, Neutral.top, rfl⟩) h
  exact ⟨K, n, by linarith [mul_nonneg p (exc_nonneg K R)], by linarith [rk_le_card K]⟩

theorem hull_mono {R R' : L.Sub ι} {b : ℝ} (p : 0 ≤ a) (l : a ≤ b) (h : R' ≤ R) : hull a R ≤ hull b R' :=
  le_hull fun K n => (hull_le p n).trans (by have := p.trans l; have := exc_nonneg K R; gcongr)

theorem hull_perm (p : 0 ≤ a) (g) (R : L.Sub ι) : hull a (perm g R) = hull a R := by
  have h g (R : L.Sub ι) : hull a (perm g R) ≤ hull a R :=
    le_hull fun K n => by simpa using hull_le (R := perm g R) p ((neutral_perm g).2 n)
  exact (h g R).antisymm (by simpa using h g⁻¹ (perm g R))

theorem hull_inf_le (p : 0 ≤ a) (R R' : L.Sub ι) : hull a (R ⊓ R') ≤ hull a R + hull a R' := by
  refine sub_le_iff_le_add.1 (le_hull fun K n => sub_le_comm.1 (le_hull fun K' n' => ?_))
  linarith [hull_le (R := R ⊓ R') p (Neutral.inf n n'), rk_sup_add_inf K K', rk_le_card (K ⊔ K'),
    mul_le_mul_of_nonneg_left (excess_inf_inf K K' R R') p]

theorem hull_sup_pow {R : L.Sub ι} {Y : L.Sub Unit} (p : 0 ≤ a) (i : Indep R Y) : (1 - rk Y) * hull a R ≤ hull a (R ⊔ Y.pow ι) := by
  refine le_hull fun X n => ?_
  obtain ⟨S, T, hS, hT, d, oR, oY⟩ := i.exists_countable
  obtain ⟨g, c, -⟩ := exists_copies ℕ hS hT hS d
  have key ε (e : ε > 0) : hull a R - ((rk Y + ε) * hull a R + ε * (a * Nat.card ι)) ≤ Nat.card ι - rk X + a * exc X (R ⊔ Y.pow ι) := by
    obtain ⟨j, large, j0⟩ := ((eventually_sum_min_binTail e).and (eventually_gt_atTop 0)).exists
    specialize large (rk Y) (hull a R) (a * Nat.card ι) (rk_nonneg _) (rk_le_one _) (hull_nonneg p _) (by positivity)
    have ranks := sum_rk_sorted (fun i => perm (g i) X) j
    have errors := sum_excess_sorted_le₂ (fun i => perm (g i) X) (fun i => perm (g i) (R ⊔ Y.pow ι)) j
    simp only [Emb.excess_hom_eq, Emb.rk_eq] at ranks errors
    simp only [Hom.map_sup, Lax.map_pow, On.fixed oR (c.fix _)] at errors
    set K := sorted (fun i => perm (g i) X) j
    set B := sorted (fun i => R ⊔ (perm (g i) Y).pow ι) j with hB
    have := sum_le_sum fun r (m : r ∈ range j) => show hull a R - min (hull a R) (a * Nat.card ι * binTail (rk Y) j (r + 1)) ≤
        Nat.card ι - rk (K (r + 1)) + a * exc (K (r + 1)) (B (r + 1)) by
      have : exc (B (r + 1)) R ≤ Nat.card ι * binTail (rk Y) j (r + 1) := by
        rw [hB, sorted_sup_pow (fun i _ => c.indep_shared oR oY i) (mem_range.1 m), ← c.rk_sorted oY, ← rk_pow, exc, sup_right_comm, sup_idem]
        exact sub_le_iff_le_add'.2 (rk_sup_le ..)
      refine sub_le_comm.1 (le_min (by linarith [cost_card_sub_rk_add_mul_exc_nonneg p (K (r + 1)) (B (r + 1))]) ?_)
      nlinarith [hull_le (K := K (r + 1)) (R := R) p (Neutral.sorted fun i _ => (neutral_perm _).2 n), excess_triangle₄ (K (r + 1)) (B (r + 1)) R]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at this ranks errors
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 j0)
    linarith [mul_le_mul_of_nonneg_left errors p]
  refine le_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds ?_) (eventually_nhdsWithin_of_forall key)
  exact Continuous.tendsto' (by fun_prop) _ _ (by ring)

theorem hull_sup {R Y : L.Sub Unit} (p : 0 ≤ a) (i : Indep R Y) : (1 - rk Y) * hull a R ≤ hull a (R ⊔ Y) := by
  simpa using hull_sup_pow p i

theorem hull_pow_sup {R : L.Sub Unit} {Y : L.Sub ι} (p : 0 ≤ a) (i : Indep Y R) : (Nat.card ι - rk Y) * hull a R ≤ hull a (R.pow ι ⊔ Y) := by
  cases isEmpty_or_nonempty ι
  · exact (mul_nonpos_of_nonpos_of_nonneg (by simp) (hull_nonneg p _)).trans (hull_nonneg p _)
  refine le_hull fun X n => ?_
  obtain ⟨S, hS, oR, oY, oX⟩ := Site.exists_large ((eventually_on R).and ((eventually_on Y).and (eventually_on X)))
  obtain ⟨Φ, h, b, e, o⟩ := exists_fresh_packing L ι hS
  have k := (hull_sup (R := R) (Y := pack Φ Y) p (Indep.symm (by unfold pack; indep))).trans (hull_le p (Neutral.pack ⟨b, e⟩ n))
  have ob := (On _).packBase o
  have : R ⊔ pack Φ Y = pack Φ (R.pow ι ⊔ Y) := by rw [h.packs.pack_sup (by indep) (by indep), h.packs.pack_pow (by indep)]; simp
  rw [this, h.excess_pack_eq_div_card (by indep) (by indep), h.rk_pack (by indep), h.rk_pack (by indep), Nat.card_unique (α := Unit)] at k
  have c : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  field_simp at k
  simpa using k

theorem excess_le_of_slopes₃ {R : L.Sub Unit} {X Y' Y : L.Sub ι} {s b δ : ℝ} (n : Neutral X) (hR : Bdl R) (h : IsSubbundlePair Y' Y) (i' : Indep Y' R)
    (i : Indep Y R) (sR : SlopesLe 0 R ⊤ s) (sY : SlopesLe 0 Y ⊤ b) (sY' : SlopesLe 0 Y' Y (-s - δ)) :
    δ * exc X (R.pow ι ⊔ Y') ≤ (δ + s + b) * exc X (R.pow ι ⊔ Y) := by
  have key {Y' Y : L.Sub ι} {b} (h : IsSubbundlePair Y' Y) (i' : Indep Y' R) (i : Indep Y R) (H : SlopesLe 0 Y' Y b) :
      ht (X ⊓ (Y' ⊔ R.pow ι)) - ht (X ⊓ (Y ⊔ R.pow ι)) ≤ (b + s) * (rk (X ⊓ (Y ⊔ R.pow ι)) - rk (X ⊓ (Y' ⊔ R.pow ι))) := by
    have p := adds_sup_pow h hR
    obtain ⟨b', b, l⟩ := p.isSubbundlePair_tensor
    exact slopesLe_zero.1 ((p.le H sR).of_inf p.isSubbundlePair_tensor (Bdl.inf n.1 b) inf_le_right (by rw [inf_assoc, inf_eq_right.2 l])) _
      (Bdl.inf n.1 b) (inf_le_inf_left _ l) le_rfl
  have low := key h i' i sY'
  have high := key (isSubbundlePair_top h.2) i .top_left sY
  rw [top_sup_eq, inf_top_eq, n.2] at high
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sup_comm _ Y, sup_comm _ Y']
  linarith [ht_nonneg (Bdl.inf n.1 (Bdl.sup h.1 (Bdl.pow hR)))]

theorem hull_sup_perm {R Y : L.Sub Unit} {g} (p : 0 ≤ a) (i : Indep R Y) (i' : Indep R (perm g Y)) :
    hull a (R ⊔ perm g Y) = hull a (R ⊔ Y) := by
  obtain ⟨S, T, hS, hT, d, oR, oY⟩ := i.exists_countable
  obtain ⟨U, oR', oY'⟩ := i'
  obtain ⟨k, fix, move⟩ := Site.exists_glue₂ (S := S ∩ U) (T := T ∩ g ⁻¹' Uᶜ) (hS.mono Set.inter_subset_left)
    (hT.mono Set.inter_subset_left) 1 g (d.mono Set.inter_subset_left Set.inter_subset_left)
    (by rw [Set.image_inter_preimage]; exact disjoint_compl_right.mono (by simp) Set.inter_subset_right)
  rw [← hull_perm p k (R ⊔ Y), Hom.map_sup, On.fixed (On.inter oR oR') fix, On.congr (On.inter oY (on_perm.1 oY')) move]

end GaussianFoundations.RiemannRochFamily
