-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Heights.SpanSheaves
import GaussianModel.Foundations.Graphs.Heights.Defs

noncomputable section
namespace GaussianFoundations.Heights
open Finset Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {k : ℕ} {a a' t μ μ' w : ℝ}

/-- Conditions for kernel height with fields `alg`, `cuts`. See `Heights.IsKernel.ht_le`. -/
structure IsKernel (c : Curve L Z) (B B' : ℕ → L.Sub Unit) (t : ℝ) (K : ∀ k, L.Sub (Fin k)) (μ : ℝ) : Prop where
  alg : ∀ k, c.Alg (K k)
  cuts : ∀ᶠ y : c.Point in c.generic, ∃ J, (∀ k, y (K k) = c.σ.van k J) ∧ ∫ v, J v = μ ∧ CutsOut (fun m => sheaf (B m) ⊔ sheaf (y (B' m))) t J

theorem apply_span (y : c.Point) {B : ℕ → L.Sub Unit} {P : Finset ℕ → L.Sub Unit} (h : ∀ i, y.Dom (B i)) (s : ∀ S, y.Dom (sec c.σ k w (sheaf (P S))))
    (m j) : y.Dom (span c.σ k w P (·.inf B) m j) ∧ y (span c.σ k w P (·.inf B) m j) = span c.σ k w P (·.inf fun i => y (B i)) m j := by
  unfold span
  exact ⟨by in_class, by simp (disch := (intros; in_class)) [y.map_const (const_sec ..)]⟩

theorem tendsto_sec {I : ℕ → L.Sheaf Unit} {V : L.Sub (Fin k)} (h : Tendsto (fun n => c.σ.Γ k (I n)) atTop (𝓝 (V.left Unit))) :
    Tendsto (fun n => sec c.σ k w (I n)) atTop (𝓝 (V ⊓ c.σ.T k w)) := by
  rw [show V ⊓ c.σ.T k w = (V.left Unit ⊓ (c.σ.T k w).left Unit).reindex (.prodPUnit _) by ext; simp]
  exact ((continuous_comap _).tendsto _).comp (h.inf_nhds tendsto_const_nhds)

variable [RegularDivisors L] {B B' : ℕ → L.Sub Unit} {K K' : ∀ k, L.Sub (Fin k)}

theorem IsKernel.tendsto (H : IsKernel c B B' t K μ) {U} {g : ℕ → Equiv.Perm Site} (h : ∀ m, Alphabet c.σ U fun i => perm (g i) (B m))
    (h' : ∀ m, Alphabet c.σ U fun i => perm (g i) (B' m)) (alg : ∀ m, c.Alg (B' m)) (a0 : 0 < a) (a0' : 0 < a')
    (ha : ∀ m > 0, ht (B m) ≤ a / m) (ha' : ∀ m > 0, ht (B' m) ≤ a' / m) {m d j : ℕ → ℕ} {r : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / m n) atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0)) (P : ∀ n, Prunes (m n) (d n) (r n))
    (hj : Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 (1 - t))) (l : 30 * a ≤ w) (hk : w ≤ k) :
    w - μ ≤ rk (K k ⊓ c.σ.T k w) ∧ Tendsto (fun n => univ.sup fun b => span c.σ k w (pruned (half b fun i => perm (g i) (B (m n))) (15 * a))
      (pruned (half b fun i => perm (g i) (B' (m n))) (15 * a')) (m n) (j n)) atTop (𝓝 (K k ⊓ c.σ.T k w)) := by
  let Q n b := pruned (half b fun i => perm (g i) (B (m n))) (15 * a)
  have G : ∀ᶠ y : c.Point in c.generic, (∀ n i, y.Dom (perm (g i) (B' (m n)))) ∧ (∀ n b S, y.Dom (sec c.σ k w (sheaf (Q n b S)))) ∧
      y.Dom (K k) ∧ y.Dom (c.σ.T k w) := by
    simp only [eventually_and, eventually_countable_forall]
    exact ⟨fun _ _ => c.eventually_dom (c.alg_perm.2 (alg _)), fun _ _ _ => c.eventually_dom (c.alg_of_const (const_sec ..)),
      c.eventually_dom (H.alg k), c.eventually_dom (c.alg_of_const (c.σ.const_T ..))⟩
  obtain ⟨y, ⟨dB, dS, dK, dT⟩, J, e, rfl, cut⟩ := (G.and H.cuts).exists
  have hY n : Alphabet c.σ U fun i => y (perm (g i) (B' (m n))) :=
    ⟨⟨(h 0).disjoint, fun i => y.on ((h' _).on i), fun _ => y.isBundle_point_apply _⟩, (h 0).off, fun _ => c.C.regular_const (y.const _)⟩
  let I n b := mixed (half b fun i => perm (g i) (B (m n))) (half b fun i => y (perm (g i) (B' (m n)))) (m n)
  have lim b {j : ℕ → ℕ} (hj : Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 (1 - t))) : TendsTo (fun n => I n b (j n)) J := by
    have := cut m j (fun _ => half b g) hm hj
    simp only [Hom.map_sup, move_sheaf, ← y.map_perm] at this
    exact this fun n => ⟨half b U, fun i _ => (Lies _).sup (lies_sheaf ((h _).on _)) (lies_sheaf ((hY n).on _)),
      fun _ _ _ l => ((h 0).half b).disjoint l.ne⟩
  have lim' b := lim b (j := fun n => j n + d n + d n) (by simpa [add_div] using (hj.add hd).add hd)
  have dom n : c.σ.Dom (I n true (j n)) := ((h _).half _).dom_mixed ((hY n).half _)
  have dV := y.Dom.inf dK dT
  have eV : y (K k ⊓ c.σ.T k w) = c.σ.van k J ⊓ c.σ.T k w := by rw [y.emb.map_inf dK dT, e, y.map_const (c.σ.const_T ..)]
  generalize K k ⊓ c.σ.T k w = V at dV eV ⊢
  have rV : rk V = max (w - ∫ v, J v) 0 := by rw [← y.emb.rk_eq dV, eV, c.σ.vanLaws.rk_inf_T ⟨_, fun n => (dom n).1, lim true hj⟩ hk]
  refine ⟨rV ▸ le_max_left .., ?_⟩
  let 𝒦 n b := span c.σ k w (Q n b) (pruned (half b fun i => perm (g i) (B' (m n))) (15 * a')) (m n) (j n)
  let ℒ n b := span c.σ k w (Q n b) (·.inf (half b fun i => perm (g i) (B' (m n)))) (m n)
  have val n b j := apply_span y (B := half b fun i => perm (g i) (B' (m n))) (fun _ => dB n _) (dS n b) (m n) j
  have hts {B : ℕ → L.Sub Unit} {a : ℝ} (h : ∀ m, Alphabet c.σ U fun i => perm (g i) (B m)) (ha : ∀ m > 0, ht (B m) ≤ a / m) n i :
      ht (perm (g i) (B (m n))) ≤ a / m n := (ht_perm _ ((subbundle_perm_iff _).1 ((h _).bdl 0))).trans_le (ha _ (P n).pos)
  have upper b : Tendsto (fun n => exc (𝒦 n b) V) atTop (𝓝 0) := by
    have s : Tendsto (fun n => sec c.σ k w (I n b (j n))) atTop (𝓝 (y V)) := by
      have := c.σ.vanLaws.tendsto (I := fun n => I n b (j n)) (fun n => ((h _).half b).dom_mixed ((hY n).half b)) (lim b hj) k
      exact eV ▸ tendsto_sec this
    refine squeeze_zero (by simp) (fun n => ?_) (tendsto_iff_dist_tendsto_zero.1 s)
    refine (excess_mono₃ (((h' _).half b).span_pruned_le _) le_rfl).trans ?_
    rw [← y.emb.exc_apply_apply (val n b _).1 dV, (val n b _).2]
    exact (excess_mono₃ (((h _).half b).span_le_sec ((hY n).half b) fun _ => y.const _) le_rfl).trans (excess_le_dist₂ ..)
  let I' n b := I n b (j n + d n + d n)
  have lower n : w - height (I' n true) - 3 * (sheafCorank (I' n true) + sheafCorank (I' n false) + r n) * w - r n * (2 * k) ≤ rk (𝒦 n true ⊔ 𝒦 n false) := by
    have x b : exc (ℒ n b (j n + d n)) (𝒦 n b) ≤ r n * k := ((h _).half b).exc_span_pruned_le ((h' _).half b) (P n) a0' fun _ => hts h' ha' n _
    have z := (h (m n)).le_rk_span (j := j n + d n) (ε := sheafCorank (I' n true) + sheafCorank (I' n false)) (hY n) (fun _ => y.const _) (P n) a0 (hts h ha n)
      (Bool.forall_bool.2 ⟨le_add_of_nonneg_left (sheafCorank_nonneg _), le_add_of_nonneg_right (sheafCorank_nonneg _)⟩) l hk
    have z : w - height (I' n true) - _ ≤ rk (ℒ n true (j n + d n) ⊔ ℒ n false (j n + d n)) := z.trans_eq <| by
      rw [← y.emb.rk_eq (y.Dom.sup (val ..).1 (val ..).1), y.emb.map_sup (val ..).1 (val ..).1, (val ..).2, (val ..).2, Fintype.univ_bool,
        sup_insert, sup_singleton]; rfl
    linarith [x true, x false, (rk_le_rk_add_excess _ _).trans (add_le_add_right (excess_sup_sup (ℒ n true (j n + d n)) (ℒ n false (j n + d n)) (𝒦 n true) (𝒦 n false)) _)]
  have T := (((upper true).add (upper false)).const_mul 2).add (((((((lim' true).height.const_sub w).sub
    (((((lim' true).cork.add (lim' false).cork).add hr).const_mul 3).mul_const w)).sub (hr.mul_const (2 * k : ℝ))).max
      (tendsto_const_nhds (x := 0)))).const_sub (rk V))
  simp only [add_zero, mul_zero, zero_mul, sub_zero, ← rV, sub_self] at T
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) T)
  rw [Fintype.univ_bool, sup_insert, sup_singleton, dist_eq_two_mul_excess, add_sub_assoc]
  gcongr 2 * ?_ + (_ - ?_)
  exacts [excess_sup_le₂ .., max_le (lower n) (rk_nonneg _)]

theorem IsKernel.comap_widen (H : IsKernel c B B' t K μ) {j : ℕ} (h : j ≤ k) : (K k).comap (.widen h) = K j := by
  obtain ⟨y, d, d', J, e, -⟩ := ((c.eventually_dom (H.alg k)).and ((c.eventually_dom (H.alg j)).and H.cuts)).exists
  rw [← y.emb.eq_iff (y.Dom.comap d) d', y.emb.map_comap _ d, e, e, c.σ.vanLaws.comap_widen]

theorem IsKernel.ht_le (H : IsKernel c B B' t K μ) (H' : IsKernel c B' B t K' μ') (t1 : t ≤ 1) (μ0 : 0 ≤ μ') (b : ∀ m, Bdl (B m)) (b' : ∀ m, Bdl (B' m))
    (alg : ∀ m, c.Alg (B m)) (alg' : ∀ m, c.Alg (B' m)) (a0 : 0 < a) (a0' : 0 < a') (ha : ∀ m > 0, ht (B m) ≤ a / m)
    (ha' : ∀ m > 0, ht (B' m) ≤ a' / m) (w0 : 0 ≤ w) (hk : w ≤ k) : Bdl (K k ⊓ c.σ.T k w) ∧ ht (K k ⊓ c.σ.T k w) ≤ μ' * w + 450 * a * a' := by
  obtain ⟨S, cS, o⟩ := exists_on_family (Sum.elim B B')
  obtain ⟨g, cp, off⟩ := exists_copies ℕ Set.countable_empty cS c.σ.countable (by simp)
  have A {B : L.Sub Unit} (o : On S B) (b : Bdl B) (h : c.Alg B) : Alphabet c.σ (g · '' S) fun i => perm (g i) B :=
    ⟨⟨cp.pairwise, fun _ => On.image o _, by simpa⟩, fun i => (off i).subset_compl_left, fun _ => c.reg_of_alg (by simpa)⟩
  have h m := A (B := B m) (o (.inl m)) (b m) (alg m)
  have h' m := A (B := B' m) (o (.inr m)) (b' m) (alg' m)
  obtain ⟨m, d, r, hm, hd, hr, P⟩ := exists_prunes
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℕ, Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 (1 - t)) := ⟨_, (tendsto_level t1).comp hm⟩
  obtain ⟨k', hk'⟩ := exists_nat_ge (30 * a')
  have lim {k : ℕ} {w} (l : 30 * a ≤ w) (hk : w ≤ k) := (H.tendsto h h' alg' a0 a0' ha ha' hm hd hr P hj l hk).2
  have rK {k : ℕ} {w : ℝ} (w0 : 0 ≤ w) (hk : w ≤ k) : rk (K k ⊓ c.σ.T k w) ≤ w := (rk_mono inf_le_right).trans (c.σ.rk_T w0 hk).le
  obtain l | l := le_total (30 * a) w
  · obtain ⟨r', lim'⟩ := H'.tendsto h' h alg a0' a0 ha' ha hm hd hr P hj le_rfl hk'
    refine (bdl_and_height_le_of_tendsto (lim l hk) ((((continuous_rk.tendsto _).comp (lim l hk)).const_mul (30 * a')).sub
      (((continuous_rk.tendsto _).comp lim').const_mul (w - 15 * a))) (.of_forall fun n =>
        (h (m n)).ht_span (h' (m n)) (by positivity) (by linarith) hk (by positivity) (by linarith) hk' ..)).imp_right fun e => ?_
    linarith [mul_le_mul_of_nonneg_left r' (show 0 ≤ w - 15 * a by linarith), mul_le_mul_of_nonneg_left (rK w0 hk) a0'.le, mul_nonneg a0.le μ0]
  · obtain ⟨n, hn⟩ := exists_nat_ge (max (30 * a) k)
    rw [max_le_iff, Nat.cast_le] at hn
    obtain ⟨bK, e⟩ := bdl_and_height_le_of_tendsto (lim le_rfl hn.1) (((continuous_rk.tendsto _).comp (lim le_rfl hn.1)).const_mul (15 * a')) (.of_forall fun n =>
      ((h (m n)).ht_span (k' := k') (h' (m n)) (by positivity) (by linarith) hn.1 (by positivity) le_rfl (by linarith) ..).imp_right
        fun e => e.trans (sub_le_self _ (mul_nonneg (by linarith) (rk_nonneg _))))
    have E : K k ⊓ c.σ.T k w = (K n ⊓ c.σ.T n (30 * a)).comap (.widen hn.2) ⊓ c.σ.T k w := by
      rw [Lin.Sub.comap_inf, H.comap_widen, inf_assoc, inf_eq_right.2 (map_le_iff.1 ((c.σ.map_T hn.2 hk).trans_le (c.σ.T_mono n l)))]
    have N := c.C.neutral (c.σ.const_T k w)
    rw [E]
    exact ⟨Bdl.inf (Bdl.comap bK) N.1, (ht_inf_neutral (Bdl.comap bK) N).trans ((ht_comap_le _ bK).trans (by
      linarith [mul_le_mul_of_nonneg_left (rK (by positivity) hn.1) a0'.le, mul_nonneg μ0 w0]))⟩

end GaussianFoundations.Heights
