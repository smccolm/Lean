-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Fibres.LeadingCoefficients
import GaussianModel.Foundations.Fibres.Vanishing

noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset Equiv

theorem exists_levels {p γ : ℝ} (p0 : 0 ≤ p) (γ0 : 0 < γ) (p1 : γ ≤ 1 - p) (n : ℕ) : ∃ q a : ℕ, a ≤ q ∧
    Summable (fun i => 1 - binTail (p + γ / 4) (q * i) (a * i + i)) ∧ Summable fun i => binTail (p + γ / 8 / 2) (q * i) (a * i - n) := by
  obtain ⟨q, big⟩ := ((tendsto_natCast_atTop_atTop.const_mul_atTop γ0).eventually_ge_atTop 32).exists
  have q0 : (0 : ℝ) < q := by nlinarith
  have lo := Nat.le_ceil ((p + γ / 8) * q)
  have hi := (Nat.ceil_lt_add_one (a := (p + γ / 8) * q) (by positivity)).le
  generalize ⌈(p + γ / 8) * q⌉₊ = a at lo hi
  have s : Summable fun i : ℕ => Real.exp (-2 * (γ / 32) ^ 2 * (q * i : ℕ)) :=
    (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (show 0 < 2 * (γ / 32) ^ 2 * q by positivity))).congr fun i => by push_cast; ring_nf
  refine ⟨q, a, by rify; nlinarith, s.of_nonneg_of_le (fun i => sub_nonneg.2 (binTail_le_one (by positivity) (by linarith) ..)) fun i => ?_,
    s.of_norm_bounded_eventually_nat ((eventually_ge_atTop n).mono fun i l => ?_)⟩
  · refine one_sub_binTail_hoeffding (by positivity) (by linarith) (by positivity) ?_
    push_cast; nlinarith [i.cast_nonneg (α := ℝ)]
  · rw [Real.norm_of_nonneg (binTail_nonneg (by positivity) (by linarith) ..)]
    refine binTail_hoeffding (by positivity) (by linarith) (by positivity) ?_
    have : (a * i : ℝ) ≤ (a * i - n : ℕ) + i := by norm_cast; omega
    rw [Nat.cast_mul]; nlinarith [i.cast_nonneg (α := ℝ)]

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {v : L.Place} {ε : ℝ}

variable (c) in
theorem corank_widen {j k : ℕ} (h : j ≤ k) {N : (Fib v).Sub (Fin j)} {N' : (Fib v).Sub (Fin k)} (l : N ≤ N'.comap (.widen h)) :
    corank N' ≤ corank (val v (c.σ.T k j) ⊔ N') + corank N := by
  refine (corank_le_corank_add_excess₂ _ N').trans (add_le_add le_rfl ?_)
  grw [excess_sup_le₂, excess_self₃, add_zero, c.σ.T_nat h, val_map v _ (Class.top _), Lax.map_top, ← map_le_iff.2 l, excess_map_le₃, corank_eq_excess_top]

theorem corank_le_sum {K : ∀ k, L.Sub (Fin k)} (hK : ∀ {j k} (h : j ≤ k), K j ≤ (K k).comap (.widen h)) {H : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i k, H * i ≤ k → k ≤ H * i + H → corank (val v (c.σ.T k (H * i : ℕ)) ⊔ val v (K k)) ≤ f i) (i₀ n k : ℕ) (l : k ≤ H * (i₀ + n)) :
    corank (val v (c.σ.T k (H * i₀ : ℕ)) ⊔ val v (K k)) ≤ ∑ i ∈ range n, f (i₀ + i) := by
  induction n generalizing k with
  | zero => rw [c.σ.T_eq_top (mod_cast l)]; simp
  | succ n ih =>
    rw [sum_range_succ]
    obtain h | h := le_total k (H * (i₀ + n))
    · exact le_add_of_le_of_nonneg (ih k h) ((corank_nonneg _).trans (hf _ _ le_rfl le_self_add))
    grw [← ih _ le_rfl, ← hf _ k h l, add_comm (corank _)]
    refine (corank_widen c h (sup_le ?_ ?_)).trans (add_le_add (corank_anti (by order)) le_rfl)
    · exact ((val v).le_comap (map_le_iff.1 (c.σ.map_T h (by gcongr; omega)).le)).trans (Lin.Sub.comap_mono _ le_sup_left)
    · exact ((val v).le_comap (hK h)).trans (Lin.Sub.comap_mono _ le_sup_right)

/-- Conditions for bounded width with fields `const`, `map_perm`, `letter`. See `Fibres.stage`. -/
structure Twist (c : Curve L Z) {Q : Class L} (ψ : PartialRankEmbedding Q L) : Prop where
  const {ι : Type} [Finite ι] {X : L.Sub ι} : c.C X → ψ X = X
  map_perm (g) (X : L.Sub Unit) : ψ (perm g X) = perm g (ψ X)
  letter (z) : Letter c (ψ (c.A z))

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c] (β : Type) [Fintype β]

theorem stage (n : ℕ) : ∃ (H : ℕ) (f : ℕ → ℝ), 0 < H ∧ Summable f ∧ ∀ i k, H * i ≤ k → k ≤ H * i + H → ∀ᶠ y in c.generic,
    ∀ ψ : β → PartialRankEmbedding y.Dom L, (∀ b, Twist c (ψ b)) → ∀ v : L.Place,
      corank (val v (c.σ.T k (H * i : ℕ)) ⊔ val v (univ.inf fun b => ψ b ((n • c.N (c.gap / 8) 1 1).K k))) ≤ f i := by
  classical
  have γ := c.gap_pos
  obtain ⟨T, lT, cT, o⟩ : ∃ T ⊆ c.σ.sitesᶜ, T.Countable ∧ ∀ z, On T (c.A z) := by
    obtain ⟨T, n, o⟩ := exists_on_of_continuous c.continuous
    exact ⟨_, Set.inter_subset_right, n.mono Set.inter_subset_left, fun z => On.inter (o z) (c.off z)⟩
  obtain ⟨g, cp, -⟩ := exists_copies (β × ℕ) c.σ.countable cT cT (by grind)
  obtain ⟨q, a, la, s, s'⟩ := exists_levels (rk_nonneg _) γ (c.gap_le_one_sub_rk 1) n
  set m := Fintype.card β
  have sq : IsSubbundlePair ⊥ (c.A 1) := ⟨Bdl.bot, c.bdl 1, bot_le⟩
  obtain ⟨h, small⟩ : ∃ h : ℕ, (1 + 2 * (rk (c.A 1) - rk (step ⊥ (c.A 1) (-h)))) ^ (m * q) < 2 :=
    ((((by fun_prop : Continuous fun X : L.Sub Unit => (1 + 2 * (rk (c.A 1) - rk X)) ^ (m * q)).tendsto _).comp <|
      (tendsto_step_atBot sq).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually_lt_const (by simp)).exists
  have r0 := sub_nonneg.2 (rk_mono (step_le sq (-h)))
  refine ⟨m * q * h + 1, _, by omega, (((s.mul_left (m : ℝ)).add (summable_geometric_of_lt_one (by positivity)
    ((div_lt_one two_pos).2 small))).mul_left (m * q * h + 1 : ℝ)).add ((s'.mul_right (n • c.N (c.gap / 8) 1 1).mass).mul_left (m : ℝ)),
    fun i k lo hi => ?_⟩
  choose G alg van le using fun b : β => words_vanish (cp.comp (Prod.mk_right_injective b)) (o 1) (r := c.gap / 8) (by positivity) (by linarith)
    (Nat.mul_le_mul_right i la) n k
  set D := n • c.N (c.gap / 8) 1 1
  filter_upwards [eventually_all.2 fun b => c.eventually_dom (alg b), c.eventually_dom (D.alg_K k),
    eventually_countable_forall.2 fun p => c.eventually_dom (c.alg_perm (g := g p) |>.2 (c.alg_code 1)),
    eventually_all.2 fun b => eventually_countable_forall.2 fun s : Finset ℕ =>
      c.eventually_dom (c.alg_of_const (const_sec c.σ k (s.inf fun l => perm (g (b, l)) (c.A 1))))] with y dG dK dA dS ψ tw v
  let B (b : β) : Finset (β × Fin (q * i)) := {b} ×ˢ univ
  have lead := leading (B := B) (j := q * i) (cp.comp (Function.injective_id.prodMap Fin.val_injective)) o (fun p => (tw p.1).letter 1)
    (fun b b' n => disjoint_product.2 (.inl (disjoint_singleton.2 n))) (by simp [B]) cT (a * i) i (w₀ := ((m * q * h + 1) * i : ℕ))
    h.cast_nonneg (by norm_cast; rw [Fintype.card_prod, Fintype.card_fin]; nlinarith) (Nat.cast_le.2 lo) v
  refine (corank_le_corank_add_excess₂ _ _).trans (add_le_add (lead.trans ?_) ?_)
  · have := binTail_le_one (p := rk (c.A 1) + c.gap / 4) (by linarith [rk_nonneg (c.A 1)]) (by linarith [c.gap_le_one_sub_rk 1]) (q * i) (a * i + i)
    rw [← sub_nonneg] at this
    rw [Fintype.card_prod, Fintype.card_fin, div_pow, ← pow_mul, mul_assoc m q i]
    refine mul_le_mul_of_nonneg_right (c := (m * q * h + 1 : ℝ)) ?_ ?_
    · rify at hi; push_cast; linarith
    · positivity
  grw [excess_sup_sup, excess_self₃, zero_add, Spec.excess_spec_le]
  refine (excess_mono₃ (c := univ.inf fun b => ψ b (G b)) ?_ le_rfl).trans ((exc_finsetInf_le_sum₂ ..).trans ?_)
  swap; · rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun b _ => ((ψ b).exc_apply_apply (dG b) dK).trans_le (van b)
  refine Finset.le_inf fun b _ => Finset.sup_le fun u hu => ?_
  let cut (s : Finset (β × Fin (q * i))) := (s ∩ B b).image fun p => p.2.1
  have sub s : cut s ⊆ range (q * i) := image_subset_iff.2 (by simp)
  have f p : Off c.σ (perm (g p) (c.A 1)) := Off.copy ⟨by simp, c.bdl 1, c.off 1⟩ (cp.fix p)
  refine le_trans ?_ ((ψ b).mono (by in_class) (dG b) (le b _ (sub u.1) _ (sub u.2) (((mem_level.1 hu).2 b).trans ?_)))
  · rw [(ψ b).map_inf (dS ..) (by in_class), (tw b).const (const_sec ..), (ψ b).map_pow (by in_class), (ψ b).map_finsetInf fun _ _ => dA _]
    refine inf_le_inf (sec_mono (by in_class) (by in_class) ?_) (pow_mono ?_) <;>
      refine Finset.le_inf (forall_mem_image.2 fun ⟨b', l⟩ h => inf_le_of_le (mem_inter.1 h).1 ?_) <;>
      obtain rfl : b' = b := mem_singleton.1 (mem_product.1 (mem_inter.1 h).2).1
    exacts [le_rfl, ((tw _).map_perm ..).ge]
  · rw [← image_union, ← union_inter_distrib_right, card_image_of_injOn]
    intro p h p' h' e
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, B, mem_product, mem_singleton] at h h'
    exact Prod.ext (h.2.1.trans h'.2.1.symm) (Fin.ext e)

theorem width_multiple (n : ℕ) (hε : 0 < ε) : ∃ k₀ : ℕ, ∀ᶠ y in c.generic, ∀ ψ : β → PartialRankEmbedding y.Dom L, (∀ b, Twist c (ψ b)) → ∀ (v : L.Place) k,
    corank (val v (c.σ.T k k₀) ⊔ val v (univ.inf fun b => ψ b ((n • c.N (c.gap / 8) 1 1).K k))) ≤ ε := by
  obtain ⟨H, f, H0, s, e⟩ := stage (c := c) β n
  generalize n • c.N (c.gap / 8) 1 1 = D at e ⊢
  obtain ⟨i₀, tail⟩ := Metric.cauchySeq_iff'.1 s.tendsto_sum_tsum_nat.cauchySeq ε hε
  simp only [← eventually_imp_distrib_left, ← eventually_countable_forall] at e
  refine ⟨H * i₀, ?_⟩
  filter_upwards [e, eventually_countable_forall.2 fun k => c.eventually_dom (D.alg_K k)] with y e d ψ tw v k
  refine (corank_le_sum (K := fun k => univ.inf fun b => ψ b (D.K k)) (fun h => ?_) (fun i k l l' => e i k l l' ψ tw v) i₀ k k
    (by nlinarith)).trans ?_
  · simp only [comap_finsetInf, ← PHom.map_comap _ _ (d _), D.comap_widen, le_rfl]
  · have := tail (i₀ + k) le_self_add
    rw [sum_range_add, dist_self_add_left] at this
    exact (le_abs_self _).trans this.le

theorem width_pure {D : c.Div} {S : Set Z} (k : IsCompact S) (p : D.PureOn S) (hε : 0 < ε) : ∃ k₀ : ℕ, ∀ᶠ y in c.generic,
    ∀ ψ : β → PartialRankEmbedding y.Dom L, (∀ b, Twist c (ψ b)) → ∀ (v : L.Place) k,
      corank (val v (c.σ.T k k₀) ⊔ val v (univ.inf fun b => ψ b (D.K k))) ≤ ε := by
  have γ := c.gap_pos
  have η : 0 < ε / (Fintype.card β + 1) := by positivity
  obtain ⟨U, n, cover⟩ := exists_cover k p (r := c.gap / 8) (by positivity) (by linarith) η
  obtain ⟨k₀, e⟩ := width_multiple (c := c) (β × U) n η
  generalize n • c.N (c.gap / 8) 1 1 = N at e cover
  refine ⟨k₀, ?_⟩
  filter_upwards [e, eventually_countable_forall.2 fun k => (c.eventually_dom (D.alg_K k)).and (c.eventually_dom (N.alg_K k))]
    with y e d ψ tw v k
  specialize e (fun p => (ψ p.1).comp ((c.tr p.2).restrict fun _ _ _ => y.alg) fun _ _ _ => y.dom_tr _)
    (fun p => ⟨fun h => show ψ _ (c.tr _ _) = _ by simp [h, (tw _).const h],
      fun g X => show ψ _ (c.tr _ _) = perm g (ψ _ (c.tr _ X)) by simp [(tw _).map_perm],
      fun z => show Letter c (ψ _ (c.tr _ _)) by simp [(tw _).letter]⟩) v k
  refine (corank_le_corank_add_excess₂ _ _).trans ((add_le_add e (d := ∑ _ : β, ε / (Fintype.card β + 1)) ?_).trans_eq (by simp; field_simp; ring))
  grw [excess_sup_sup, excess_self₃, zero_add, Spec.excess_spec_le, ← univ_product_univ, inf_product_left, exc_finsetInf_le_sum₂]
  refine sum_le_sum fun b _ => (cover k).trans_eq' ?_
  have t u (_ : u ∈ U) := y.dom_tr u (d k).2
  rw [← (ψ b).exc_apply_apply (Class.finsetInf _ t) (d k).1, (ψ b).map_finsetInf t, ← inf_attach]; rfl

theorem width {D : c.Div} {S : Set Z} (β β' : Type) [Finite β] [Finite β'] {ε} (k : IsCompact S) (p : D.PureOn S) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ᶠ y : c.Point in c.generic, ∀ (z : β → Z) (z' : β' → Z) (v : L.Place) (k : ℕ),
      corank (val v (c.σ.T k k₀) ⊔ val v ((inter fun i => c.tr (z i) (D.K k)) ⊓ inter fun i => y (c.tr (z' i) (D.K k)))) ≤ ε := by
  have := Fintype.ofFinite (β ⊕ β')
  refine (width_pure (β ⊕ β') k p hε).imp fun k₀ h => h.mono fun y h z z' v k => ?_
  convert h (Sum.elim (fun i => (c.tr (z i)).restrict fun _ _ _ => y.alg) fun i => (z' i • y).emb) ?_ v k using 4
  · ext; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_inter, mem_finsetInf, mem_univ, forall_const, Sum.forall]; rfl
  rintro (i | i)
  exacts [⟨by simp +contextual, by simp, fun u => ⟨u * z i, by simp⟩⟩,
    ⟨(z' i • y).map_const, (z' i • y).map_perm, fun u => ⟨u, .inr ⟨z' i • y, rfl⟩⟩⟩]

end GaussianFoundations.Fibres
