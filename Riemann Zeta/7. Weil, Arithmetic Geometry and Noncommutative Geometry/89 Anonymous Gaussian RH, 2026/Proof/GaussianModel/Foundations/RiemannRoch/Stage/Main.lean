import GaussianModel.Foundations.RiemannRoch.Stage.MultiplicityStabilisation

namespace GaussianFoundations.RiemannRochFamily

theorem exists_stage {L : Lin} [World L] {R I : L.Sub Unit} {η ε Q c s D u Λ M N P : ℝ} {m : ℕ} (η0 : 0 < η) (η8 : η ≤ 1 / 8) (ηε : 8 * η * s ≤ ε)
    (Q0 : 0 < Q) (c0 : 0 < c) (u0 : 0 < u) (Λ0 : 0 < Λ) (hs : m + 1 ≤ s) (M1 : 1 ≤ M) (MQ : Q * s ≤ M) (MD : s / D ≤ M)
    (hN : N = (η + 1 + Q) / η) (hP : P = 16 * s * M * (M ^ m * (N * Λ))) (b : Bdl R) (sR : SlopesLe 0 R ⊤ (c * s)) (i : Indep R I)
    (h : Block η Q (c * s) (c * D) I) (low : hull Λ R = u * s) (high : hull (N * P) (R ⊔ I) ≤ (1 + η) * (u * D)) :
    ∃ p : Stage L c ε m, ∀ A Y g, Trims η A Y → Indep (R ⊔ I) (perm g Y) →
      hull (N * P) (R ⊔ I ⊔ perm g Y) ≤ (1 - rk A) * ((1 + η) * (u * D)) → p.Resolves A := by
  have s1 : 1 ≤ s := le_trans (by simp) hs
  have N1 : 1 ≤ N := hN ▸ (one_le_div η0).2 (by linarith)
  have D0 : 0 < D := pos_of_mul_pos_right h.pos c0.le
  have Ds : D ≤ η * s := le_of_mul_le_mul_left (by linarith [h.le]) c0
  have P0 : 0 < P := hP ▸ by positivity
  have NP : 0 ≤ N * P := by positivity
  have ηε' : 8 * η ≤ ε := (le_mul_of_one_le_right (by positivity) s1).trans ηε
  have cut a (p : 0 ≤ a) : D / s * hull a R ≤ (1 + 5 * η) * hull (N * a) (R ⊔ I) := by
    rw [hN, ← mul_div_mul_left D s c0.ne']; exact h.le_hull η0 (by linarith) Q0 (by positivity) b sR i p
  have lowestRankIdeal : u * D * (1 - 5 * η) ≤ hull (N * Λ) (R ⊔ I) := by
    refine le_of_mul_le_mul_left (le_trans ?_ (cut Λ Λ0.le)) (by positivity)
    rw [low]; field_simp; linarith [sq_nonneg η]
  have highR : hull P R < (1 + 8 * η) * (u * s) := by
    refine lt_of_mul_lt_mul_left ((cut P P0.le).trans_lt ?_) (by positivity)
    grw [high]; field_simp; nlinarith only [η0, η8]
  have tiny {X Y : L.Sub Unit} (l : P * exc X Y ≤ 4 * (u * s)) : 4 * M * (M ^ m * (N * Λ) * exc X Y) ≤ u :=
    le_of_mul_le_mul_left (by rw [hP] at l; linarith only [l]) (by positivity : 0 < s)
  have small {X Y : L.Sub Unit} (l : P * exc X Y ≤ 4 * (u * s)) : M ^ m * (N * Λ) * exc X Y ≤ u :=
    (le_mul_of_one_le_left (mul_nonneg (by positivity) (exc_nonneg ..)) (by linarith)).trans (tiny l)
  have drop {X Y : L.Sub Unit} (l : N * P * exc X Y ≤ (1 + 2 * η) * (u * D)) : P * exc X Y ≤ 2 * (u * s) := by
    have := exc_nonneg X Y
    grw [← N1, Ds, η8, η8] at l; linarith only [l, show 0 < u * s by positivity]
  obtain ⟨S, T, hS, hT, d, oR, oI⟩ := i.exists_countable
  obtain ⟨g, copies, -⟩ := exists_copies ℕ hS hT hS d
  have same {a} (p : 0 ≤ a) j := hull_sup_perm p i (copies.indep_shared oR oI j)
  obtain ⟨K₀, n₀, r₀, e₀⟩ := exists_minimiser P0.le highR
  choose K n r e using fun j => exists_minimiser (H := (1 + 2 * η) * (u * D)) NP (((same NP j).trans_le high).trans_lt (by gcongr; linarith))
  simp only [Nat.card_unique, Nat.cast_one] at r₀ r
  grw [η8] at e₀
  replace e j : P * exc (K₀ ⊔ K j) (R ⊔ perm (g j) I) ≤ 4 * (u * s) := by
    grw [excess_sup_le₂, excess_mono₃ (le_refl K₀) le_sup_left]; linarith only [e₀, drop (e j)]
  obtain ⟨U, hU, SU, TU, o₀, o⟩ := Site.exists_large <| (Site.eventually_subset hS).and <|
    (eventually_countable_forall.2 fun j => Site.eventually_subset (hT.image (g j))).and <|
      (eventually_on K₀).and <| eventually_countable_forall.2 fun j => eventually_on (K₀ ⊔ K j)
  refine ⟨{
    s, D, M, u, R, K₀, price := N * Λ, sites := U, base := S, point j := g j '' T, I j := perm (g j) I, K j := K₀ ⊔ K j
    le_s := hs, D_pos := D0, le_M := MD, u_pos := u0, countable := hU, base_subset := SU, point_subset := TU, disjoint := copies.shared
    pairwise := copies.pairwise, isBundle_R := b, on_R := oR, slopes_R := sR, isBundle_I j := (subbundle_perm_iff _).2 h.bdl, on_I j := On.image oI _
    neutral_K₀ := n₀, on_K₀ := o₀, neutral_K j := Neutral.sup n₀ (n j), on_K := o, K₀_le _ := le_sup_left, exc_K j := small (e j)
    D_le := by linarith
    price_pos := by positivity
    slopes_I j := by simpa using (h.slopes.perm (isSubbundlePair_top h.bdl) (g j)).mono (b := c * M) (by linear_combination c * MQ)
    ht_I j := by linarith only [ht_perm (g j) h.bdl, h.ht_le]
    alike j k := ⟨g k * (g j)⁻¹, by simp [Set.image_image], by simp [perm_mul]⟩
    block d l := by
      have := h.rk_step_le η0 (by linarith) (by positivity) (copies.indep oI oI) (d := d) (by linear_combination c * l)
      have ηs : 0 < η * s := by positivity
      grw [step_anti (isSubbundlePair_bot (Bdl.finsetInf fun j _ => (subbundle_perm_iff (g j)).2 h.bdl))
        (show η * (c * s) - d.card * (c * D) ≤ c * (ε - d.card * D) by linear_combination c * (ηε + 7 * ηs.le)), this]
      linarith
    rk_K₀ := by linear_combination r₀ + u * ηε
    mul_excess_K0_le := small (e₀.trans (by gcongr; norm_num))
    K_ne_top j top := by
      have l := hull_le (R := R ⊔ perm (g j) I) (a := N * Λ) (by positivity) Neutral.top
      have t := tiny (e j)
      rw [same (by positivity), rk_top, sub_self, zero_add] at l
      have := exc_nonneg ⊤ (R ⊔ perm (g j) I)
      grw [top, ← one_le_pow₀ M1, one_mul, ← l, ← lowestRankIdeal, η8] at t
      linarith only [t, u0, mul_le_mul_of_nonneg_left (s1.trans ((div_le_iff₀ D0).1 MD)) u0.le]
    rk_K j := by
      grw [← le_sup_right (a := K₀), r, ← ηε]; field_simp; linarith
    le_hull := by
      grw [← hull_mono Λ0.le (le_mul_of_one_le_left Λ0.le N1) le_rfl, low]; gcongr; linarith
    le_hull_I j := by grw [same (by positivity), ← lowestRankIdeal]; gcongr; linarith }, fun A Y f y iY l k (ok : On Uᶜ _) => ?_⟩
  have oY {S} (o : On S (perm k A)) := on_perm.2 (y.sites (on_perm.1 o))
  have fix : perm (g 0) (R ⊔ I) = R ⊔ perm (g 0) I := by rw [Hom.map_sup, On.fixed oR (copies.fix 0)]
  have move : perm (k * f⁻¹ * (g 0)⁻¹) (perm (g 0) (perm f Y)) = perm k Y := by simp [perm_mul]
  rw [← hull_perm NP (g 0), Hom.map_sup, ← hull_sup_perm NP (iY.perm (g 0)) (g := k * f⁻¹ * (g 0)⁻¹) (by
    rw [fix, move]; exact ⟨U, (On _).sup (On.mono oR SU) (On.mono (On.image oI _) (TU 0)), oY ok⟩), fix, move] at l
  obtain ⟨X, n, r, e⟩ := exists_minimiser (H := (1 - rk A + 2 * η) * (u * D)) NP
    (l.trans_lt (by rw [← mul_assoc]; gcongr; nlinarith only [η0, rk_nonneg A]))
  rw [Nat.card_unique, Nat.cast_one] at r
  refine ⟨perm k Y, X, (subbundle_perm_iff _).2 y.bdl, fun _ => oY, ?_, (ht_perm k y.bdl).trans_le y.ht_le, n, ?_, small (le_trans (drop ?_) ?_)⟩
  · rw [Emb.dist_eq, dist_comm, dist_of_le y.le]; linarith [y.rk_le]
  · dsimp only; linear_combination r + u * D * (ηε' + 6 * η0.le)
  · exact e.trans (by gcongr; simp)
  · gcongr; norm_num

theorem exists_stage_resolves_of_robust {Z : Flow} {G : Family Z} {B} (h : G.Obeys B) (robust : G.HasRobustPositions) {ε : ℝ} (ε0 : 0 < ε) (m : ℕ) (l : Finset Z) :
    ∃ (ξ : ℝ) (P : Stage G.L ξ.exp ε m), ∀ z ∈ l, P.Resolves (G.A (z * Z.real ξ)) := by
  obtain ⟨η, η0, η8, ηε⟩ : ∃ η > (0 : ℝ), η ≤ 1 / 8 ∧ 8 * η * Real.exp m < ε :=
    ((eventually_le_nhds (by norm_num)).and <| ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨Q, Q0, M₀, sharp⟩ := exists_sharp h robust η0 (fun j => l.toList.getD j 1 * Z.real (-m)) l.toList.length
  obtain ⟨M, M1, MQ, MD⟩ : ∃ M, 1 ≤ M ∧ Q * Real.exp m ≤ M ∧ M₀ ≤ M := ⟨max 1 (max (Q * Real.exp m) M₀), by simp⟩
  obtain ⟨N, N0, hN⟩ : ∃ N > 0, N = (η + 1 + Q) / η := ⟨_, by positivity, rfl⟩
  obtain ⟨ξ, Λ, D, R, I, Λ0, b, sR, i, block, ratio, H0, high, list⟩ := sharp (N * (16 * Real.exp m * M * (M ^ m * N))) (by positivity)
  obtain ⟨ξ, rfl⟩ : ∃ x, ξ = x + m := ⟨ξ - m, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ x, D = ξ.exp * x := ⟨D / ξ.exp, by field_simp⟩
  obtain ⟨u, u0, low⟩ : ∃ u > 0, hull Λ R = u * Real.exp m := ⟨hull Λ R / Real.exp m, by positivity, by field_simp⟩
  rw [Real.exp_add] at sR block ratio high list
  rw [mul_div_mul_left _ _ ξ.exp_ne_zero] at ratio high list
  rw [low, show D / Real.exp m * (u * Real.exp m) = u * D by field_simp, mul_assoc N] at high list
  obtain ⟨P, resolves⟩ := exists_stage (m := m) η0 η8 ηε.le Q0 ξ.exp_pos u0 Λ0 (Real.add_one_le_exp _) M1 MQ (ratio.trans MD) hN (by ring)
    b sR i block low high
  refine ⟨ξ, P, fun z mem => ?_⟩
  obtain ⟨j, lt, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 mem)
  obtain ⟨Y, g, y, i, le⟩ := list j lt
  rw [List.getD_eq_getElem _ _ lt, e, mul_assoc, ← Z.real_add, neg_add_cancel_comm_assoc] at y
  exact resolves _ Y g y i (by rwa [h.rk_eq])

theorem exists_stages [HasLimits] {Z : Flow} {F : Family Z} (h : F.Linear) :
    ∃ G, F.Derived G ∧ ((Neutral : Class F.L).HasSwaps → (Neutral : Class G.L).HasSwaps) ∧ G.Linear ∧
    ∀ ε > 0, ∀ (m : ℕ) (l : Finset Z), ∃ (ξ : ℝ) (P : Stage G.L ξ.exp ε m), ∀ z ∈ l, P.Resolves (G.A (z * Z.real ξ)) := by
  obtain ⟨B, h⟩ := h.obeys
  obtain ⟨G, d, swaps, h, robust⟩ := exists_derived_robust h
  exact ⟨G, d, swaps, h.linear, fun _ => exists_stage_resolves_of_robust h robust⟩

end GaussianFoundations.RiemannRochFamily
