import GaussianModel.Foundations.Categories.Completion.MetricCompletion
import GaussianModel.Foundations.Categories.Completion.SectionIndependence

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Lin.Sub RiemannRochFamily

theorem Completion.Saturated.exists_stage {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C]
    {L : Lin} [World L] {K : Completion C L} (sat : K.Saturated) {c ε : ℝ} {m : ℕ} (c0 : 0 < c) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (P : Stage L c (ε / 4) (m + 1)) :
    ∃ Q : Stage L c ε m, (∀ i, K.uses {a | a.1 ∈ Q.sites} (Q.K i)) ∧ ∀ A, P.Resolves A → Q.Resolves A := by
  have u := P.u_pos; have D := P.D_pos; have := P.price_pos
  have le : ε / 4 ≤ ε := by linarith
  have s : 2 ≤ P.s := le_trans (by push_cast; linarith [m.cast_nonneg (α := ℝ)]) P.le_s
  have MD := s.trans ((div_le_iff₀ D).1 P.le_M)
  have M : 2 ≤ P.M := by nlinarith [P.D_le]
  have half {X Y : L.Sub Unit} (l : P.M ^ (m + 1) * P.price * exc X Y ≤ P.u) : P.M ^ m * P.price * exc X Y ≤ P.u / 2 := by
    have := exc_nonneg X Y
    grw [← l, pow_succ, ← mul_le_mul_of_nonneg_left M (by positivity : 0 ≤ P.M ^ m)]; linarith
  have corank i : P.u * P.D / 4 ≤ 1 - rk (P.K i) := by
    have a := (P.le_hull_I i).trans (hull_le this.le (P.neutral_K i))
    have b := P.exc_K i
    have z := exc_nonneg (P.K i) (P.R ⊔ P.I i)
    grw [← le_self_pow₀ (one_le_two.trans M) m.succ_ne_zero] at b
    rw [Nat.card_unique, Nat.cast_one] at a
    linear_combination a + P.D / 2 * b + P.price * exc (P.K i) (P.R ⊔ P.I i) / 2 * MD + P.u * P.D / 4 * ε1
  obtain ⟨δ, pos, δ₁, δ₂, δ₃, δ₄⟩ : ∃ δ > (0 : ℝ), δ ≤ P.u * ε * (3 / 4) ∧ δ ≤ P.u * P.D * ε / P.s * (3 / 4) ∧ δ ≤ P.u * P.D / 8 ∧
      δ ≤ P.u / 4 / (P.M ^ m * P.price) := Eventually.exists_gt (by repeat' first | refine .and ?_ ?_ | exact eventually_le_nhds (by positivity))
  rw [le_div_iff₀' (by positivity)] at δ₄
  obtain ⟨l₀, K₀, has₀, n₀, d₀⟩ := sat P.neutral_K₀ δ pos
  choose l K₁ has n d using fun i => sat (P.neutral_K i) δ pos
  obtain ⟨S, count, sub, s₀, s₁⟩ := Site.exists_large <| (Site.eventually_subset P.countable).and <|
    (Site.eventually_subset (Bridge.Colimit.countable_sites l₀)).and <|
      eventually_countable_forall.2 fun i => Site.eventually_subset (Bridge.Colimit.countable_sites (l i))
  have near i : exc (K₀ ⊔ K₁ i) (P.K i) < 2 * δ := by
    grw [excess_sup_le₂, excess_mono₃ (le_refl K₀) (P.K₀_le i), excess_le_dist₂, excess_le_dist₂]; linarith only [d₀, d i]
  refine ⟨{ P with
    sites := S, countable := count, K₀, K i := K₀ ⊔ K₁ i, neutral_K₀ := n₀, neutral_K i := Neutral.sup n₀ (n i), K₀_le _ := le_sup_left
    le_s := le_trans (by simp) P.le_s, D_le := P.D_le.trans le, base_subset := P.base_subset.trans sub, point_subset i := (P.point_subset i).trans sub
    block d l := le_trans (mul_le_mul_of_nonneg_left (rk_mono (step_anti (isSubbundlePair_bot (Bdl.finsetInf fun i _ => P.isBundle_I i)) (by gcongr))) (by positivity))
      ((P.block d l).trans le)
    on_K₀ := On.mono (K.on_sites has₀) s₀
    on_K i := Class.sup _ (On.mono (K.on_sites has₀) s₀) (On.mono (K.on_sites (has i)) (s₁ i))
    rk_K₀ := by linarith only [P.rk_K₀, (abs_le.1 (abs_rk_sub_le K₀ P.K₀)).1, d₀, δ₁]
    mul_excess_K0_le := by grw [excess_triangle₄ K₀ P.K₀, excess_le_dist₂ K₀, d₀.le]; linarith only [half P.mul_excess_K0_le, δ₄, u]
    K_ne_top i e := by have := near i; simp [e, exc] at this; linarith only [this, corank i, δ₃]
    rk_K i := by grw [← le_sup_right (a := K₀)]; linear_combination P.rk_K i + (abs_le.1 (abs_rk_sub_le (K₁ i) (P.K i))).1 + (d i).le + δ₂
    exc_K i := by grw [excess_triangle₄ _ (P.K i), (near i).le]; linarith only [half (P.exc_K i), δ₄]
    le_hull := le_trans (by gcongr) P.le_hull
    le_hull_I i := le_trans (by gcongr) (P.le_hull_I i) },
    fun i => Class.sup _ ⟨_, has₀, fun a m => s₀ ⟨a, m, rfl⟩⟩ ⟨_, has i, fun a m => s₁ i ⟨a, m, rfl⟩⟩, fun A h g o => ?_⟩
  obtain ⟨B, X, b, on, d, l, n, r, e⟩ := h g (On.mono o (Set.compl_subset_compl.2 sub))
  exact ⟨B, X, b, on, d.trans le, l, n, r.trans (by gcongr), (half e).trans (half_le_self u.le)⟩

theorem completionsAreSolved : CompletionsAreSolved := by
  intro Z F L _ K s spec sat linear robust
  classical
  obtain ⟨B, obeys⟩ := linear.obeys
  obtain ⟨z, dense⟩ := TopologicalSpace.exists_dense_seq Z
  choose ξ P₀ resolves using fun n => exists_stage_resolves_of_robust obeys robust (div_pos (tolerance_pos₂ n) four_pos) (n + 1) ((Finset.range n).image z)
  choose P fin keeps using fun n => sat.exists_stage (ξ n).exp_pos (tolerance_pos₂ n) (tolerance_le₂ n) (P₀ n)
  obtain ⟨S₀, count₀, infinite, -⟩ := GaussianFoundations.Limit.exists_infinite Set.countable_empty
  obtain ⟨S, count, large, sub⟩ := Site.exists_large <| (Site.eventually_subset count₀).and <|
    eventually_countable_forall.2 fun n => Site.eventually_subset (P n).countable
  have word n : K.uses {a | a.1 ∈ (P n).sites} (P n).E := Class.finsetInf _ fun i _ => fin n i
  choose l has mem using word
  choose f down using fun n => K.exists_factor (has n) (Neutral.finsetInf fun i _ => (P n).neutral_K i) ((P n).E_lt_top (tolerance_le₂ n))
    (infinite.mono large) count fun a m => sub n (mem n a m)
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) Nat.hyperfilter_le_atTop fun _ => Real.exp_pos _
  let Ω : Tower := ⟨fun _ => L, L', _, Λ, P, S, count, sub, f⟩
  obtain ⟨A, t, g, r⟩ := Ω.exists_resolved linear (fun _ => .id L) (ξ := ξ) (fun _ => rfl) dense fun n i l =>
    keeps n _ (resolves n _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l)))
  obtain ⟨k, new⟩ := Site.exists_disjoint (Set.countable_singleton s) count
  obtain ⟨w, thin⟩ := Completion.exists_thin (Ω := Ω) (fun _ => K) (fun _ => sat) (fun n i => (fin n i).imp fun _ => And.left) down
  exact ⟨{
    spec, ξ, L', Λ, site := k s, A z := perm k (A z)
    to_A z := (Λ.to_perm k (t z)).congr (.of_forall fun _ => K.perm_chart ..)
    σ := Tower.toSections (Ω := Ω) fun x => ⟨g * k⁻¹, by rw [perm_mul]; exact (perm_inv_perm k (A x)).symm ▸ r x⟩
    off := Set.disjoint_right.1 new ⟨s, rfl, rfl⟩
    thin := ⟨w, fun k G _ => thin k G⟩ }⟩

end GaussianFoundations.Cat
