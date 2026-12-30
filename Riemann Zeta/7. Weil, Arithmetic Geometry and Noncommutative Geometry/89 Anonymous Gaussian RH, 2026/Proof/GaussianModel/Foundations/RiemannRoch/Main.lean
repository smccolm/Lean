-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.SheafSections
import GaussianModel.Foundations.RiemannRoch.Stage.Main
import GaussianModel.Foundations.Limit.Main

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Lin.Sub Filter Topology

namespace Stage
variable {L L' : Lin} [World L] [World L'] {c ε : ℝ} {m : ℕ} (P : Stage L c ε m) {φ : Ext L L'} (k : φ.Conservative)

include k in
theorem hull_le_map {a : ℝ} (p : 0 ≤ a) (R : L.Sub Unit) : hull a R ≤ hull a (φ R) := RiemannRochFamily.le_hull fun K h => by
  linarith [k.hull (R := R) (m := Nat.card Unit - hull a R) p (fun X h => by linarith [hull_le (R := R) p h]) K h]

/-- Construction for riemann roch used in `RiemannRochFamily.Stage.map_E`, `RiemannRochFamily.Stage.Resolves.map`. -/
def map : Stage L' c ε m where
  __ := P
  R := φ P.R
  isBundle_R := φ.bdl_iff.2 P.isBundle_R
  on_R := φ.on_iff.2 P.on_R
  slopes_R := by simpa using (k.slopesLe_iff (isSubbundlePair_top P.isBundle_R)).2 P.slopes_R
  I i := φ (P.I i)
  isBundle_I i := φ.bdl_iff.2 (P.isBundle_I i)
  on_I i := φ.on_iff.2 (P.on_I i)
  slopes_I i := by simpa using (k.slopesLe_iff (isSubbundlePair_top (P.isBundle_I i))).2 (P.slopes_I i)
  ht_I i := (φ.ht_eq (P.isBundle_I i)).le.trans (P.ht_I i)
  alike i j := (P.alike i j).imp fun g h => ⟨h.1, by rw [← φ.map_perm, h.2]⟩
  block d l := by
    have q := isSubbundlePair_bot (Bdl.finsetInf (s := d) fun i _ => P.isBundle_I i)
    have e := slopes_eq (φ.isSubbundlePair_map q) (integrable_slopes q) fun w => (k.h0_eq q w).trans (h0_eq_integral q w)
    have r := slopes_Ici (φ.isSubbundlePair_map q) (c * (ε - d.card * P.D))
    simp only [e, slopes_Ici q] at r
    simp only [Lax.map_bot, rk_bot, sub_zero, Hom.map_finsetInf] at r
    exact r ▸ P.block d l
  K₀ := φ P.K₀
  neutral_K₀ := φ.neutral_iff.2 P.neutral_K₀
  on_K₀ := φ.on_iff.2 P.on_K₀
  rk_K₀ := by simpa using P.rk_K₀
  mul_excess_K0_le := by simpa using P.mul_excess_K0_le
  K i := φ (P.K i)
  neutral_K i := φ.neutral_iff.2 (P.neutral_K i)
  on_K i := φ.on_iff.2 (P.on_K i)
  K₀_le i := φ.mono (P.K₀_le i)
  K_ne_top i := by rw [← φ.map_top, Ne, Emb.eq_iff]; exact P.K_ne_top i
  rk_K i := by simpa using P.rk_K i
  exc_K i := by rw [← Hom.map_sup, Emb.excess_hom_eq]; exact P.exc_K i
  le_hull := P.le_hull.trans (hull_le_map k P.price_pos.le _)
  le_hull_I i := by simpa using (P.le_hull_I i).trans (hull_le_map k P.price_pos.le _)

theorem map_E : (P.map k).E = φ P.E := (φ.map_finsetInf ..).symm

theorem Resolves.map {P : Stage L c ε m} {A} (h : P.Resolves A) (a : Bdl A) : (P.map k).Resolves (φ A) := fun g o => by
  simp only [← φ.map_perm, φ.on_iff] at o ⊢
  obtain ⟨B, X, b, on, d, l, n, r, e⟩ := h g o
  refine ⟨φ B, φ X, φ.bdl_iff.2 b, fun S h => φ.on_iff.2 (on S h), by simpa, by rwa [φ.ht_eq b, φ.ht_eq a], by simpa, ?_, ?_⟩
  · simpa [Stage.map] using r
  · simpa only [Stage.map, ← Hom.map_sup, Emb.excess_hom_eq] using e

theorem E_lt_top (l : ε ≤ 1) : P.E < ⊤ := by
  have D := P.D_pos
  have s : 0 ≤ P.s := le_trans (by positivity) P.le_s
  refine (Finset.inf_le (Finset.left_mem_Ico.2 ?_)).trans_lt (P.K_ne_top _).lt_top
  rw [count, count, sub_zero, sub_neg_eq_add, ← Nat.add_one_le_iff, ← Nat.floor_add_one (by positivity), add_div]
  gcongr; exact (one_le_div D).2 (P.D_le.trans l)

end Stage

theorem Tower.exists_resolved (Ω : Tower) {Z : Flow} {G : Family Z} (h : G.Linear) (φ : ∀ n, Ext G.L (Ω.L n)) {ξ : ℕ → ℝ} (e : ∀ n, Ω.c n = (ξ n).exp)
    {z : ℕ → Z} (dense : DenseRange z) (resolves : ∀ n, ∀ i < n, (Ω.P n).Resolves (φ n (G.A (z i * Z.real (ξ n))))) :
    ∃ A : Z → Ω.L'.Sub Unit, (∀ z, Ω.Λ.To (fun n => φ n (G.A (z * Z.real (ξ n)))) (A z)) ∧ ∃ g, ∀ z, Ω.Resolved (perm g (A z)) := by
  obtain ⟨C, height⟩ := h.ht_le
  have height z n : ht (φ n (G.A (z * Z.real (ξ n)))) / Ω.c n ≤ C * Z.exp z := by
    rw [(φ n).ht_eq (h.bdl _), e, div_le_iff₀ (Real.exp_pos _)]; simpa [mul_assoc] using height (z * Z.real (ξ n))
  choose A t using fun z => Ω.Λ.exists_lim (X := fun n => φ n (G.A (z * Z.real (ξ n))))
    (.of_ht_le (.of_forall fun n => ⟨(φ n).bdl_iff.2 (h.bdl _), height z n⟩))
  have cont : Continuous A := Metric.continuous_iff.2 fun x ε p => (Metric.uniformContinuous_iff.1 h.uniformContinuous _ (half_pos p)).imp
    fun δ ⟨q, l⟩ => ⟨q, fun y d => (le_of_tendsto' ((t y).tendsto_dist (t x)) fun n => by
      rw [Emb.dist_eq]; exact (l (by rwa [dist_mul_right])).le).trans_lt (half_lt_self p)⟩
  obtain ⟨T, c, o, -⟩ := h.growth
  obtain ⟨g, d⟩ := Site.exists_disjoint c Ω.countable
  exact ⟨A, t, g, fun x => dense.induction_on x ((Tower.closed_resolved (Ω := Ω) _).preimage ((perm g).continuous.comp cont)) fun i =>
    Tower.resolved_member (t (z i)) (fun n => On.compl (On.image ((φ n).on_iff.2 (o _)) g) d) (height _) <|
      (tendsto_index.eventually_gt_atTop i).mono (resolves · i)⟩

instance : RiemannRoch := by
  refine ⟨fun {Z} F h => ?_⟩
  classical
  obtain ⟨G, derived, swaps, h, stage⟩ := exists_stages h
  obtain ⟨z, dense⟩ := TopologicalSpace.exists_dense_seq Z
  choose ξ P resolves using fun n => stage _ (tolerance_pos₂ n) n ((Finset.range n).image z)
  choose L world φ S swaps' k count _ _ f using fun n => exists_factor ((P n).E_lt_top (tolerance_le₂ n))
    (Neutral.finsetInf fun i _ => (P n).neutral_K i) Neutral.top
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) L (fun n => (ξ n).exp) Nat.hyperfilter_le_atTop fun _ => Real.exp_pos _
  have sub n := Set.subset_iUnion (fun n => (P n).sites ∪ S n) n
  let Ω : Tower := ⟨L, L', _, Λ, fun n => (P n).map (k n), ⋃ n, (P n).sites ∪ S n, Set.countable_iUnion fun n => (P n).countable.union (count n),
    fun n _ m => sub n (.inl m), fun n => by
      have f := (f n).some
      rw [Lax.map_top, ← (P n).map_E (k n)] at f
      exact { f with
        down_off := fun o => f.down_off (On.mono o fun _ m m' => m (sub n (.inr m')))
        down_perm := fun X e => f.down_perm X fun s m => e s (sub n (.inr m)) }⟩
  obtain ⟨A, t, g, r⟩ := Ω.exists_resolved h φ (ξ := ξ) (fun _ => rfl) dense fun n i l =>
    (resolves n _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l))).map (k n) (h.bdl _)
  exact ⟨⟨L', A⟩, fun n => ⟨L n, fun z => φ n (G.A z)⟩, ξ, Λ, fun n => .extension G _ (φ n) derived (k n) fun _ => rfl, t,
    fun s => Λ.exactSwaps fun n => swaps' n (swaps s), ⟨Tower.toSections (Ω := Ω) fun x => ⟨g, r x⟩⟩⟩

end GaussianFoundations.RiemannRochFamily
