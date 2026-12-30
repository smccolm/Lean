-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.Main
import GaussianModel.Foundations.Categories.RescaledCodes.HiddenLimitDivisors
import GaussianModel.Foundations.Categories.RescaledCodes.FiniteOffsetTestObjects

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Bridge LimitCategory
variable {Z : Flow}

section
variable {C P : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {W : C}
  {X X' Y : Subobject W}

theorem dist_chart_ofSubobject {L : Lin} [Ranked L] (c : Chart L W) (X Y) : dist (c (auxiliaryTransform X)) (c (auxiliaryTransform Y)) = distance X Y := by
  simp only [dist_eq_rk, ← c.map_sup, ← c.map_inf, c.rk_eq, distance_eq]

theorem subbundle_eq_iff (x : IsSubbundle X) (y : IsSubbundle Y) : X = Y ↔ distance X Y = 0 := distance_dist X Y ▸
  ⟨fun e => e ▸ dist_self _, fun e => auxiliaryTransform.injective ((subbundle_iff.1 x).eq_of_dist (subbundle_iff.1 y) e)⟩

theorem distance_le_add (τ : Twists C P) (c : IsConstant W) (y : IsSubbundle Y) (x : IsSubbundle X) (x' : IsSubbundle X') (p) {Δ Δ' : ℝ} (h : 0 < Δ)
    (l : Δ ≤ Δ') : τ.distance p Δ Y X' ≤ τ.distance p Δ' Y X + distance X X' := by
  obtain ⟨L, _, δ, n, φ, e⟩ := exists_embeds_of_isConstant τ c
  have v := (Probe.posDiv_prime δ p).smul h
  rw [← e.distAt_eq p y x' h, ← e.distAt_eq p y x (h.trans_le l), ← e.dist_eq]
  exact (distAt_triangle v ..).trans (add_le_add (distAt_smul_mono _ _ (δ.div_nonneg p) h l) (distAt_le_dist v ..))

end

namespace Family
variable {F : Family Z} (G : F.RescaledLimit) {π : AnyPrimes Z} {τ : Twists F.C π.P}

variable (F) in
/-- Predicate for codes used in `Cat.Family.Homogeneous.limit`, `Cat.Family.IsAnyCode.exists_meshes`. -/
def Homogeneous : Prop := ∀ z z' u, distance (F.A (z * u)) (F.A (z' * u)) = distance (F.A z) (F.A z')

theorem Homogeneous.limit (h : F.Homogeneous) {u : ℕ → Z} {B : Z → Subobject (G.Λ.strict.obj F.copies)} (t : ∀ z, G.Λ.HasSubobjectLimit (fun n => F.A (z * u n)) (B z))
    (z z') : distance (B z) (B z') = distance (F.A z) (F.A z') :=
  tendsto_nhds_unique ((t z).tendsto_distance (t z')) (tendsto_const_nhds.congr fun _ => (h ..).symm)

namespace IsAnyCode
variable (h : F.IsAnyCode π τ)
include h

theorem subTo (z) : G.Λ.SubTo (fun n => F.A (z * Z.real (G.ξ n))) (G.A z) := ⟨fun _ => h.subbundle _, G.subbundle z, G.to_A z⟩

theorem spectator_strict_copies : Spectator (G.Λ.strict.obj F.copies) := ⟨G.constant, G.Λ.rank_strict fun _ => h.rank_one⟩

theorem rank_limit {u : ℕ → Z} {B : Subobject (G.Λ.strict.obj F.copies)} (t : G.Λ.HasSubobjectLimit (fun n => F.A (u n)) B) : rank (B : G.Λ.D) = rank (F.A 1 : F.C) :=
  tendsto_nhds_unique t.tendsto_rank (tendsto_const_nhds.congr fun _ => (h.rank_eq _).symm)

theorem continuous_limit : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (G.A z) (G.A z') < ε := fun _ e =>
  (h.continuous _ (half_pos e)).imp fun _ d => ⟨d.1, fun z z' l =>
    (le_of_tendsto' ((G.to_A z).tendsto_distance (G.to_A z')) fun _ => (d.2 _ _ (by simpa)).le).trans_lt (half_lt_self e)⟩

theorem height_limit : ∃ c, ∀ z, Statement.height (G.A z) ≤ c * Z.exp z := h.height_le.imp fun _ l z =>
  (G.to_A z).height_le (G.subbundle z) tendsto_const_nhds (.of_forall fun n => (div_le_iff₀ (G.ξ n).exp_pos).2 ((l _).trans_eq (by simp [mul_assoc])))

theorem congruent_limit {τ'} (t : G.Λ.TwistsTo (fun _ => τ) τ') {p u} {d ε : ℝ} (pos : 0 < d)
    (k : ∀ z, τ.distance p (d * Z.exp z * Z.pos (π.cls p)) (F.A (z * u)) (F.A z) ≤ ε) (z) :
    τ'.distance p (d * Z.exp z * Z.pos (π.cls p)) (G.A (z * u)) (G.A z) ≤ ε :=
  le_of_tendsto' (t.tendsto_distance (h.subTo G _) (h.subTo G z) p (mul_pos (mul_pos pos (Z.exp_pos z)) (π.pos_pos p))) fun n =>
    le_of_eq_of_le (congrArg₂ (fun Δ y => τ.distance p Δ (F.A y) _) (by simp; ring) (by simp only [mul_assoc, Z.real_comm])) (k (z * Z.real (G.ξ n)))

theorem exists_low : ∃ c > 0, ∀ t : ℕ → ℝ, Tendsto t (hyperfilter ℕ) atTop → ∀ z, ∃ B : Subobject (G.Λ.strict.obj F.copies),
    G.Λ.SubTo (fun n => F.A (z * Z.real (G.ξ n - t n))) B ∧ Statement.height B ≤ 0 ∧ ∀ z', c ≤ distance B (G.A z') := by
  obtain ⟨⟨C, high⟩, c, c0, low⟩ := And.intro h.height_le h.le_height
  refine ⟨c, c0, fun t far z => ?_⟩
  have small := (Real.tendsto_exp_atTop.comp far).const_div_atTop (C * Z.exp z)
  have le n : Statement.height (F.A (z * Z.real (G.ξ n - t n))) / (G.ξ n).exp ≤ C * Z.exp z / (t n).exp :=
    (div_le_iff₀ (G.ξ n).exp_pos).2 ((high _).trans_eq (by simp [Real.exp_sub]; ring))
  obtain ⟨B, b, lim, l⟩ := G.Λ.exists_to (F := F.copies.tame _) small (.of_forall le)
  refine ⟨B, ⟨fun _ => h.subbundle _, b, lim⟩, l, fun z' => ge_of_tendsto (lim.tendsto_distance (G.to_A z')) ?_⟩
  refine (small.eventually_lt_const (mul_pos c0 (Z.exp_pos z'))).mono fun n k => not_lt.1 fun near => ((le n).trans_lt k).not_ge ?_
  simpa [le_div_iff₀ (G.ξ n).exp_pos, mul_assoc] using low _ _ (h.subbundle _) near

theorem exists_meshes (hc : CompletionsExist) {d : ℝ → ℝ}
    (con : ∀ ε > 0, 0 < d ε ∧ ∀ᶠ p in cofinite, ∀ z, τ.distance p (d ε * Z.exp z * Z.pos (π.cls p)) (F.A (z * π.cls p)) (F.A z) ≤ ε) :
    ∃ a > 0, ∃ (V : (ℤ × ℕ) × Z → _) (H : Hidden V G.Λ fun _ => τ), ∀ s, let A z := H.K.chart s (h.spectator_strict_copies G) (auxiliaryTransform (G.A z))
      ∃ M : FiniteOffsetProbes {s} A, (∀ ε, M.depth ε = d ε * a) ∧ (F.Homogeneous → ∀ i z z', dist (M.Y i z) (M.Y i z') = dist (A z) (A z')) := by
  choose r r0 close using fun m : ℕ => h.continuous _ (Nat.one_div_pos_of_nat (n := m))
  obtain ⟨a, a0, N, t, V, scattered, bounded, far, total, cell⟩ := exists_scattered π r0
  obtain ⟨H⟩ := scattered.exists_hidden G.Λ (fun _ => τ) hc
  obtain ⟨c, c0, low⟩ := h.exists_low G
  choose B lim low apart using fun i => low _ (far i)
  have pos {ε} (e : 0 < ε) := mul_pos (con ε e).1 a0
  refine ⟨a, a0, V, H, fun s => ⟨⟨(d · * a), pos, N, bounded, H.U, H.nonneg, H.inf,
    fun i => tendsto_nhds_unique (tendsto_finsetSum _ fun _ _ => H.tendsto _) (by simp only [total, tendsto_const_nhds]),
    fun i z => H.K.chart s (h.spectator_strict_copies G) (auxiliaryTransform (B i z)), fun i z => neutral_iff_le.2 ⟨H.K.chart_mem_bdl .., ?_⟩, fun _ _ => H.K.on_chart .., fun i z z' => ?_,
    ⟨c, c0, fun i z z' => by rw [dist_comm, dist_chart_ofSubobject]; exact apart ..⟩, fun {ε q} e l z => ?_⟩, fun _ => rfl, fun k i z z' => ?_⟩⟩
  · rw [H.K.ht_chart _ _ (subbundle_iff.1 (lim i z).subbundle), size_ofSubobject]; exact low i z
  · simp only [Chart.rk_eq, size_ofSubobject, h.rank_limit G (lim i z).lim, h.rank_limit G (G.to_A z')]
  · refine H.distAt_le _ _ (h.subTo G z) (lim ..) (mul_pos (pos e) (Z.exp_pos z)) l ((scattered.eventually (con ε e).2 q).mono fun n good p l => ?_)
    have := (con ε e).1; have := Z.exp_pos z
    have good := good p l (z * Z.real (G.ξ n) / π.cls p)
    rw [div_mul_cancel] at good
    refine (distance_le_add τ F.constant (h.subbundle _) (h.subbundle _) (h.subbundle _) p (by positivity) ?_).trans (add_le_add good (close _ _ _ ?_).le)
    · have := mul_le_mul_of_nonneg_left (cell q n p l).1 (show 0 ≤ d ε * Z.exp z * (G.ξ n).exp by positivity)
      simp only [div_eq_mul_inv, Z.exp_mul, Z.exp_inv, Z.exp_real] at this ⊢; linarith
    · refine lt_of_eq_of_lt ?_ (cell q n p l).2
      rw [← dist_mul_right _ q.2 (Z.real (G.ξ n - t q.1 n)), mul_assoc _ (Z.real _), ← Z.real_add, add_sub_cancel, div_eq_mul_inv, mul_assoc, mul_assoc,
        dist_mul_left, Z.real_comm]
  · simp only [dist_chart_ofSubobject, k.limit G (lim i · |>.lim), k.limit G G.to_A]

theorem linear {L : Lin} [World L] (K : Completion G.Λ.D L) {s w} (M : FiniteOffsetProbes {s} fun z => K.chart s w (auxiliaryTransform (G.A z))) :
    RiemannRochFamily.Family.Linear ⟨L, fun z => K.chart s w (auxiliaryTransform (G.A z))⟩ := by
  refine M.linear (Set.countable_singleton s) (fun _ => K.on_chart ..) (fun _ => K.chart_mem_bdl ..) (Metric.uniformContinuous_iff.2 ?_) ?_
  · simpa only [dist_chart_ofSubobject] using h.continuous_limit G
  · exact (h.height_limit G).imp fun _ l z => by rw [K.ht_chart _ _ (subbundle_iff.1 (G.subbundle z)), size_ofSubobject]; exact l z

end IsAnyCode
end Family
end GaussianFoundations.Cat
