-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Statement

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Filter Topology
variable {Z : Flow}

/-- Structure for robust positions with fields `S`, `a_pos`, `ω_pos`, `countable`. See `RiemannRochFamily.Family.Obeys.C_pos`. -/
structure Bounds where
  /-- Parameters of `Bounds` shared by the fields that follow. -/
  (r C a : ℝ)
  /-- Parameters of `Bounds` shared by the fields that follow. -/
  (ω Γ : ℝ → ℝ)
  /-- Field of `Bounds` used by `RiemannRochFamily.exists_slow`, `RiemannRochFamily.exists_blocks`. -/
  S : Set Site
  a_pos : 0 < a
  ω_pos : ∀ ε > 0, 0 < ω ε
  countable : S.Countable

/-- Conditions for robust positions with fields including `bdl`, `rk_eq`, `dist_le`, `ht_le`. See `RiemannRochFamily.Family.Obeys.C_pos`. -/
structure Family.Obeys (F : Family Z) (B : Bounds) : Prop where
  bdl (z) : Bdl (F.A z)
  rk_eq (z) : rk (F.A z) = B.r
  dist_le : ∀ ε > 0, ∀ z z', dist z z' < B.ω ε → dist (F.A z) (F.A z') ≤ ε
  ht_le (z) : ht (F.A z) ≤ B.C * Z.exp z
  le_ht (z X) : Bdl X → dist X (F.A z) < B.a → B.a * Z.exp z ≤ ht X
  on_A (z) : On B.S (F.A z)
  growth : ∀ δ > (0 : ℝ), ∀ {κ : Type} (s : Finset κ) (g : κ → Equiv.Perm Site) (z : κ → Z) (ξ R : ℝ),
    Pairwise (fun k l => Disjoint (g k '' B.S) (g l '' B.S)) → 0 < ξ → 1 ≤ R → (∀ k ∈ s, ξ ≤ Z.exp (z k) ∧ Z.exp (z k) ≤ R * ξ) →
      ∃ K : F.L.Sub Unit, Neutral K ∧ 1 - rk K ≤ B.Γ δ * R * Real.exp (δ * s.card) * (1 - B.r) ^ s.card ∧
        exc K (s.sup fun k => perm (g k) (F.A (z k))) ≤ Real.exp (-(s.card / δ)) * (1 - B.r) ^ s.card

variable {F : Family Z} {B : Bounds}

theorem Family.Linear.obeys (h : F.Linear) : ∃ B, F.Obeys B := by
  obtain ⟨b, r, u, ⟨C, hC⟩, ⟨a, a0, ha⟩, S, hS, o, g⟩ := h
  choose! Γ hΓ using g
  choose! ω ω0 hω using Metric.uniformContinuous_iff.1 u
  exact ⟨⟨_, C, a, ω, Γ, S, a0, ω0, hS⟩, b, r, fun ε e _ _ d => (hω ε e d).le, hC, ha, o, hΓ⟩

namespace Family.Obeys

theorem linear (h : F.Obeys B) : F.Linear where
  bdl := h.bdl
  rk_eq := by simp [h.rk_eq]
  uniformContinuous := Metric.uniformContinuous_iff.2 fun _ e =>
    ⟨_, B.ω_pos _ (half_pos e), fun _ _ d => (h.dist_le _ (half_pos e) _ _ d).trans_lt (half_lt_self e)⟩
  ht_le := ⟨_, h.ht_le⟩
  le_ht := ⟨_, B.a_pos, h.le_ht⟩
  growth := ⟨_, B.countable, h.on_A, fun δ p => ⟨_, by rw [h.rk_eq]; exact h.growth δ p⟩⟩

theorem le_ht_self (h : F.Obeys B) (z) : B.a * Z.exp z ≤ ht (F.A z) := h.le_ht z _ (h.bdl z) (by simpa using B.a_pos)

theorem ht_pos (h : F.Obeys B) (z) : 0 < ht (F.A z) := (mul_pos B.a_pos (Z.exp_pos z)).trans_le (h.le_ht_self z)

theorem C_pos (h : F.Obeys B) : 0 < B.C := by simpa using (h.ht_pos 1).trans_le (h.ht_le 1)

theorem r_pos (h : F.Obeys B) : 0 < B.r :=
  h.rk_eq 1 ▸ (rk_nonneg _).lt_of_ne' fun e => by simpa [rk_eq_zero.1 e] using h.ht_pos 1

theorem corank_pos (h : F.Obeys B) : 0 < 1 - B.r := by
  simpa [h.rk_eq] using rk_strictMono (Ne.lt_top fun e : F.A 1 = ⊤ => by simpa [e] using h.ht_pos 1)

end Family.Obeys

variable [HasLimits]

theorem exists_rescaled_limit {G : ℕ → Family Z} (h : ∀ n, (G n).Obeys B) (ξ : ℕ → ℝ) : ∃ (H : Family Z)
    (Λ : ModelUltralimit (hyperfilter ℕ) (fun n => (G n).L) (fun n => (ξ n).exp) H.L),
      (∀ z, Λ.To (fun n => (G n).A (z * Z.real (ξ n))) (H.A z)) ∧ H.Obeys B := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun n => (G n).L) (fun n => (ξ n).exp) Nat.hyperfilter_le_atTop fun _ => Real.exp_pos _
  have b z : ∀ᶠ n in hyperfilter ℕ, Bdl ((G n).A (z * Z.real (ξ n))) ∧ ht ((G n).A (z * Z.real (ξ n))) / (ξ n).exp ≤ B.C * Z.exp z :=
    .of_forall fun n => ⟨(h n).bdl _, (div_le_iff₀ (Real.exp_pos _)).2 (((h n).ht_le _).trans_eq (by simp [mul_assoc]))⟩
  choose A t using fun z => Λ.exists_lim (.of_ht_le (b z))
  refine ⟨⟨L, A⟩, Λ, t, fun z => ((t z).ht_le (b z)).1, fun z => ?_, fun ε e z z' d => ?_, fun z => ((t z).ht_le (b z)).2, fun z X x d => ?_,
    fun z => ?_, fun δ p κ s g z x R d x0 R1 l => ?_⟩
  · exact tendsto_nhds_unique (t z).tendsto_rk (by simp [(h _).rk_eq])
  · exact le_of_tendsto' ((t z).tendsto_dist (t z')) fun n => (h n).dist_le ε e _ _ (by simpa)
  · obtain ⟨X', hX⟩ := Λ.exists_to X
    obtain ⟨c, d, d'⟩ := exists_between d
    refine le_of_forall_pos_le_add fun ε e => ?_
    obtain ⟨n, ⟨Y, y, near, low⟩, l⟩ := (((Λ.ht_le_iff hX).1 ⟨x, le_rfl⟩ _ (lt_min e (sub_pos.2 d'))).and
      ((hX.tendsto_dist (t z)).eventually_lt_const d)).exists
    have := (h n).le_ht (z * Z.real (ξ n)) Y y ((dist_triangle _ (X' n) _).trans_lt (by linarith [min_le_right ε (B.a - c)]))
    rw [Z.exp_mul, Z.exp_real, ← mul_assoc, ← le_div_iff₀ (Real.exp_pos _)] at this
    exact this.trans (low.trans (by simp))
  · exact (on_iff B.countable).2 fun g f => ((Λ.to_perm g (t z)).congr (.of_forall fun n => On.fixed ((h n).on_A _) f)).unique (t z)
  · choose K n r e using fun n => (h n).growth δ p s g (fun k => z k * Z.real (ξ n)) (x * (ξ n).exp) R d (by positivity) R1
      (by simpa [← mul_assoc, Real.exp_pos] using l)
    have b : ∀ᶠ i in hyperfilter ℕ, Bdl (K i) ∧ ht (K i) / (ξ i).exp ≤ 0 := .of_forall fun i => ⟨(n i).1, by simp [(n i).2]⟩
    obtain ⟨K', k⟩ := Λ.exists_lim (.of_ht_le b)
    exact ⟨K', neutral_iff_le.2 (k.ht_le b), le_of_tendsto' (k.tendsto_rk.const_sub 1) r,
      le_of_tendsto' (k.tendsto_excess₂ (.finsetSup fun i _ => Λ.to_perm (g i) (t (z i)))) e⟩

/-- Predicate for robust positions used in `RiemannRochFamily.exists_derived_robust`, `RiemannRochFamily.exists_sharp`. -/
def Family.HasRobustPositions (F : Family Z) : Prop := ∀ γ > (0 : ℝ), ∃ n : ℕ, ∀ ξ : ℝ, ∃ x, |x - ξ| ≤ n ∧
  ∀ X, Bdl X → dist X (F.A (Z.real x)) ≤ 1 / (n + 1) → (1 - γ) * ht (F.A (Z.real x)) ≤ ht X

theorem exists_derived_robust (h : F.Obeys B) :
    ∃ G, F.Derived G ∧ ((Neutral : Class F.L).HasSwaps → (Neutral : Class G.L).HasSwaps) ∧ G.Obeys B ∧ G.HasRobustPositions := by
  let P := {μ | ∃ G, F.Derived G ∧ ((Neutral : Class F.L).HasSwaps → (Neutral : Class G.L).HasSwaps) ∧ G.Obeys B ∧
    ∀ x, ht (G.A (Z.real x)) ≤ μ * x.exp}
  have ne : P.Nonempty := ⟨B.C, F, .refl, id, h, fun x => by simpa using h.ht_le (Z.real x)⟩
  have low : B.a ∈ lowerBounds P := fun μ ⟨G, _, _, o, l⟩ => by simpa using (o.le_ht_self _).trans (l 0)
  have pos : 0 < sInf P := B.a_pos.trans_le (le_csInf ne low)
  have closed : IsClosed P := IsSeqClosed.isClosed fun μ _ m lim => by
    choose G d s o l using m
    obtain ⟨H, Λ, t, o'⟩ := exists_rescaled_limit o fun _ => 0
    exact ⟨H, .limit _ _ _ Λ d t, fun h => Λ.hasSwaps_neutral (s · h), o', fun x =>
      ((t _).ht_le_of_tendsto (.of_forall fun n => ⟨(o n).bdl _, by simpa using l n x⟩) ((lim.mul_const x.exp).mono_left Λ.le_atTop)).2⟩
  obtain ⟨G, d, s, o, l⟩ := closed.csInf_mem ne ⟨_, low⟩
  refine ⟨G, d, s, o, fun γ p => ?_⟩
  by_contra! bad
  choose! ξ X b near less using bad
  have γ1 : 0 < 1 - γ := pos_of_mul_pos_left ((ht_nonneg (b 0 (ξ 0) (by simp))).trans_lt (less 0 _ (by simp))) (o.ht_pos _).le
  obtain ⟨H, Λ, t, o'⟩ := exists_rescaled_limit (fun _ => o) ξ
  suffices (1 - γ) * sInf P ∈ P by nlinarith [csInf_le ⟨_, low⟩ this]
  refine ⟨H, .limit (fun _ => G) _ _ Λ (fun _ => d) t, fun h => Λ.hasSwaps_neutral fun _ => s h, o', fun x => ?_⟩
  have e : ∀ᶠ n : ℕ in hyperfilter ℕ, |x + ξ n - ξ n| ≤ n := by
    simpa using (tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|).filter_mono Λ.le_atTop
  refine (((t (Z.real x)).congr_dist (X' := fun n => X n (x + ξ n)) ?_).ht_le (e.mono fun n m => ⟨b _ _ m, ?_⟩)).2
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (e.mono fun n m => by simpa only [Z.real_add] using near _ _ m)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Λ.le_atTop)
  · grw [div_le_iff₀ (Real.exp_pos _), less _ _ m, l, Real.exp_add]
    linarith

end GaussianFoundations.RiemannRochFamily
