-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.PreservedSubspaces
import GaussianModel.Foundations.ChargedBits.ProductSlopes

noncomputable section
namespace GaussianFoundations.TestsBoundedBy.IndexedApproximation.Final
open Lin.Sub Filter Topology
variable {Γ : Rules} {ω : IndexedApproximation Γ} [Exact ω.L] {κ α : Type} [Finite κ] [Finite α] {n : ℕ} (fin : ω.Final) (t : Tilt Γ.𝒟 ω.L α)

/-- Construction for slope spread used in `TestsBoundedBy.IndexedApproximation.Final.both_named_le`, `TestsBoundedBy.IndexedApproximation.Final.likely_le`. -/
def named (B : IndexedApproximation Γ) (e : Fin n ≃ κ) (s : Bool → Term Γ n) (u : Tilt Γ.𝒟 ω.L κ) : Tilt Γ.𝒟 B.L κ :=
  ⟨u.D, fun b => (B.val (s b)).reindex e, u.a, u.w⟩

variable (e : Fin n ≃ κ) (s : Bool → Term Γ n) (u : Tilt Γ.𝒟 ω.L κ) {h : ℝ → ℝ} {R M : ℝ}
include fin

theorem likely_le (H : ∀ μ, |μ| ≤ R → ∀ Y, Bd Y → (named ω e s u).val Y + μ * rk Y ≤ h μ) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ B in t.pieces, ∀ μ ∈ Set.Icc (-R) R, ∀ V, Bd V → (named B e s u).val V + μ * rk V ≤ h μ + δ := by
  obtain ⟨β, p, l⟩ := exists_pos_mul_lt p (n ^ 2 + 2 * n + 1)
  suffices ∀ᶠ B in t.pieces, ∀ μ ∈ Set.Icc (-R) R, |μ| ≤ R → ∀ V, Bd V → (named B e s u).val V + μ * rk V ≤ h μ + δ from
    this.mono fun B h μ m => h μ m (abs_le.2 m)
  refine isCompact_Icc.induction_on (p := fun K => ∀ᶠ B in t.pieces, ∀ μ ∈ K, |μ| ≤ R → ∀ V, Bd V → (named B e s u).val V + μ * rk V ≤ h μ + δ)
    (by simp) (fun _ _ l h => h.mono fun _ h μ m => h μ (l m)) (fun _ _ a b => (a.and b).mono fun _ h μ m => m.elim (h.1 μ) (h.2 μ))
    fun ν _ => ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds ν p), ?_⟩
  let r : Name Γ := ⟨n, fun i => u.D (e i), fun _ => n, s, fun _ => 1, u.a, u.w + ν, β, p⟩
  have eq (B : IndexedApproximation Γ) {V : B.L.Sub (Fin n)} (v : Bd V) : B.degreeRankFunctional r V = (named B e s u).val (V.reindex e) + ν * rk V + β * rk V ^ 2 := by
    simp only [degreeRankFunctional, r, named, Tilt.val, subDegree_reindex _ _ v, ← reindex_inf, rk_reindex, Lin.Sub.comap_one, inf_comm V]; ring
  filter_upwards [t.le_lexNearMaxFilter (fun i _ => (stages fin.opt i t fun _ _ _ => fin.cov_eq_zero ..).1)
    (eventually_degreeRankFunctional_le r fin.opt (lt_add_of_pos_right _ p))] with B a μ m b V b'
  obtain ⟨V, v, rfl⟩ : ∃ W : B.L.Sub (Fin n), Bd W ∧ W.reindex e = V := ⟨V.reindex e.symm, Bd.reindex b', by simp⟩
  obtain ⟨X, x, a⟩ : ∃ X : ω.L.Sub (Fin n), Bd X ∧ B.degreeRankFunctional r V ≤ ω.degreeRankFunctional r X + β := ⟨_, ω.bd_X r, a V v⟩
  have b := H μ b _ (Bd.reindex (e := e) x)
  rw [eq B v, eq ω x] at a; rw [rk_reindex] at b ⊢
  obtain ⟨m, m'⟩ := abs_le.1 (show |μ - ν| ≤ β from m)
  have v : rk V ≤ n := by simpa using rk_le_card V
  have x : rk X ≤ n := by simpa using rk_le_card X
  have := rk_nonneg V; have := rk_nonneg X
  linear_combination a + b + l.le + rk X * m + rk V * m' + β * (v + x + pow_le_pow_left₀ this x 2 + sq_nonneg (rk V))

theorem both_named_le (H : ∀ μ, |μ| ≤ t.bound + 1 → ∀ Y, Bd Y → (named ω e s u).val Y + μ * rk Y ≤ h μ)
    (mean : ∀ c : Cut t, ∑ j : c.J, j.wt * h j.μ ≤ M) {U} (b : Bd U) : ((named ω e s u).moved even).both (t.moved odd) U ≤ M := by
  refine le_of_forall_pos_le_add fun γ p => ?_
  obtain ⟨δ, -, k⟩ := likely_mean Cut.sum_wt (fun δ => fin.likely_le t e s u H)
    ((spread u.D + 1) * Nat.card κ + u.a * ∑ _ : Bool, (Nat.card κ : ℝ) + |u.w| * Nat.card κ + (t.bound + 1) * Nat.card κ - 0) p
  obtain ⟨c, k, l⟩ := (k.and (t.eventually_mesh one_pos)).exists
  have μ (j : c.J) : |j.μ| ≤ t.bound + 1 := (j.abs_μ t.bounded).trans (by gcongr)
  have a := k (fun j => (named j.named e s u).val (j.sub.induce U) + j.μ * rk (j.sub.induce U) - h j.μ) (fun j => by
    have z : 0 ≤ h j.μ := by simpa using H _ (μ j) ⊥ Bd.bot
    have := (abs_nonneg _).trans (μ j); have := (le_abs_self _).trans (μ j)
    simp only [Tilt.val, named]; grw [Err.subDegree_le_spread_mul_card (Err.mono j.err l) u.D (j.bd_induce b)]
    gcongr <;> simp only [rk_le_card, le_abs_self, rk_nonneg]) fun j m => sub_le_iff_le_add'.2 (m _ (abs_le.1 (μ j)) _ (j.bd_induce b))
  have r b : rk (U ⊓ (move even ((ω.val (s b)).reindex e)).left α) ≤ ∑ j : c.J, j.wt * rk (j.sub.induce U ⊓ (j.named.val (s b)).reindex e) := by
    rw [← c.sum_rk_induce]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (rk_mono (le_inf (j.sub.induce_mono inf_le_left) ?_)) j.wt_pos.le
    exact (j.sub.induce_mono inf_le_right).trans ((j.down.map_reindex _ e).trans_le (reindex_mono (j.down_val _)))
  have d := c.le_sum_induce u.D b
  rw [Tilt.both, ← c.sum_rk_induce U]; change (Tilt.right _ u.D).val U + _ + _ ≤ _; grw [d]
  simp only [Tilt.moved, Tilt.val, named, Fintype.sum_bool, mul_add (Cut.J.wt _), mul_sub (Cut.J.wt _), mul_left_comm (Cut.J.wt _) (u.a : ℝ),
    mul_left_comm (Cut.J.wt _) u.w, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at a ⊢
  linear_combination a + mean c + (u.a : ℝ) * (r true + r false)

theorem both_le (H : ∀ μ, |μ| ≤ t.bound + 1 → ∀ Y, Bd Y → u.val Y + μ * rk Y ≤ h μ)
    (mean : ∀ c : Cut t, ∑ j : c.J, j.wt * h j.μ ≤ M) {U} (b : Bd U) : (u.moved even).both (t.moved odd) U ≤ M := by
  refine le_of_forall_mul (C := 4 * u.a * Nat.card α) fun η p => ?_
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  choose s d using fun b => (fin.dense_reindex e.symm).exists_dist_lt (u.Z b) p
  have near {ι : Type} [Finite ι] (X : ω.L.Sub ι) {Y Z c} (l : dist Y Z ≤ c) : rk (X ⊓ Y) ≤ rk (X ⊓ Z) + c := by
    linarith [(abs_le.1 (abs_rk_sub_le (X ⊓ Y) (X ⊓ Z))).2, dist_inf_inf X Y X Z, dist_self X]
  have key := fin.both_named_le t e.symm s u (h := fun μ => h μ + 2 * u.a * η) (M := M + Nat.card α * (2 * u.a * η)) (fun μ l Y y => ?_) (fun c => ?_) b
  · have r b := near U (Y := (move even (u.Z b)).left α) (Z := (move even ((ω.val (s b)).reindex e.symm)).left α) (c := Nat.card α * η)
      (by rw [dist_left, Emb.dist_eq]; gcongr; exact (d b).le)
    simp only [Tilt.both, Tilt.moved, named, Fintype.sum_bool] at key ⊢
    linear_combination key + (u.a : ℝ) * (r true + r false)
  · have r b := near Y ((dist_comm ..).trans_le (d b).le)
    specialize H μ l Y y
    simp only [Tilt.val, named, Fintype.sum_bool] at H ⊢
    linear_combination H + (u.a : ℝ) * (r true + r false)
  · simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, c.sum_wt, add_le_add_iff_right] using mean c

theorem pure : Pure ω.L where
  rk_tens o o' := sub_eq_zero.1 ((cov_eq o o').symm.trans (fin.cov_eq_zero ..))
  both_le {κ α _ _} u t S U h M o o' b H mean := by
    obtain ⟨e, k⟩ := exists_apart (L := ω.L) S 1 1
    simp only [perm_one] at k
    simpa only [Tilt.both, Tilt.moved, Tilt.right, Tilt.val, ← k.1 (o _), ← k.2 (o' _), ← Lax.map_left, ← Lax.map_right, ← Hom.map_inf, Emb.rk_eq,
      subDegree_move _ _ b] using fin.both_le t u H mean (bd_move e b)

end GaussianFoundations.TestsBoundedBy.IndexedApproximation.Final
