-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.FirstLimit.VaryingDiagonalArgument

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Bridge
variable {Z : Flow} {F : Family Z} {μ : ℝ}

theorem familiesHaveLimits : FamiliesHaveLimits := fun Z F ξ Λ _ ⟨c, h⟩ z =>
  (Λ.exists_to (F := F.copies.tame ξ) (tendsto_const_nhds (x := c * Z.exp z)) (.of_forall fun n =>
    (div_le_iff₀ (ξ n).exp_pos).2 ((h (z * Z.real (ξ n))).trans_eq (by simp [mul_assoc])))).imp fun _ h => ⟨h.1, h.2.1⟩

theorem limitsAreSaturated : LimitsAreSaturated := fun Z F G L _ K κ _ Y y ε p => by
  obtain ⟨l, _, ⟨h, R, rfl⟩, d⟩ := K.exists_near Y (half_pos p)
  obtain ⟨E, ⟨e⟩⟩ := G.Λ.exists_iso (K.φ l h).spec.bundle
  obtain ⟨R, rfl⟩ : ∃ R', push e.hom R' = R := ⟨push e.inv R, by simp⟩
  obtain ⟨_, t⟩ := G.Λ.exists_sumTo R
  obtain ⟨Q, X, q, r, g⟩ := t.exists_spectator (x := 0) (c := 0) fun _ p =>
    t.eventually_hasNearbySubobjectOfBoundedHeight (K.hasNearbySubobjectOfBoundedHeight_of_dist_le h e.hom y.1 ((dist_comm ..).trans_le d.le) (by simp [y.2]) p)
  obtain ⟨m, Y', k, r', g'⟩ := K.exists_placed h e.hom q X R
  exact ⟨m, Y', k, neutral_iff_le.2 ⟨K.bdl_of_has k, by linarith⟩,
    (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt (r'.trans_le r) d).trans_eq (add_halves ε))⟩

/-- Predicate for first limit used in `Cat.Family.isClosed_low`, `Cat.Family.Low.of_limit`. -/
def Family.Low (F : Family Z) (μ : ℝ) : Prop :=
  ∀ δ > 0, ∀ s : Finset ℤ, ∃ ξ : ℤ, ∀ x ∈ s, HasNearbySubobjectOfBoundedHeight (auxiliaryTransform (F.A (Z.real (x + ξ)))) (x + ξ) 0 μ δ

theorem Family.isClosed_low (F : Family Z) : IsClosed {μ | F.Low μ} := isClosed_of_closure_subset fun μ h δ p s => by
  obtain ⟨ν, h, d⟩ := Real.mem_closure_iff.1 h _ (half_pos p)
  exact (h _ (half_pos p) s).imp fun ξ h x m => (h x m).mono (by linarith) (by linarith) (by linarith [le_abs_self (ν - μ)])

theorem Family.Low.of_limit {G : F.RescaledLimit} (h : G.family.Low μ) (i : ∀ n, ∃ k : ℤ, k = G.ξ n) : F.Low μ := fun δ p s => by
  obtain ⟨ξ, h⟩ := h δ p s
  obtain ⟨n, h⟩ := (s.eventually_all.2 fun x m => (G.to_A _).sum.eventually_hasNearbySubobjectOfBoundedHeight (h x m)).exists
  obtain ⟨k, e⟩ := i n
  exact ⟨ξ + k, fun x m => by rw [Int.cast_add, e, ← add_assoc, Z.real_add]; exact h x m⟩

theorem Family.Low.exists_limit (h : F.Low μ) (ex : LimitsExist) (sub : ∀ z, IsSubbundle (F.A z)) (b : ∃ c, ∀ z, Statement.height (F.A z) ≤ c * Z.exp z) :
    ∃ G : F.RescaledLimit, (∀ n, ∃ k : ℤ, k = G.ξ n) ∧
      ∀ (L : Lin) [World L] (K : Completion G.family.C L) (s h) (x : ℤ), ht ((K.family s h).A (Z.real x)) ≤ μ * Real.exp x := by
  obtain ⟨ξ, k⟩ := exists_diagonal (I := ℕ) (l := hyperfilter ℕ) (A := fun _ => ℤ)
    (p := fun (c : ℤ × ℕ) _ ξ => HasNearbySubobjectOfBoundedHeight (auxiliaryTransform (F.A (Z.real (c.1 + ξ)))) (c.1 + ξ) 0 μ (1 / (c.2 + 1))) fun s => .of_forall fun _ =>
      (h (1 / ((s.sup Prod.snd : ℕ) + 1)) (by positivity) (s.image Prod.fst)).imp fun ξ h c m =>
        have l := Nat.one_div_le_one_div (α := ℝ) (s.le_sup (f := Prod.snd) m)
        (h _ (s.mem_image_of_mem _ m)).mono l (by linarith) (by linarith)
  obtain ⟨Λ⟩ := ex (fun _ => F.C) (ξ ·)
  choose A s t using familiesHaveLimits Z F _ Λ sub b
  refine ⟨⟨_, Λ, Λ.constant _, A, s, t⟩, fun _ => ⟨_, rfl⟩, fun L _ K s h x => ?_⟩
  obtain ⟨Q, X, q, d, g⟩ := (t (Z.real x)).sum.exists_spectator (x := x) (r := 0) (c := μ) fun δ p =>
    let ⟨j, l⟩ := exists_nat_one_div_lt p; (k (x, j)).mono fun n h => Z.real_add .. ▸ h.mono l.le (by simpa using l.le) (by simpa using l.le)
  obtain ⟨-, Y, -, d', g'⟩ := K.exists_placed (l := [(s, ⟨_, h⟩)]) (by simp) (MonoidalCategory.rightUnitor _).inv q X (auxiliaryTransform (A (Z.real x)))
  exact (congrArg ht (dist_le_zero.1 (d'.trans_le d))).ge.trans (g'.trans g)

theorem rescaledLimitExists_of_limitsExist (ex : LimitsExist) : RescaledLimitExists := fun Z π F τ code => by
  obtain ⟨c, b⟩ := code.height_le
  obtain ⟨μ, ⟨-, low⟩, least⟩ : ∃ μ, IsLeast {μ | 0 ≤ μ ∧ F.Low μ} μ := ⟨_, (isClosed_Ici.inter F.isClosed_low).isLeast_csInf
    ⟨|c|, abs_nonneg c, fun δ p s => ⟨0, fun x _ => .of_spectator .unit p ((dist_self _).trans_lt (by simpa)) (by
      rw [degree_up₂ .unit F.constant.1, size_ofSubobject]
      exact (b _).trans_lt (by rw [Z.exp_real]; gcongr; linarith [le_abs_self c]))⟩⟩ ⟨0, fun _ => And.left⟩⟩
  obtain ⟨G, i, le⟩ := low.exists_limit ex code.subbundle code.height_le
  refine ⟨G, fun L _ K s h γ p => ?_⟩
  specialize le L K s h
  by_contra! bad
  choose! ξ X b near less using bad
  have pos x n (m : |x - ξ n| ≤ n) := (ht_nonneg (b n x m)).trans_lt (less n x m)
  have γ1 : 0 < 1 - γ := pos_of_mul_pos_left (pos (ξ 0) 0 (by simp)) (ht_nonneg (K.chart_mem_bdl s h _))
  have close (x : ℤ) (n : ℕ) (l : |(x : ℝ)| + 1 ≤ n) : |((x + round (ξ n) : ℤ) : ℝ) - ξ n| ≤ n := by push_cast; grind [abs_sub_round (ξ n)]
  have μ0 : 0 < μ := pos_of_mul_pos_left ((pos_of_mul_pos_right (pos _ 1 (close 0 1 (by simp))) γ1.le).trans_le (le _)) (Real.exp_nonneg _)
  suffices G.family.Low ((1 - γ) * μ) by nlinarith [least ⟨by positivity, this.of_limit i⟩]
  intro δ q t
  obtain ⟨n, d, l⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos q)).and
    (t.eventually_all.2 fun x _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (|(x : ℝ)| + 1))).exists
  refine ⟨round (ξ n), fun x m => ?_⟩
  have m := close x n (l x m)
  rw [← Int.cast_add]
  exact (K.hasNearbySubobjectOfBoundedHeight_of_dist_le (c := (1 - γ) * μ) (l := [(s, ⟨_, h⟩)]) (List.nodup_singleton _) (MonoidalCategory.rightUnitor _).inv (b n _ m) (near n _ m)
    (by grw [less n _ m, le, mul_assoc]) (half_pos q)).mono (by linarith) (by linarith) (by linarith)

end GaussianFoundations.Cat
