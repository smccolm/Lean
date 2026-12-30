-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.NamesAndMerits
import GaussianModel.Foundations.ChargedBits.TiltedPieces

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Filter Topology IndexedApproximation
variable {Γ : Rules} {ω : IndexedApproximation Γ} {ι α : Type} [Finite ι] [Finite α] {t : Tilt Γ.𝒟 ω.L α} {n : ℕ} {γ : ℝ}

namespace Cut
variable (c : Cut t)

theorem sum_fine (k) : ∑ j : c.J, j.wt * j.piece.fine k ≤ Nat.card α * ω.fine k :=
  calc _ ≤ ∑ j : c.J, Γ.weight k * (j.wt - j.wt * rk (j.down ((ω.graph (Γ.test k)).comap .inl))) := Finset.sum_le_sum fun j _ => by
        have := j.wt_pos
        unfold Approx.fine; linear_combination j.wt * Γ.weight k * rk_mono (j.down.comap_le (ω.graph (Γ.test k)) .inl)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, c.sum_wt, c.sum_rk_down, Approx.fine]; ring

variable {c} in
theorem J.good (j : c.J) : j.piece.Good where
  mor {a D} h := by
    have s := c.le_sum_down (Sum.elim (fun _ => 0) fun _ => D) (ω.bd_graph a)
    have r (j : c.J) : rk (j.down (ω.graph a)) = 1 := j.piece.rk_graph a
    have l (j : c.J) (_ : j ∈ Finset.univ) := mul_nonpos_of_nonneg_of_nonpos j.wt_pos.le (j.piece.subDegree_graph_nonpos a fun _ => D)
    simp [r, (ω.subDegree_graph_nonpos a _).antisymm (ω.good.mor h)] at s
    exact ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos l).1 ((Finset.sum_nonpos l).antisymm s) j (by simp))).resolve_left j.wt_pos.ne').ge
  summable := ((ω.good.summable.mul_left (Nat.card α : ℝ)).div_const j.wt).of_nonneg_of_le j.piece.fine_nonneg fun k =>
    (le_div_iff₀' j.wt_pos).2 <| (Finset.single_le_sum (fun (j : c.J) _ => mul_nonneg j.wt_pos.le (j.piece.fine_nonneg k))
      (Finset.mem_univ j)).trans (c.sum_fine k)

variable {c} in
/-- Construction for conditioning used in `TestsBoundedBy.Cut.J.down_val`, `TestsBoundedBy.Tilt.mean_le`. -/
abbrev J.named (j : c.J) : IndexedApproximation Γ := ⟨j.piece, j.good, fun r => j.down (ω.X r), fun r => j.bd_down (ω.bd_X r), fun r => j.on_down (ω.on_X r)⟩

variable {c} in
theorem J.down_val (j : c.J) (s : Term Γ n) : j.down (ω.val s) ≤ j.named.val s := by
  induction s with
  | bot => exact j.down.map_bot.le
  | graph => exact j.down.comap_le ..
  | inf _ _ a b => exact (j.down.inf_le ..).trans (inf_le_inf a b)
  | comap f _ a => exact (j.down.comap_le ..).trans (Lin.Sub.comap_mono f a)
  | perm g _ a => exact (j.down_perm ..).trans_le ((perm g).mono a)
  | name => exact le_rfl

theorem le_sum_wt_mul_score_sub (r : Name Γ) : t.a * ∑ b, cov (ω.X r) (t.Z b) +
    ∑ j : c.J, j.wt * (r.β * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) ≤
      ∑ j : c.J, j.wt * (score r.stage j.named - score r.stage ω) := by
  have z {ι : Type} [Finite ι] (X : ω.L.Sub ι) : ∑ j : c.J, j.wt * (rk (j.down X) - rk X) = 0 := by
    simp [J.rk_down, c.telescope (cov X)]
  let S b := ω.val (r.S b) ⊓ (ω.X r).comap (r.p b)
  have l (j : c.J) b : rk (j.down (S b)) ≤ rk (j.named.val (r.S b) ⊓ (j.down (ω.X r)).comap (r.p b)) :=
    rk_mono (j.down_val (.inf (r.S b) (.comap (r.p b) r.term)))
  have key (j : c.J) (_ : j ∈ Finset.univ) :
      j.wt * (r.β * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) +
        j.wt * (dg r.D (j.down (ω.X r)) + j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) +
        r.a * (j.wt * (rk (j.down (S true)) - rk (S true)) + j.wt * (rk (j.down (S false)) - rk (S false))) +
        (r.w + 2 * r.β * rk (ω.X r)) * (j.wt * (rk (j.down (ω.X r)) - rk (ω.X r))) ≤
      j.wt * (score r.stage j.named - score r.stage ω) + dg r.D (ω.X r) * j.wt := by
    have := j.wt_pos
    simp only [score, Name.stage, degreeRankFunctional, Fintype.sum_bool]
    linear_combination j.wt * r.a * (l j true + l j false)
  have := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, z, c.sum_wt] at this
  linarith [c.le_sum_down r.D (ω.bd_X r)]

end Cut

namespace Tilt
variable (t)

/-- `.comap Cut.ε (𝓝 0)`, as used in `TestsBoundedBy.Tilt.mean_le`, `TestsBoundedBy.Tilt.keeps_of_mean`. -/
def fine : Filter (Cut t) := .comap Cut.ε (𝓝 0)

theorem eventually_mesh (p : 0 < γ) : ∀ᶠ c in t.fine, c.ε ≤ γ := tendsto_comap.eventually_le_const p

variable {t} in
theorem Max.frequently [Exact ω.L] {s X} (h : t.Max s X) : ∃ᶠ c in t.fine, ∃ k, c.P k = X :=
  frequently_comap.2 ((frequently_gt_nhds 0).mono fun _ => h.exists_cut)

instance [Exact ω.L] : t.fine.NeBot := frequently_true_iff_neBot _ |>.1 ((t.exists_max 0).choose_spec.frequently.mono (by simp))

/-- Construction for conditioning used in `TestsBoundedBy.Tilt.mean_le`, `TestsBoundedBy.Tilt.keeps_of_mean`. -/
def pieces : Filter (IndexedApproximation Γ) := likely (T := Cut.J) t.fine (fun _ j => j.wt) (fun _ j => j.named) fun _ j => j.wt_pos.le

/-- `∀ d < score i ω, ∀ᶠ B in t.pieces, d ≤ score i B`, as used in `TestsBoundedBy.Tilt.keeps_of_mean`, `TestsBoundedBy.Tilt.le_lexNearMaxFilter`. -/
def Keeps (i : Stage Γ) : Prop := ∀ d < score i ω, ∀ᶠ B in t.pieces, d ≤ score i B

theorem le_lexNearMaxFilter {k} (h : ∀ i < k, t.Keeps i) : t.pieces ≤ lexNearMaxFilter sharp score ω k := by
  simp only [lexNearMaxFilter, sharp, le_inf_iff, le_iInf_iff, le_principal_iff]
  exact ⟨fun ε p γ q => (t.eventually_mesh p).mono fun c l => (Finset.sum_eq_zero fun j _ => by
    split_ifs with x; exacts [mul_zero _, (x (Err.mono j.err l)).elim]).trans_le q.le, h⟩

theorem exists_eventual_uniform_bound (i) : ∃ M, ∀ᶠ c in t.fine, ∀ j : c.J, score i j.named ≤ M := by
  obtain _ | r := i; exact ⟨0, .of_forall fun c j => neg_nonpos.2 (tsum_nonneg j.piece.fine_nonneg)⟩
  exact (exists_degreeRankFunctional_le r).imp fun M h => (t.eventually_mesh one_pos).mono fun c l j => h j.named (Err.mono j.err l) _ (j.named.bd_X r)

variable {t} (opt : Optimal sharp score ω) {i : Stage Γ} (h : t.pieces ≤ lexNearMaxFilter sharp score ω i)
include opt h

theorem mean_le (p : 0 < γ) : ∀ᶠ c in t.fine, ∑ j : c.J, j.wt * (score i j.named - score i ω) ≤ γ :=
  (likely_excess Cut.sum_wt (t.exists_eventual_uniform_bound i).choose_spec (fun d l => h (opt i d l)) p).mono fun _ =>
    le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left ..) j.wt_pos.le)

theorem keeps_of_mean (m : ∀ γ > 0, ∀ᶠ c in t.fine, -γ ≤ ∑ j : c.J, j.wt * (score i j.named - score i ω)) : t.Keeps i :=
  likely_ge Cut.sum_wt (t.exists_eventual_uniform_bound i).choose_spec (fun d l => h (opt i d l)) m

end Tilt

namespace IndexedApproximation
variable [Exact ω.L] (opt : Optimal sharp score ω) {r : Name Γ}
include opt

theorem cov_nonpos {Z : ω.L.Sub α} (h : ∀ a, Tilt.pieces ⟨fun _ => 0, fun _ => Z, a, 0⟩ ≤ lexNearMaxFilter sharp score ω r.stage) : cov (ω.X r) Z ≤ 0 := by
  refine not_lt.1 fun p => ?_
  obtain ⟨a, p, l⟩ := exists_pos_mul_lt p (Nat.card α * (9 / r.β) + 1)
  lift a to NNReal using p.le
  let t : Tilt Γ.𝒟 ω.L α := ⟨fun _ => 0, fun _ => Z, a, 0⟩
  have b : t.Bounded (2 * a) := by simpa [t] using t.bounded_of (R := 0) fun X h => by simpa [t] using Exact.err h
  obtain ⟨c, e, m⟩ := ((t.eventually_mesh p).and (Tilt.mean_le opt (h a) (pow_pos p 2))).exists
  have s := (c.le_sum_wt_mul_score_sub r).trans m
  have := r.pos
  grw [← Finset.sum_le_sum (s := .univ) (f := fun j : c.J => j.wt * -(9 / r.β * a ^ 2))] at s
  · rw [← Finset.sum_mul, c.sum_wt, Fintype.sum_bool] at s; simp only [t] at s; nlinarith
  · refine fun j _ => mul_le_mul_of_nonneg_left ?_ j.wt_pos.le
    have := sq_le_sq' (abs_le.1 ((j.abs_μ b).trans (add_le_add le_rfl e))).1 (abs_le.1 ((j.abs_μ b).trans (add_le_add le_rfl e))).2
    generalize rk (j.down (ω.X r)) - rk (ω.X r) = δ
    field_simp; nlinarith [sq_nonneg (2 * r.β * δ - j.μ)]

theorem step (h : t.pieces ≤ lexNearMaxFilter sharp score ω r.stage) (z : ∀ b, cov (ω.X r) (t.Z b) = 0) (neg : ∀ s Y, t.Max s Y → cov (ω.X r) Y ≤ 0) :
    t.Keeps r.stage ∧ ∀ s Y, t.Max s Y → cov (ω.X r) Y = 0 := by
  have β := r.pos
  have key γ (p : 0 < γ) : ∀ᶠ c in t.fine, r.β / 2 * ∑ j : c.J, j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - γ ≤
      ∑ j : c.J, j.wt * (score r.stage j.named - score r.stage ω) := by
    obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (Nat.card α)
    filter_upwards [t.eventually_mesh (Real.sqrt_pos.2 (mul_pos β p))] with c e
    have a := c.le_sum_wt_mul_score_sub r
    have b := c.sum_nonpos (cov_top (ω.X r)) (cov_bot _) fun k => neg _ _ (c.max k)
    have k (j : c.J) (_ : j ∈ Finset.univ) : r.β / 2 * (j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2) ≤
        j.wt * (r.β * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) +
          j.s * (cov (ω.X r) j.top - cov (ω.X r) j.bot) + η * j.wt := by
      rw [← j.rk_down]; generalize rk (j.down (ω.X r)) - rk (ω.X r) = δ
      have := (Real.le_sqrt (sub_nonneg.2 j.le_μ) (mul_pos β p).le).1 (by linarith [j.μ_le])
      have x : (j.μ - j.s) * δ ≤ r.β / 2 * δ ^ 2 + η := le_of_mul_le_mul_left (by nlinarith [sq_nonneg (r.β * δ - (j.μ - j.s))]) β
      have := j.wt_pos; linear_combination j.wt * x
    have := Finset.sum_le_sum k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, c.sum_wt, z, Finset.sum_const_zero] at this a; linarith
  refine ⟨Tilt.keeps_of_mean opt h fun γ p => (key γ p).mono fun c => le_trans ?_, fun s Y m => abs_nonpos_iff.1 (not_lt.1 fun p => ?_)⟩
  · simpa [β] using Finset.sum_nonneg fun (j : c.J) _ => mul_nonneg j.wt_pos.le (sq_nonneg _)
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (Nat.card α + 1)
  have q : 0 < r.β / 4 * η ^ 2 := by positivity
  obtain ⟨c, ⟨k, rfl⟩, a, b⟩ := (m.frequently.and_eventually ((key _ q).and (Tilt.mean_le opt h q))).exists
  have v : ∑ j : c.J, j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 ≤ η ^ 2 := le_of_mul_le_mul_left (by linarith) β
  have x (j : c.J) (_ : j ∈ Finset.univ) : η * |cov (ω.X r) j.top - cov (ω.X r) j.bot| ≤
      η ^ 2 * j.wt + j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 := by
    rw [← j.rk_down, abs_mul, abs_of_pos j.wt_pos, ← sq_abs (_ - _)]; generalize |rk (j.down (ω.X r)) - rk (ω.X r)| = δ
    have := j.wt_pos; linear_combination j.wt / 2 * (sq_nonneg (δ - η) + sq_nonneg δ + sq_nonneg η)
  have x := Finset.sum_le_sum x
  have y := c.abs_le_sum (cov (ω.X r)) k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, c.sum_wt, cov_bot, sub_zero] at x y; nlinarith

theorem stages (i : Stage Γ) (t : Tilt Γ.𝒟 ω.L α) (z : ∀ r : Name Γ, r.stage ≤ i → ∀ b, cov (ω.X r) (t.Z b) = 0) :
    t.Keeps i ∧ ∀ r : Name Γ, r.stage = i → ∀ s Y, t.Max s Y → cov (ω.X r) Y = 0 := by
  induction i using WellFoundedLT.induction generalizing t with | _ i ih
  have h := t.le_lexNearMaxFilter fun k l => (ih k l t fun r m => z r (m.trans l.le)).1
  obtain _ | r := i
  · refine ⟨Tilt.keeps_of_mean opt h fun γ p => .of_forall fun c => ?_, nofun⟩
    have := hasSum_le c.sum_fine (hasSum_sum fun (j : c.J) _ => j.good.summable.hasSum.mul_left j.wt) (ω.good.summable.hasSum.mul_left _)
    simp only [score, neg_sub_neg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c.sum_wt]; linarith
  refine (step opt h (z r le_rfl) fun s Y m => cov_nonpos opt fun a => Tilt.le_lexNearMaxFilter _ fun k l => (ih k l _ fun u x _ => ?_).1).imp id
    (by rintro h _ ⟨⟩; exact h)
  exact (ih _ (x.trans_lt l) t fun v y => z v (y.trans (x.trans l.le))).2 u rfl s Y m

theorem harmless_fibre (f : Mat α ι) {Z : ω.L.Sub α} {Z' : ω.L.Sub ι} (h : ∀ r, cov (ω.X r) Z = 0) (h' : ∀ r, cov (ω.X r) Z' = 0) (r : Name Γ) :
    cov (ω.X r) (Z ⊓ Lin.Sub.comap f Z') = 0 ∧ cov (ω.X r) (Z.map f ⊔ Z') = 0 := by
  induction r using (InvImage.wf (Name.stage (Γ := Γ)) wellFounded_lt).induction with | _ r ih
  have n {α : Type} [Finite α] {Z : ω.L.Sub α} (h : ∀ s : Name Γ, s.stage < r.stage → cov (ω.X s) Z = 0) : cov (ω.X r) Z ≤ 0 :=
    cov_nonpos opt fun a => Tilt.le_lexNearMaxFilter _ fun i l => (stages opt i ⟨fun _ => 0, fun _ => Z, a, 0⟩ fun s m _ => h s (m.trans_lt l)).1
  have a := n (Z := Z ⊓ Z'.comap f) fun s l => (ih s l).1
  have b := n (Z := Z.map f ⊔ Z') fun s l => (ih s l).2
  constructor <;> linarith [cov_fibre (ω.X r) f Z Z', h r, h' r]

/-- Construction for conditioning used in `TestsBoundedBy.IndexedApproximation.harmless_val`. -/
def Harmless : Class ω.L where
  Mem Z := ∀ r, cov (ω.X r) Z = 0
  top := by simp
  inf h h' r := by simpa using (harmless_fibre opt 1 h h' r).1
  map h r := by simpa using (harmless_fibre opt _ h (fun _ => cov_bot _) r).2
  comap h r := by simpa using (harmless_fibre opt _ (fun _ => cov_top _) h r).1

theorem harmless_val (s : Term Γ n) : Harmless opt (ω.val s) := by
  induction s with
  | bot => exact Class.bot _
  | graph a => exact Class.comap _ fun r => (cov_comm ..).trans (ω.cov_graph a _)
  | inf _ _ a b => exact Class.inf _ a b
  | comap _ _ a => exact Class.comap _ a
  | perm g _ a => exact fun r => (cov_perm ..).trans (a r)
  | name D m S p a w β q h =>
    let u : Name Γ := ⟨_, D, m, S, p, a, w, β, q⟩
    exact fun r => (stages opt r.stage (ω.tilt u) fun s _ b => (Harmless opt).map (f := p b) (h b) s).2 r rfl _ _ (max_X u opt)

end IndexedApproximation
end GaussianFoundations.TestsBoundedBy
