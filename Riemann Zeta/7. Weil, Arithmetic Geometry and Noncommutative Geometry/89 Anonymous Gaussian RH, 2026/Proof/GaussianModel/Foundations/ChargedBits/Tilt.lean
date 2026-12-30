-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.HarderNarasimhanSteps
import GaussianModel.Foundations.ChargedBits.NearlyNonpositiveDegrees

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Filter Topology
variable {𝒟 : Divisors} {L : Lin} [Ranked L] [Deg 𝒟 L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {ε R : ℝ}

theorem exists_vol (D : ι → 𝒟.group) : ∃ v : L.Sub ι → ℝ, Continuous v ∧ ∀ X, Bd X → v X = dg D X - dg (fun _ => 0) X := by
  obtain ⟨v, l, e⟩ := (LipschitzOnWith.of_dist_le' (s := {X : L.Sub ι | Bd X}) (f := fun X => dg D X - dg (fun _ => 0) X)
    fun _ h _ h' => subDegree_lipschitz D h h').extend_real
  exact ⟨v, l.continuous, fun X h => (e h).symm⟩

theorem exists_stable [Exact L] (D) {Y : L.Sub ι} (h : Bd Y) (p : 0 < ε) : ∃ A ≥ 0, ∀ Z, Bd Z → dg D Z ≤ dg D Y + ε + A * dist Z Y := by
  obtain ⟨δ, q, H⟩ := Metric.isOpen_iff.1 (Exact.closed (L := L) (ι := ι) (dg (fun _ => 0) Y + ε)).isOpen_compl Y fun h => by linarith [h.2]
  have n {Z : L.Sub ι} (h : Bd Z) : dg (fun _ => 0) Z ≤ 0 := by simpa using Exact.err h
  have m := div_nonneg (neg_nonneg.2 (n h)) q.le
  refine ⟨_, add_nonneg (spread_nonneg D) m, fun Z b => ?_⟩
  have := (abs_le.1 (subDegree_lipschitz D b h)).2
  obtain l | l := lt_or_ge (dist Z Y) δ
  · linarith [not_le.1 fun x => H l ⟨b, x⟩, mul_nonneg m (dist_nonneg (x := Z) (y := Y))]
  · linarith [mul_le_mul_of_nonneg_left l m, div_mul_cancel₀ (-dg (fun _ => 0) Y) q.ne', n b]

variable (𝒟 L α) in
/-- Structure for tilt with fields `D`, `Z`, `a`, `w`. See `TestsBoundedBy.Cut.anti`. -/
structure Tilt where
  /-- Field of `Tilt` used by `TestsBoundedBy.Tilt.val_fibre`, `TestsBoundedBy.Tilt.bounded_of`. -/
  D : α → 𝒟.group
  /-- Field of `Tilt` used by `TestsBoundedBy.Tilt.val_left`, `TestsBoundedBy.Tilt.val_fibre`. -/
  Z : Bool → L.Sub α
  /-- Field of `Tilt` used by `TestsBoundedBy.Tilt.val_left`, `TestsBoundedBy.Tilt.val_fibre`. -/
  a : NNReal
  /-- Field of `Tilt` used by `TestsBoundedBy.Tilt.val_fibre`, `TestsBoundedBy.Tilt.bounded_of`. -/
  w : ℝ

namespace Tilt
variable (t : Tilt 𝒟 L α) {X Y : L.Sub α}

/-- `dg t.D X + t.a * ∑ b, rk (X ⊓ t.Z b) + t.w * rk X`, as used in `TestsBoundedBy.Tilt.val_bot`, `TestsBoundedBy.Tilt.val_left`. -/
def val (X : L.Sub α) : ℝ := dg t.D X + t.a * ∑ b, rk (X ⊓ t.Z b) + t.w * rk X

@[simp] theorem val_bot : t.val ⊥ = 0 := by simp [val]

/-- Construction for tilt used in `TestsBoundedBy.Tilt.val_right`, `TestsBoundedBy.Tilt.val_left`. -/
def right (E : κ → 𝒟.group) : Tilt 𝒟 L (κ × α) := ⟨fun p => E p.1 + t.D p.2, fun b => (t.Z b).right κ, t.a, t.w⟩

theorem val_fibre {f : Mat α κ} {E Z} (i : f.Integral t.D E) (l : ∀ b, t.Z b ≤ comap f (Z b)) {Y} (h : Bd X) (h' : Bd Y) :
    t.val X + val ⟨E, Z, t.a, t.w⟩ Y ≤ t.val (X ⊓ Y.comap f) + val ⟨E, Z, t.a, t.w⟩ (X.map f ⊔ Y) := by
  simp only [val, Fintype.sum_bool]
  linear_combination degree_fibre i h h' + (t.a : ℝ) * (tilt_fibre (l true) X Y + tilt_fibre (l false) X Y) - t.w * rank_fibre f X Y

theorem val_super (h : Bd X) (h' : Bd Y) : t.val X + t.val Y ≤ t.val (X ⊓ Y) + t.val (X ⊔ Y) := by
  simpa using t.val_fibre (.refl t.D) (Z := t.Z) (by simp) h h'

theorem val_right (E : κ → 𝒟.group) (h : Bd X) : (t.right E).val (X.right κ) = Nat.card κ * t.val X + rk X * dg E (⊤ : L.Sub κ) := by
  simp only [val, right, degree_right_eq _ _ h, ← right_inf, rk_right, Fintype.sum_bool]; ring

theorem val_left (E : κ → 𝒟.group) {X : L.Sub κ} (h : Bd X) : (t.right E).val (X.left α) =
    Nat.card α * dg E X + rk X * t.val ⊤ + t.a * ∑ b, (rk (X.tens (t.Z b)) - rk X * rk (t.Z b)) := by
  simp only [val, right, subDegree_left _ _ h, tens, rk_left, Fintype.sum_bool, top_inf_eq, rk_top]; ring

/-- `Bd X ∧ ∀ Y, Bd Y → t.val Y - s * rk Y ≤ t.val X - s * rk X`, as used in `TestsBoundedBy.Tilt.Max.le`, `TestsBoundedBy.Tilt.exists_max`. -/
def Max (s : ℝ) (X : L.Sub α) : Prop := Bd X ∧ ∀ Y, Bd Y → t.val Y - s * rk Y ≤ t.val X - s * rk X

theorem exists_max [Exact L] (s) : ∃ X, t.Max s X := by
  let H : HarderNarasimhanLattice (fun X : L.Sub α => Bd X) rk t.val :=
    .ofRank (fun h h' => ⟨Bd.sup h h', Bd.inf h h', by linarith [t.val_super h h']⟩)
      ⟨(spread t.D + 0) * Nat.card α + t.a * ∑ _ : Bool, (Nat.card α : ℝ) + |t.w| * Nat.card α, fun X h => by
        have := spread_nonneg t.D
        unfold val; grw [Exact.err.dg_le_spread_add_mul_rk t.D h]; gcongr <;> simp [rk_le_card, le_abs_self]⟩
  have := H.isComplete_of_closed fun c => isClosed_of_closure_subset fun X m => by
    obtain ⟨v, cv, e⟩ := exists_vol (L := L) t.D
    let u (X : L.Sub α) := v X + t.a * ∑ b, rk (X ⊓ t.Z b) + t.w * rk X
    have cu : Continuous u := by fun_prop
    have eq {X} (h : Bd X) : t.val X = dg (fun _ => 0) X + u X := by simp only [val, u, e X h]; ring
    have key (d) (l : u X < d) : Bd X ∧ c - d ≤ dg (fun _ => 0) X :=
      closure_minimal (s := {X | u X < d} ∩ {X | Bd X ∧ c ≤ t.val X}) (t := {X | Bd X ∧ c - d ≤ dg (fun _ => 0) X})
        (fun Y ⟨l, b, h⟩ => ⟨b, by linarith [eq b, l.out]⟩) (Exact.closed (c - d))
        ((isOpen_lt cu continuous_const).inter_closure ⟨l, m⟩)
    have b := (key _ (lt_add_one _)).1
    exact ⟨b, le_of_forall_pos_le_add fun ε p => by linarith [eq b, (key (u X + ε) (by linarith)).2]⟩
  have p : HarderNarasimhanLattice.Pair (fun X : L.Sub α => Bd X) ⊥ ⊤ := ⟨Bd.bot, Bd.top, bot_le⟩
  exact ⟨_, H.step_mem p s, fun Y y => by linarith [H.le_h0 p y bot_le le_top (-s), H.h0_step p s]⟩

theorem Max.le {s s'} {t : Tilt 𝒟 L α} (h : t.Max s X) (h' : t.Max s' Y) (l : s < s') : Y ≤ X := by
  refine inf_eq_right.1 (eq_of_le_of_rk_le inf_le_right (le_of_mul_le_mul_left ?_ (sub_pos.2 l)))
  linear_combination t.val_super h.1 h'.1 + h.2 _ (Bd.sup h.1 h'.1) + h'.2 _ (Bd.inf h.1 h'.1) + s * rk_sup_add_inf X Y

/-- `spread t.D + 2 * t.a + |t.w|`, as used in `TestsBoundedBy.Tilt.bounded`, `TestsBoundedBy.IndexedApproximation.Final.both_le`. -/
def bound : ℝ := spread t.D + 2 * t.a + |t.w|

/-- Predicate for tilt used in `TestsBoundedBy.Tilt.bounded`, `TestsBoundedBy.Tilt.bounded_of`. -/
def Bounded (R : ℝ) : Prop := ∀ X, Bd X → t.val X ≤ R * rk X ∧ t.val X ≤ t.val ⊤ + R * (Nat.card α - rk X)

theorem bounded_of (H : ∀ X : L.Sub α, Bd X → dg t.D X ≤ R * rk X ∧ dg t.D X ≤ dg t.D (⊤ : L.Sub α) + R * (Nat.card α - rk X)) :
    t.Bounded (R + 2 * t.a + |t.w|) := fun X h => by
  have a b := rk_mono (inf_le_left : X ⊓ t.Z b ≤ _)
  have b b := rk_mono (inf_le_right : X ⊓ t.Z b ≤ _)
  have := rk_nonneg X
  have := sub_nonneg.2 (rk_le_card X)
  simp only [val, Fintype.sum_bool, top_inf_eq, rk_top]; constructor
  · linear_combination (H X h).1 + (t.a : ℝ) * (a true + a false) + rk X * le_abs_self t.w
  · linear_combination (H X h).2 + (t.a : ℝ) * (b true + b false + 2 * rk_le_card X) + (Nat.card α - rk X) * neg_le_abs t.w

theorem bounded [Exact L] : t.Bounded t.bound :=
  t.bounded_of fun X h => ⟨by simpa using Exact.err.dg_le_spread_add_mul_rk t.D h, Exact.err.subDegree_le_top_add_spread t.D h⟩

end Tilt

/-- Structure for tilt with fields including `ε`, `pos`, `s`, `n`. See `TestsBoundedBy.Cut.anti`. -/
structure Cut (t : Tilt 𝒟 L α) where
  /-- Field of `Cut` used by `TestsBoundedBy.Cut.J.μ_le`, `TestsBoundedBy.Cut.J.abs_μ`. -/
  ε : ℝ
  pos : 0 < ε
  /-- Field of `Cut` used by `TestsBoundedBy.Cut.J.s`. -/
  s : ℝ
  /-- Field of `Cut` used by `TestsBoundedBy.Cut.sum_eq`, `TestsBoundedBy.Cut.J`. -/
  n : ℕ
  /-- Field of `Cut` used by `TestsBoundedBy.Cut.anti`, `TestsBoundedBy.Cut.sum_eq`. -/
  P : ℕ → L.Sub α
  max (k : ℕ) : t.Max (s + k * ε) (P k)
  first : P 0 = ⊤
  last : P n = ⊥

variable {t : Tilt 𝒟 L α}

theorem Tilt.Max.exists_cut [Exact L] {s X} (h : t.Max s X) (p : 0 < ε) : ∃ c : Cut t, c.ε = ε ∧ ∃ k, c.P k = X := by
  classical
  obtain ⟨P, m, e⟩ : ∃ P : ℝ → L.Sub α, (∀ s, t.Max s (P s)) ∧ P s = X := by
    choose P m using t.exists_max
    exact ⟨fun u => if u = s then X else P u, fun u => by dsimp only; split <;> simp [*], by simp⟩
  obtain ⟨n, l⟩ := exists_nat_gt ((t.bound + |s|) / ε)
  rw [div_lt_iff₀ p] at l
  refine ⟨⟨ε, p, s - n * ε, 2 * n, fun k => P (s - n * ε + k * ε), fun _ => m _, ?_, ?_⟩, rfl, n, by simpa⟩
  · refine eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left (a := n * ε - s - t.bound) ?_ (by linarith [le_abs_self s]))
    have := (m (s - n * ε)).2 ⊤ Bd.top
    simp only [rk_top, Nat.cast_zero, zero_mul, add_zero] at this ⊢; linarith [(t.bounded _ (m (s - n * ε)).1).2]
  · rw [show s - n * ε + ↑(2 * n) * ε = s + n * ε by push_cast; ring]
    refine (eq_of_le_of_rk_le bot_le (le_of_mul_le_mul_left (a := n * ε + s - t.bound) ?_ (by linarith [neg_le_abs s]))).symm
    have := (m (s + n * ε)).2 ⊥ Bd.bot
    simp only [rk_bot, t.val_bot] at this ⊢; linarith [(t.bounded _ (m (s + n * ε)).1).1]

namespace Cut
variable (c : Cut t)

theorem anti : Antitone c.P := antitone_nat_of_succ_le fun k => (c.max k).le (c.max _) (by simp [c.pos])

/-- `{k : Fin c.n // c.P (k + 1) < c.P k}`, as used in `TestsBoundedBy.Cut.sum_μ`, `TestsBoundedBy.Cut.J.le_μ`. -/
def J : Type := {k : Fin c.n // c.P (k + 1) < c.P k}

instance : Fintype c.J := by classical exact Subtype.fintype _

variable {c} (j : c.J)

/-- `c.P j.1`, as used in `TestsBoundedBy.Cut.J.max_top`, `TestsBoundedBy.Cut.J.wt_mul`. -/
def J.top : L.Sub α := c.P j.1
/-- `c.P (j.1 + 1)`, as used in `TestsBoundedBy.Cut.J.max_bot`, `TestsBoundedBy.Cut.J.wt_mul`. -/
def J.bot : L.Sub α := c.P (j.1 + 1)
/-- `rk j.top - rk j.bot`, as used in `TestsBoundedBy.Cut.J.wt_pos`, `TestsBoundedBy.Cut.J.wt_mul`. -/
def J.wt : ℝ := rk j.top - rk j.bot
/-- `c.s + j.1 * c.ε`, as used in `TestsBoundedBy.Cut.J.le_μ`, `TestsBoundedBy.Cut.J.μ_le`. -/
def J.s : ℝ := c.s + j.1 * c.ε
/-- `(t.val j.top - t.val j.bot) / j.wt`, as used in `TestsBoundedBy.Cut.J.le_μ`, `TestsBoundedBy.Cut.J.μ_le`. -/
def J.μ : ℝ := (t.val j.top - t.val j.bot) / j.wt

theorem J.wt_pos : 0 < j.wt := sub_pos.2 (rk_strictMono j.2)
theorem J.wt_mul : j.wt * j.μ = t.val j.top - t.val j.bot := mul_div_cancel₀ _ j.wt_pos.ne'
theorem J.max_top : t.Max j.s j.top := c.max _
theorem J.max_bot : t.Max (j.s + c.ε) j.bot := by simpa [J.s, J.bot, add_mul, add_assoc] using c.max (j.1 + 1)

theorem J.le_μ : j.s ≤ j.μ := (le_div_iff₀ j.wt_pos).2 (by unfold J.wt; linarith [j.max_top.2 _ j.max_bot.1])
theorem J.μ_le : j.μ ≤ j.s + c.ε := (div_le_iff₀ j.wt_pos).2 (by unfold J.wt; linarith [j.max_bot.2 _ j.max_top.1])

theorem J.abs_μ (b : t.Bounded R) : |j.μ| ≤ R + c.ε := by
  have p := j.wt_pos
  have x := j.max_top.2 _ Bd.bot
  have y := j.max_bot.2 _ Bd.top
  simp only [J.wt, rk_top, rk_bot, t.val_bot] at p x y
  have u : j.s ≤ R := le_of_mul_le_mul_left (a := rk j.top) (by linarith [(b _ j.max_top.1).1]) (by linarith [rk_nonneg j.bot])
  have v : -R ≤ j.s + c.ε :=
    le_of_mul_le_mul_left (a := Nat.card α - rk j.bot) (by linarith [(b _ j.max_bot.1).2]) (by linarith [rk_le_card j.top])
  rw [abs_le]; constructor <;> linarith [j.le_μ, j.μ_le]

variable (c)

theorem sum_eq (F : ℕ → ℝ) (h : ∀ k, c.P (k + 1) = c.P k → F k = 0) : ∑ j : c.J, F j.1 = ∑ k ∈ .range c.n, F k := by
  rw [Finset.sum_range]
  exact Fintype.sum_of_injective (fun j : c.J => j.1) Subtype.val_injective _ _
    (fun k m => h k ((c.anti (Nat.le_succ _)).eq_of_not_lt fun l => m ⟨⟨k, l⟩, rfl⟩)) fun _ => rfl

theorem telescope (F : L.Sub α → ℝ) : ∑ j : c.J, (F j.top - F j.bot) = F ⊤ - F ⊥ :=
  (c.sum_eq (fun k => F (c.P k) - F (c.P (k + 1))) (by simp +contextual)).trans (by rw [Finset.sum_range_sub', c.first, c.last])

theorem sum_wt : ∑ j : c.J, j.wt = Nat.card α := (c.telescope rk).trans (by simp)
theorem sum_μ : ∑ j : c.J, j.wt * j.μ = t.val ⊤ := by simp only [J.wt_mul, c.telescope t.val]; simp

theorem sum_nonpos {F : L.Sub α → ℝ} (top : F ⊤ = 0) (bot : F ⊥ = 0) (h : ∀ k, F (c.P k) ≤ 0) : ∑ j : c.J, j.s * (F j.top - F j.bot) ≤ 0 := by
  refine (c.sum_eq (fun k => (c.s + k * c.ε) * (F (c.P k) - F (c.P (k + 1)))) (by simp +contextual)).trans_le ?_
  refine (Finset.sum_le_sum fun k _ => ?_).trans ((Finset.sum_range_sub' (fun k => (c.s + k * c.ε) * F (c.P k)) c.n).trans_le ?_)
  · push_cast; nlinarith [h (k + 1), c.pos]
  · simp [c.first, c.last, top, bot]

theorem abs_le_sum (F : L.Sub α → ℝ) (k) : |F (c.P k) - F ⊥| ≤ ∑ j : c.J, |F j.top - F j.bot| := by
  have := c.telescope fun X => F (X ⊓ c.P k)
  rw [top_inf_eq, bot_inf_eq] at this; rw [← this]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain l | l := le_or_gt k j.1
  · simp [J.top, J.bot, c.anti l, c.anti (Nat.le_succ_of_le l)]
  · simp [J.top, J.bot, c.anti l.le, c.anti l]

theorem exists_sum_posPart_le_val_sub (s : ℝ) : ∃ X, Bd X ∧ ∑ j : c.J, j.wt * Max.max (j.μ - s) 0 ≤ t.val X - s * rk X := by
  let d k := t.val (c.P k) - s * rk (c.P k)
  have key (n) : ∃ m, ∑ k ∈ .range n, Max.max (d k - d (k + 1)) 0 ≤ d m - d n := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rw [Finset.sum_range_succ]
      obtain l | l := le_or_gt 0 (d n - d (n + 1))
      · exact ih.imp fun m h => by rw [max_eq_left l]; linarith
      have : c.s + n * c.ε ≤ s := by
        by_contra! x; simp only [d] at l; nlinarith [(c.max n).2 _ (c.max (n + 1)).1, rk_mono (c.anti n.le_succ)]
      refine ⟨n + 1, ?_⟩
      rw [max_eq_right l.le, Finset.sum_eq_zero fun k m => max_eq_right ?_]; simp
      have x : c.s + ↑(k + 1) * c.ε ≤ s := le_trans (by have := c.pos; gcongr; simpa using m) this
      simp only [d]; nlinarith [(c.max (k + 1)).2 _ (c.max k).1, rk_mono (c.anti k.le_succ)]
  obtain ⟨m, h⟩ := key c.n
  rw [← c.sum_eq _ (by simp +contextual [d]), show d c.n = 0 by simp [d, c.last], sub_zero] at h
  refine ⟨_, (c.max m).1, le_trans (Finset.sum_le_sum fun j _ => le_of_eq ?_) h⟩
  rw [mul_max_of_nonneg _ _ j.wt_pos.le, mul_sub, j.wt_mul]; simp only [d, J.wt, J.top, J.bot]; congr 1 <;> ring

end Cut
end GaussianFoundations.TestsBoundedBy
