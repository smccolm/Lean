-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.Degree
import GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology

theorem Reduction.le_chord {g : ℝ → ℝ} (m : Monotone g) (h : ∀ x y δ, x ≤ y → 0 ≤ δ → g (x + δ) - g x ≤ g (y + δ) - g y) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : g s - g 0 ≤ s * (g 1 - g 0) := by
  have step {δ : ℝ} (p : 0 ≤ δ) (n k : ℕ) (l : k ≤ n) : g (k * δ) - g 0 ≤ k * (g (n * δ + δ) - g (n * δ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h (k * δ) (n * δ) δ (by gcongr; omega) p
      push_cast; rw [add_one_mul _ δ]; linarith [ih (by omega)]
  have chord {δ : ℝ} (p : 0 ≤ δ) (n k : ℕ) (l : k ≤ n) : n * (g (k * δ) - g 0) ≤ k * (g (n * δ) - g 0) := by
    induction n, l using Nat.le_induction with
    | base => rfl
    | succ n l ih => push_cast; rw [add_one_mul _ δ]; linarith [step p n k l]
  refine ge_of_tendsto (((tendsto_nat_ceil_mul_div_atTop h0).comp tendsto_natCast_atTop_atTop).mul_const _) ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  have p : (0 : ℝ) < n := mod_cast p
  have := chord (inv_nonneg.2 p.le) n ⌈s * n⌉₊ (Nat.ceil_le.2 (mul_le_of_le_one_left p.le h1))
  rw [mul_inv_cancel₀ p.ne'] at this
  rw [Function.comp_apply, div_mul_eq_mul_div, le_div_iff₀' p]
  refine le_trans ?_ this
  gcongr; exact m ((le_mul_inv_iff₀ p).2 (Nat.le_ceil _))

variable {L : Lin} [Ranked L] [Degrees L] {ι κ : Type} {β : Type*} [Finite ι] [Finite κ] {U V V' : L.Div}

theorem Reduction.inf_sum_eq_zero {s : Finset β} {V : β → L.Div} (p : 0 ≤ U) (h : ∀ a ∈ s, U ⊓ V a = 0) : U ⊓ ∑ a ∈ s, V a = 0 := by
  refine Finset.sum_induction V (U ⊓ · = 0) (fun A B a b => ?_) (inf_eq_right.2 p) h
  ext p
  have a := congrArg (·.1 p) a
  have b := congrArg (·.1 p) b
  simp at a b ⊢; grind

section
variable (f : Mat ι κ) (X : L.Sub ι)

@[fun_prop] theorem continuous_lenAt (V : L.Div) : Continuous (lenAt V f) := ((continuous_vol _).comp (continuous_map _)).neg

@[simp] theorem lenAt_zero : lenAt 0 f X = 0 := by simp [lenAt, Sum.elim_lam_const_lam_const]

theorem lenAt_mono (h : V ≤ V') : lenAt V f X ≤ lenAt V' f X := neg_le_neg (vol_mono (by simp [h]) _)
theorem lenAt_nonneg (h : 0 ≤ V) : 0 ≤ lenAt V f X := by simpa using lenAt_mono f X h

theorem lenAt_add_sub_mono (h : V ≤ V') (p : 0 ≤ U) : lenAt (V + U) f X - lenAt V f X ≤ lenAt (V' + U) f X - lenAt V' f X := by
  let D (V : L.Div) : ι ⊕ κ → L.Div := Sum.elim (fun _ => 0) fun _ => -V
  have := vol_sup_add_inf (fun i => D (V' + U) i + (V' - V)) (D V) (X.map (.pair (1 : Mat ι ι) f))
  have h' := sub_nonneg.2 h
  have e : -(V' + U) + (V' - V) = -(V + U) := by abel
  have e' : -V' + (V' - V) = -V := by abel
  have l : -(V + U) ≤ -V := neg_le_neg (le_add_of_nonneg_right p)
  rw [show (fun i => D (V' + U) i + (V' - V)) ⊔ D V = fun i => D V' i + (V' - V) by
      ext1 (_ | _) <;> simp only [D, Pi.sup_apply, Sum.elim_inl, Sum.elim_inr, zero_add, sup_eq_left, sup_eq_right, e, e', h', l],
    show (fun i => D (V' + U) i + (V' - V)) ⊓ D V = D (V + U) by
      ext1 (_ | _) <;> simp only [D, Pi.inf_apply, Sum.elim_inl, Sum.elim_inr, zero_add, inf_eq_left, inf_eq_right, e, h', l],
    vol_add, vol_add] at this
  unfold lenAt; linarith

theorem le_lenAt_add (h : 0 ≤ V) (h' : 0 ≤ V') : lenAt V f X + lenAt V' f X ≤ lenAt (V + V') f X := by
  simpa [le_sub_iff_add_le'] using lenAt_add_sub_mono f X h h'

theorem lenAt_sup_add_inf (V V' : L.Div) : lenAt (V ⊔ V') f X + lenAt (V ⊓ V') f X = lenAt V f X + lenAt V' f X := by
  let D (V : L.Div) : ι ⊕ κ → L.Div := Sum.elim (fun _ => 0) fun _ => -V
  have h := vol_sup_add_inf (D V) (D V') (X.map (.pair (1 : Mat ι ι) f))
  rw [show D V ⊔ D V' = D (V ⊓ V') by ext1 (_ | _) <;> simp [D, neg_inf],
    show D V ⊓ D V' = D (V ⊔ V') by ext1 (_ | _) <;> simp [D, neg_sup]] at h
  have := lenAt_add_sub_mono f X (inf_le_left (a := V) (b := V')) (sub_nonneg.2 (inf_le_right (a := V) (b := V')))
  rw [add_sub_cancel, ← add_sub_assoc, ← inf_add_sup V V', add_sub_cancel_left] at this
  unfold lenAt at *; linarith

theorem lenAt_add (h : V ⊓ V' = 0) : lenAt (V + V') f X = lenAt V f X + lenAt V' f X := by
  rw [← lenAt_sup_add_inf, ← inf_add_sup V V', h]; simp

theorem lenAt_sum {s : Finset β} {V : β → L.Div} (p : ∀ a ∈ s, 0 ≤ V a) (h : (s : Set β).Pairwise fun a b => V a ⊓ V b = 0) :
    lenAt (∑ a ∈ s, V a) f X = ∑ a ∈ s, lenAt (V a) f X := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    rw [Finset.sum_cons, Finset.sum_cons, lenAt_add, ih (fun b m => p b (by simp [m])) (h.mono (by simp))]
    exact Reduction.inf_sum_eq_zero (p a (by simp)) fun b m => h (by simp) (by simp [m]) (by grind)

theorem lenAt_add_smul_le (U : L.Div) (h : 0 ≤ V) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    lenAt (U + s • V) f X - lenAt U f X ≤ s * (lenAt (U + V) f X - lenAt U f X) := by
  have m {x y : ℝ} (l : x ≤ y) : x • V ≤ y • V := fun p => mul_le_mul_of_nonneg_right l (h p)
  simpa using Reduction.le_chord (g := fun t => lenAt (U + t • V) f X) (fun x y l => lenAt_mono f X (add_le_add le_rfl (m l)))
    (fun x y δ l p => by
      simpa only [add_smul, add_assoc] using lenAt_add_sub_mono f X (add_le_add (le_refl U) (m l)) (zero_smul ℝ V ▸ m p)) h0 h1

theorem lenAt_smul_le (h : 0 ≤ V) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : lenAt (s • V) f X ≤ s * lenAt V f X := by
  simpa using lenAt_add_smul_le f X 0 h h0 h1

omit [Ranked L] [Degrees L] in
theorem Reduction.graph_inf_ker : X.map (.pair (1 : Mat ι ι) f) ⊓ ker .snd = (X ⊓ ker f).prod ⊥ := by
  rw [← map_inf_comap, ← map_inl]; ext; simp; grind

theorem lenAt_sub_le (h : V ≤ V') : lenAt V' f X - lenAt V f X ≤ (ddeg V' - ddeg V) * rk (X.map f) := by
  have := vol_sub_sub_le (D := Sum.elim (fun _ : ι => 0) fun _ : κ => -V') (D' := Sum.elim (fun _ => 0) fun _ => -V) (U := 0) (V := V' - V)
    (by simp [h]) (by simp [h, neg_add_eq_sub]) (X.map (.pair (1 : Mat ι ι) f)) (X.map (.pair (1 : Mat ι ι) f) ⊓ ker .snd)
  have r := rk_exact .snd (X.map (.pair (1 : Mat ι ι) f))
  rw [show (X.map (.pair (1 : Mat ι ι) f)).map .snd = X.map f by ext; simp] at r
  rw [excess_of_ge₂ inf_le_left, ← r, add_sub_cancel_left, Reduction.graph_inf_ker] at this
  simp only [vol_prod, vol_bot, map_sub, map_zero] at this
  unfold lenAt; linarith

theorem lenAt_le (h : 0 ≤ V) : lenAt V f X ≤ ddeg V * rk (X.map f) := by simpa using lenAt_sub_le f X h

theorem lenAt_liouville (V : L.Div) {X : L.Sub ι} (h : Bdl X) :
    ddeg V * rk (X.map f) - lenAt V f X ≤ ht X - ht (X ⊓ ker f) - ht (X.map f) := by
  have := deg_exact (.snd (D := fun _ : ι => (0 : L.Div)) (E := fun _ : κ => -V)) (Bdl.map (f := .pair (1 : Mat ι ι) f) h)
  rw [show (X.map (.pair (1 : Mat ι ι) f)).map .snd = X.map f by ext; simp, Reduction.graph_inf_ker, deg_prod _ _ (by in_class) Bdl.bot,
    deg_bot, deg_const, deg_const, deg, ht_map_eq .fst h (by simp), map_zero, map_neg] at this
  unfold lenAt; linarith

theorem lenAt_neutral (p : 0 ≤ V) {X : L.Sub ι} (h : Neutral X) : lenAt V f X = ddeg V * rk (X.map f) := by
  have := h.1
  linarith [lenAt_le f X p, lenAt_liouville f V h.1, h.2, ht_nonneg (X := X ⊓ ker f) (by in_class), ht_nonneg (X := X.map f) (by in_class)]

end

variable (X Y : L.Sub ι)

theorem mul_distAt (h : 0 ≤ V) : ddeg V * distAt V X Y = 2 * lenAt V (.fst + .snd) (X.prod Y) - ddeg V * (rk X + rk Y) := by
  by_cases e : ddeg V = 0
  · have := lenAt_le (.fst + .snd) (X.prod Y) h
    rw [e] at this ⊢; linarith [lenAt_nonneg (.fst + .snd) (X.prod Y) h]
  · rw [distAt]; field

theorem mul_dist_sub_distAt (h : 0 ≤ V) :
    ddeg V * (dist X Y - distAt V X Y) = 2 * (ddeg V * rk ((X.prod Y).map (.fst + .snd)) - lenAt V (.fst + .snd) (X.prod Y)) := by
  rw [mul_sub, mul_distAt X Y h, ← Lin.Sub.sup_eq_map, rk_sup_eq_dist]; ring

@[fun_prop] theorem continuous_distAt {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (V : L.Div) (c : Continuous X)
    (c' : Continuous Y) : Continuous fun t => distAt V (X t) (Y t) := by unfold distAt; fun_prop

theorem distAt_smul_mono (h : 0 ≤ V) {s t : ℝ} (p : 0 < s) (l : s ≤ t) : distAt (s • V) X Y ≤ distAt (t • V) X Y := by
  have q := p.trans_le l
  have := lenAt_smul_le (V := t • V) (.fst + .snd) (X.prod Y) (fun x => mul_nonneg q.le (h x)) (div_pos p q).le ((div_le_one q).2 l)
  rw [smul_smul, div_mul_cancel₀ _ q.ne'] at this
  have n := divisor_degree_nonneg h
  simp only [distAt, map_smul, smul_eq_mul, ← div_div]
  gcongr ?_ / _ - _ - _
  rw [div_le_iff₀ p]; linear_combination 2 * this

theorem le_mul_distAt_add (h : 0 ≤ V) (h' : 0 ≤ V') :
    ddeg V * distAt V X Y + ddeg V' * distAt V' X Y ≤ ddeg (V + V') * distAt (V + V') X Y := by
  rw [mul_distAt X Y h, mul_distAt X Y h', mul_distAt X Y (add_nonneg h h'), map_add]
  linarith [le_lenAt_add (.fst + .snd) (X.prod Y) h h']

theorem mul_distAt_add (h : V ⊓ V' = 0) : ddeg (V + V') * distAt (V + V') X Y = ddeg V * distAt V X Y + ddeg V' * distAt V' X Y := by
  obtain ⟨p, q⟩ := le_inf_iff.1 h.ge
  rw [mul_distAt X Y p, mul_distAt X Y q, mul_distAt X Y (add_nonneg p q), map_add, lenAt_add _ _ h]; ring

theorem mul_distAt_sum {s : Finset β} {V : β → L.Div} (p : ∀ a ∈ s, 0 ≤ V a) (h : (s : Set β).Pairwise fun a b => V a ⊓ V b = 0) :
    ddeg (∑ a ∈ s, V a) * distAt (∑ a ∈ s, V a) X Y = ∑ a ∈ s, ddeg (V a) * distAt (V a) X Y := by
  rw [mul_distAt X Y (Finset.sum_nonneg p), Finset.sum_congr rfl fun a m => mul_distAt X Y (p a m), lenAt_sum _ _ p h]
  simp [Finset.mul_sum, Finset.sum_mul]

theorem mul_dist_sub_distAt_mono (p : 0 ≤ V) (h : V ≤ V') :
    ddeg V * (dist X Y - distAt V X Y) ≤ ddeg V' * (dist X Y - distAt V' X Y) := by
  rw [mul_dist_sub_distAt X Y p, mul_dist_sub_distAt X Y (p.trans h)]; linarith [lenAt_sub_le (.fst + .snd) (X.prod Y) h]

theorem mul_distAt_le (p : 0 ≤ V) : ddeg V * distAt V X Y ≤ ddeg V * dist X Y := by
  simpa [mul_sub] using mul_dist_sub_distAt_mono X Y le_rfl p

variable {X Y}

theorem distAt_liouville (p : 0 ≤ V) (h : Bdl X) (h' : Bdl Y) : ddeg V * (dist X Y - distAt V X Y) ≤ 2 * ht X + 2 * ht Y := by
  rw [mul_dist_sub_distAt X Y p]
  linarith [lenAt_liouville (.fst + .snd) V (Bdl.prod h h'), ht_prod h h', ht_nonneg (X := X.prod Y ⊓ ker (.fst + .snd)) (by in_class),
    ht_nonneg (X := (X.prod Y).map (.fst + .snd)) (by in_class)]

theorem sum_distAt_liouville {s : Finset β} {V : β → L.Div} (p : ∀ a ∈ s, 0 ≤ V a) (d : (s : Set β).Pairwise fun a b => V a ⊓ V b = 0)
    (h : Bdl X) (h' : Bdl Y) : ∑ a ∈ s, ddeg (V a) * (dist X Y - distAt (V a) X Y) ≤ 2 * ht X + 2 * ht Y := by
  have := distAt_liouville (Finset.sum_nonneg p) h h'
  rw [mul_sub, mul_distAt_sum X Y p d] at this
  simpa [mul_sub, Finset.sum_mul] using this

section
variable {L : Lin} [Sited L] [Degrees L] [Invariant L] (g : Equiv.Perm Site) (V : L.Div) (X Y : L.Sub ι)

@[simp] theorem lenAt_perm (f : Mat ι κ) : lenAt V f (perm g X) = lenAt V f X := by rw [lenAt, ← Hom.map_map, vol_perm, lenAt]
@[simp] theorem distAt_perm : distAt V (perm g X) (perm g Y) = distAt V X Y := by
  rw [distAt, ← Lax.map_prod, lenAt_perm, distAt, Emb.rk_eq, Emb.rk_eq]

end
end GaussianFoundations
