-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.Tilt
import GaussianModel.Foundations.ChargedBits.ApproximateActions

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub
variable {𝒟 : Divisors} {L : Lin} [Sited L] [Deg 𝒟 L] {κ α : Type} [Finite κ] [Finite α]

/-- Construction for product slopes used in `TestsBoundedBy.IndexedApproximation.Final.both_le`, `TestsBoundedBy.IndexedApproximation.Final.both_named_le`. -/
def Tilt.both (u : Tilt 𝒟 L κ) (t : Tilt 𝒟 L α) (U : L.Sub (κ × α)) : ℝ :=
  (t.right u.D).val U + u.a * ∑ b, rk (U ⊓ (u.Z b).left α) + u.w * rk U

variable (L) in
/-- Conditions for product slopes with fields `rk_tens`, `both_le`. See `TestsBoundedBy.rk_corner`. -/
class Pure : Prop where
  rk_tens {κ α : Type} [Finite κ] [Finite α] {S} {Y : L.Sub κ} {X : L.Sub α} : On S Y → On Sᶜ X → rk (Y.tens X) = rk Y * rk X
  both_le {κ α : Type} [Finite κ] [Finite α] (u : Tilt 𝒟 L κ) (t : Tilt 𝒟 L α) {S U} (h : ℝ → ℝ) (M : ℝ) : (∀ b, On S (u.Z b)) →
    (∀ b, On Sᶜ (t.Z b)) → Bd U → (∀ μ, |μ| ≤ t.bound + 1 → ∀ Y, Bd Y → u.val Y + μ * rk Y ≤ h μ) →
      (∀ c : Cut t, ∑ j : c.J, j.wt * h j.μ ≤ M) → u.both t U ≤ M

/-- Conditions for product slopes with fields including `on'`, `on`, `bd'`, `bd`. See `TestsBoundedBy.rk_corner`. -/
structure Quot (S : Set Site) (Y' Y : L.Sub κ) : Prop where
  on' : On S Y'
  on : On S Y
  bd' : Bd Y'
  bd : Bd Y
  le : Y' ≤ Y

/-- Predicate for product slopes used in `TestsBoundedBy.near_tens`, `TestsBoundedBy.Quot.exists_near`. -/
def Near (E : κ → 𝒟.group) (Y' Y : L.Sub κ) (b m : ℝ) : Prop := ∀ V, Bd V → Y' ≤ V → V ≤ Y → dg E V - dg E Y' ≤ b * (rk V - rk Y') + m

/-- Construction for product slopes used in `TestsBoundedBy.exists_weight_bound₂`. -/
def heavy (E : κ → 𝒟.group) (Y' Y : L.Sub κ) (A : NNReal) (w : ℝ) : Tilt 𝒟 L κ := ⟨E, fun b => cond b Y' Y, A, w - A⟩

variable [Exact L] {S : Set Site} {E : κ → 𝒟.group} {D : α → 𝒟.group} {Y' Y : L.Sub κ} {X' X : L.Sub α} {a b m : ℝ}

theorem exists_weight_bound₂ (E) (y : Quot S Y' Y) (p : 0 < m) (w R : ℝ) : ∃ A, ∀ μ, |μ| ≤ R → ∀ V, Bd V → ∃ Z, Bd Z ∧ Y' ≤ Z ∧ Z ≤ Y ∧
    (heavy E Y' Y A w).val V + μ * rk V ≤ A * rk Y' + dg E Z + (w + μ) * rk Z + m := by
  obtain ⟨A, a, H⟩ := exists_stable E y.bd (half_pos p)
  obtain ⟨A', a', H'⟩ := exists_stable E y.bd' (half_pos p)
  obtain ⟨N, l⟩ := exists_nat_ge (A + A' + |w| + R)
  refine ⟨N, fun μ h V v => ⟨V ⊓ Y ⊔ Y', Bd.sup (Bd.inf v y.bd) y.bd', le_sup_right, sup_le inf_le_right y.le, ?_⟩⟩
  have d := subDegree_supermodular E (Bd.inf v y.bd) y.bd'
  have r := rk_sup_add_inf (V ⊓ Y) Y'
  rw [inf_assoc, inf_eq_right.2 y.le] at d r
  specialize H _ (Bd.sup v y.bd); specialize H' _ (Bd.inf v y.bd')
  rw [dist_comm, dist_of_le le_sup_right] at H; rw [dist_of_le inf_le_right] at H'
  have x := mul_le_mul_of_nonneg_left (rk_mono (inf_le_left : V ⊓ Y ≤ _)) (a := N - A - w - μ) (by linarith [le_abs_self w, le_abs_self μ])
  have x' := mul_le_mul_of_nonneg_left (rk_mono (inf_le_right : V ⊓ Y' ≤ _)) (a := N - A' + w + μ) (by linarith [neg_le_abs w, neg_le_abs μ])
  simp only [heavy, Tilt.val, Fintype.sum_bool, cond, NNReal.coe_natCast]
  linear_combination d + subDegree_supermodular E v y.bd + H + H' + x + x' - (w + μ) * r + A * rk_sup_add_inf V Y

theorem Quot.exists_near (y : Quot S Y' Y) (E) (p : 0 < m) : ∃ b, Near E Y' Y b m :=
  (exists_stable E y.bd' p).imp fun b h V v l _ => by have := h.2 V v; rw [dist_comm, dist_of_le l] at this; linarith

theorem le_of_forall_mul {x y C : ℝ} (h : ∀ m > 0, x ≤ y + C * m) : x ≤ y :=
  le_of_forall_pos_le_add fun ε p => let ⟨m, p, l⟩ := exists_pos_mul_lt p C; by linarith [h m p]

variable [Pure L] (y : Quot S Y' Y) (x : Quot Sᶜ X' X)
include x y

theorem subDegree_le_of_near (p : 0 < m) (hb : Near E Y' Y b m) (ha : Near D X' X a m) {V} (v : Bd V) (lo : Y'.tens X ⊔ Y.tens X' ≤ V) (hi : V ≤ Y.tens X) :
    dg (fun p => E p.1 + D p.2) V ≤ dg (fun p => E p.1 + D p.2) (Y'.tens X) + (rk Y - rk Y') * dg D X' + (dg E Y - dg E Y') * rk X' +
      (b + a) * (rk V - rk Y' * rk X - (rk Y - rk Y') * rk X') + (3 * Nat.card α + 2 * (rk Y - rk Y')) * m := by
  obtain rfl | lt := y.le.eq_or_lt
  · simp [hi.antisymm (le_sup_left.trans lo), Pure.rk_tens 𝒟 y.on x.on, p]
  have F := sub_pos.2 (rk_strictMono lt)
  obtain ⟨A', -, H⟩ := exists_stable E y.bd p
  obtain ⟨B, r, B0, BA, r0, rF, e⟩ : ∃ B r, 0 < B ∧ b + A' ≤ B ∧ 0 ≤ r ∧ 0 ≤ rk Y - rk Y' - r ∧ r * B = b * (rk Y - rk Y') + m - (dg E Y - dg E Y') := by
    obtain ⟨B, l⟩ := exists_gt (0 ⊔ (b + A') ⊔ (b * (rk Y - rk Y') + m - (dg E Y - dg E Y')) / (rk Y - rk Y'))
    simp only [sup_lt_iff] at l
    exact ⟨B, _, l.1.1, l.1.2.le, div_nonneg (sub_nonneg.2 (hb Y y.bd y.le le_rfl)) l.1.1.le,
      sub_nonneg.2 ((div_le_comm₀ F l.1.1).1 l.2.le), div_mul_cancel₀ _ l.1.1.ne'⟩
  obtain ⟨T, ht⟩ := exists_weight_bound₂ D x p (-(b + a)) (B + |b|)
  obtain ⟨A, hu⟩ := exists_weight_bound₂ E y p 0 ((heavy D X' X T (-(b + a))).bound + 1)
  have key := Pure.both_le (heavy E Y' Y A 0) (heavy D X' X T (-(b + a)))
    (fun μ => A * rk Y' + dg E Y' + 3 * m + rk Y' * μ + (rk Y - rk Y' - r) * max (μ - (0 - b)) 0 + r * max (μ - (B - b)) 0)
    ((A * rk Y' + dg E Y' + 3 * m) * Nat.card α + rk Y' * (heavy D X' X T (-(b + a))).val ⊤ +
      (rk Y - rk Y') * ((T - a) * rk X' + dg D X' + 2 * m) - r * B * rk X')
    (Bool.forall_bool.2 ⟨y.on, y.on'⟩) (Bool.forall_bool.2 ⟨x.on, x.on'⟩) (Bd.sup v (Bd.left y.bd')) (fun μ l V v => ?_) fun c => ?_
  · have d := subDegree_supermodular (fun p => E p.1 + D p.2) v (Bd.left y.bd')
    have k := rk_sup_add_inf V (Y'.left α)
    have i : V ⊓ Y'.left α = Y'.tens X := le_antisymm (fun _ h => ⟨h.2, (hi h.1).2⟩) (le_inf (le_sup_left.trans lo) inf_le_left)
    rw [i] at d k; rw [subDegree_left _ _ y.bd'] at d; rw [Pure.rk_tens 𝒟 y.on' x.on, rk_left] at k
    have s : rk V ≤ rk ((V ⊔ Y'.left α) ⊓ X.right κ) := rk_mono (le_inf le_sup_left (hi.trans inf_le_right))
    have s' : rk (Y.tens X') ≤ rk ((V ⊔ Y'.left α) ⊓ X'.right κ) := rk_mono (le_inf (le_sup_of_le_left (le_sup_right.trans lo)) inf_le_right)
    rw [Pure.rk_tens 𝒟 y.on x.on'] at s'
    simp only [Tilt.both, heavy, Tilt.val, Tilt.right, Fintype.sum_bool, cond, top_inf_eq, rk_top, rk_left, inf_eq_right.2 (le_sup_right : Y'.left α ≤ V ⊔ _),
      inf_eq_left.2 (sup_le (hi.trans inf_le_left) (left_mono y.le))] at key
    linear_combination key + d + (T : ℝ) * (s + s') + (b + a + T) * k - rk X' * e + mul_nonneg p.le (rk_nonneg X')
  · obtain ⟨Z, z, l, l', h⟩ := hu μ l V v
    have u := le_max_left (μ - (0 - b)) 0; have u' := le_max_right (μ - (0 - b)) 0
    have w := le_max_left (μ - (B - b)) 0; have w' := le_max_right (μ - (B - b)) 0
    obtain k | k := le_total (rk Z) (rk Y - r)
    · have := sub_nonneg.2 (rk_mono l)
      linear_combination h + hb Z z l l' + (rk Z - rk Y') * u + mul_le_mul_of_nonneg_left k u' + r * w' + p
    · specialize H Z z; rw [dist_of_le l'] at H
      have := sub_nonneg.2 (rk_mono l'); have := sub_nonneg.2 k
      linear_combination h + H + (rk Y - rk Z) * BA + e + (rk Y - rk Y' - r) * u + (rk Z - (rk Y - r)) * w + mul_le_mul_of_nonneg_left (rk_mono l') w'
  · have ramp s (l : 0 ≤ s) (l' : s ≤ B) : ∑ j : c.J, j.wt * max (j.μ - (s - b)) 0 ≤ (T - a - s) * rk X' + dg D X' + 2 * m := by
      obtain ⟨V, v, k⟩ := c.exists_sum_posPart_le_val_sub (s - b)
      obtain ⟨Z, z, u, u', h⟩ := ht (b - s) (by grw [abs_sub, abs_of_nonneg l]; linarith) V v
      linear_combination k + h + ha Z z u u' + s * rk_mono u
    simp only [mul_add (Cut.J.wt _), mul_left_comm (Cut.J.wt _), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, c.sum_wt, c.sum_μ]
    linear_combination (rk Y - rk Y' - r) * ramp 0 le_rfl B0.le + r * ramp B B0.le le_rfl

omit [Exact L] in
theorem rk_corner : rk (Y'.tens X ⊔ Y.tens X') = rk Y' * rk X + (rk Y - rk Y') * rk X' := by
  have := rk_sup_add_inf (Y'.tens X) (Y.tens X')
  rw [← tens_inf, inf_eq_left.2 y.le, inf_eq_right.2 x.le, Pure.rk_tens 𝒟 y.on' x.on, Pure.rk_tens 𝒟 y.on x.on', Pure.rk_tens 𝒟 y.on' x.on'] at this
  linarith

variable (E D)

theorem subDegree_tens_sup_tens_le : dg (fun p => E p.1 + D p.2) (Y'.tens X ⊔ Y.tens X') ≤
    dg (fun p => E p.1 + D p.2) (Y'.tens X) + (rk Y - rk Y') * dg D X' + (dg E Y - dg E Y') * rk X' :=
  le_of_forall_mul (C := 3 * Nat.card α + 2 * (rk Y - rk Y')) fun m p => by
    simpa [rk_corner y x] using subDegree_le_of_near y x p (y.exists_near E p).choose_spec (x.exists_near D p).choose_spec
      (Bd.sup (Bd.tens y.bd' x.bd) (Bd.tens y.bd x.bd')) le_rfl (sup_le (tens_mono y.le le_rfl) (tens_mono le_rfl x.le))

omit x y in
theorem subDegree_tens (o : On S Y) (o' : On Sᶜ X) (y : Bd Y) (x : Bd X) : dg (fun p => E p.1 + D p.2) (Y.tens X) = rk X * dg E Y + rk Y * dg D X := by
  have a := subDegree_tens_sup_tens_le E D ⟨Class.bot _, o, Bd.bot, y, bot_le⟩ ⟨o', Class.top _, x, Bd.top, le_top⟩
  have b := subDegree_tens_sup_tens_le E D ⟨o, Class.top _, y, Bd.top, le_top⟩ ⟨o', Class.top _, x, Bd.top, le_top⟩
  have c := subDegree_supermodular (fun p => E p.1 + D p.2) (Bd.left y) (Bd.right x)
  rw [degree_right_eq _ _ x, ← tens] at c
  simp at a b; linarith

theorem subDegree_tens_sup_tens : dg (fun p => E p.1 + D p.2) (Y'.tens X ⊔ Y.tens X') =
    dg (fun p => E p.1 + D p.2) (Y'.tens X) + (rk Y - rk Y') * dg D X' + (dg E Y - dg E Y') * rk X' := by
  have := subDegree_supermodular (fun p => E p.1 + D p.2) (Bd.tens y.bd' x.bd) (Bd.tens y.bd x.bd')
  rw [← tens_inf, inf_eq_left.2 y.le, inf_eq_right.2 x.le, subDegree_tens E D y.on x.on' y.bd x.bd', subDegree_tens E D y.on' x.on' y.bd' x.bd'] at this
  linarith [subDegree_tens_sup_tens_le E D y x]

theorem near_tens (hb : Near E Y' Y b 0) (ha : Near D X' X a 0) : Near (fun p => E p.1 + D p.2) (Y'.tens X ⊔ Y.tens X') (Y.tens X) (b + a) 0 :=
  fun V v lo hi => by
    have := le_of_forall_mul fun m p => subDegree_le_of_near (E := E) (D := D) (a := a) (b := b) y x p (fun V v l u => by linarith [hb V v l u])
      (fun V v l u => by linarith [ha V v l u]) v lo hi
    rw [subDegree_tens_sup_tens E D y x, rk_corner y x]; linarith

end GaussianFoundations.TestsBoundedBy
