-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.OptimalRepresentatives
import GaussianModel.Foundations.Classes.DirectSums

namespace GaussianFoundations.Limit
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y Y' : L.Sub κ} {a m m' : ℝ}

section
variable [Ranked L] [Degrees L]

/-- Predicate for tame products used in `Limit.Low.sup`, `Limit.Low.tens`. -/
def Low (a m : ℝ) (X : L.Sub ι) : Prop := Bdl X ∧ ∀ Z, Bdl Z → ht (Z ⊔ X) ≤ ht Z + a * (rk (Z ⊔ X) - rk Z) + m
/-- Predicate for tame products used in `Limit.High.span`, `Limit.High.tens`. -/
def High (a m : ℝ) (X : L.Sub ι) : Prop := Bdl X ∧ ∀ Z, Bdl Z → ht (Z ⊓ X) ≤ ht Z + a * (rk Z - rk (Z ⊓ X)) + m

theorem Stable.low (h : Stable a m X) (b : Bdl X) : Low a m X := ⟨b, fun Z z => by
  have := h _ (Bdl.inf z b)
  rw [dist_of_le inf_le_right] at this
  linear_combination this + ht_sup_add_inf z b - a * rk_sup_add_inf Z X⟩

theorem Stable.high (h : Stable a m X) (b : Bdl X) : High a m X := ⟨b, fun Z z => by
  have := h _ (Bdl.sup z b)
  rw [dist_comm, dist_of_le le_sup_right] at this
  linear_combination this + ht_sup_add_inf z b + a * rk_sup_add_inf Z X⟩

theorem Low.stable {t} (h : Low a m X) (h' : High a m' X) (l : m + m' ≤ t) : Stable a t X := fun Z z => by
  have := h'.2 _ (Bdl.sup z h.1)
  rw [inf_eq_right.2 le_sup_right] at this
  rw [dist_eq_rk]; linear_combination this + h.2 Z z + l + a * rk_sup_add_inf Z X

theorem Low.sup (h : Low a m X) (h' : Low a m' X') : Low a (m + m') (X ⊔ X') :=
  ⟨Bdl.sup h.1 h'.1, fun Z z => by rw [← sup_assoc]; linarith [h.2 Z z, h'.2 _ (Bdl.sup z h.1)]⟩

theorem High.slopesNear (h : High a m X') : SlopesNear (fun _ => 0) X' X a m := fun Z z l _ => by
  have := h.2 Z z
  rw [inf_eq_right.2 l] at this; simp only [deg, vol_zero]; linarith

theorem Low.slopesNear (h : Low a m X) : SlopesNear (fun _ => 0) ⊥ X (-a) (m - ht X + a * rk X) := fun Z z _ l => by
  have := h.2 Z z
  rw [sup_eq_right.2 l] at this; simp only [deg, vol_zero, ht_bot, rk_bot]; linarith

end

variable [Tensor L] [Degrees L] [Invariant L] [PreModel₂ L] {S : Set Site}

theorem Low.tens (h : Low a m X) (k : Low a m Y) (x : On S X) (y : On Sᶜ Y) : Low (2 * a) ((Nat.card ι + Nat.card κ) * m) (X.tens Y) := by
  have b := Bdl.tens h.1 k.1
  have p : 0 ≤ m := by simpa using h.2 ⊤
  refine ⟨b, fun Z z => ?_⟩
  have s := (PreModel₂.slopes_tens _ _ (On S).bot x (On _).bot y Bdl.bot h.1 Bdl.bot k.1 bot_le bot_le).2 _ _ _ _ h.slopesNear k.slopesNear
    _ (Bdl.inf z b) (by simp) inf_le_right
  have d := PreModel₂.deg_tens (fun _ => 0) (fun _ => 0) x y h.1 k.1
  simp only [deg, add_zero, vol_zero, bot_tens, tens_bot, sup_idem, ht_bot, rk_bot] at s d
  linear_combination s - d + ht_sup_add_inf z b - 2 * a * (rk_sup_add_inf Z (X.tens Y) + Tensor.rk_tens x y) + m * (rk_le_card X + rk_le_card Y)

theorem High.span (t : High (2 * a) m' (X.tens Y)) (h : High a m X') (k : High a m Y') (x' : On S X') (x : On S X) (y' : On Sᶜ Y')
    (y : On Sᶜ Y) (bX : Bdl X) (bY : Bdl Y) (lX : X' ≤ X) (lY : Y' ≤ Y) :
    High (2 * a) (m' + (Nat.card ι + Nat.card κ) * m) (X'.tens Y ⊔ X.tens Y') := by
  have b := Bdl.sup (Bdl.tens h.1 bY) (Bdl.tens bX k.1)
  have l : X'.tens Y ⊔ X.tens Y' ≤ X.tens Y := sup_le (by gcongr) (by gcongr)
  have p : 0 ≤ m := by simpa using h.2 ⊥
  refine ⟨b, fun Z z => ?_⟩
  have z' := Bdl.inf z t.1
  have s := (PreModel₂.slopes_tens _ _ x' x y' y h.1 bX k.1 bY lX lY).2 _ _ _ _ h.slopesNear k.slopesNear
    _ (Bdl.sup z' b) le_sup_right (sup_le inf_le_right l)
  simp only [deg, add_zero, vol_zero] at s
  have e := ht_sup_add_inf z' b
  have r := rk_sup_add_inf (Z ⊓ X.tens Y) (X'.tens Y ⊔ X.tens Y')
  rw [inf_assoc, inf_eq_right.2 l] at e r
  linear_combination s + e + 2 * a * r + t.2 Z z + m * (rk_le_card X + rk_le_card Y + rk_nonneg X' + rk_nonneg Y')

theorem High.tens (h : High a m X) (k : High a m Y) (x : On S X) (y : On Sᶜ Y) (q : 0 ≤ a) :
    High (2 * a) (2 * ((Nat.card ι + Nat.card κ) * m)) (X.tens Y) := by
  have p : 0 ≤ m := by simpa using h.2 ⊥
  have bot {ι : Type} [Finite ι] : High a m (⊥ : L.Sub ι) := ⟨Bdl.bot, fun Z z => by have := ht_nonneg z; have := rk_nonneg Z; simp; positivity⟩
  have t := High.span (X := ⊤) (Y := ⊤) (m' := 0) (by simp [High]) (bot (ι := ι)) k (On S).bot (On _).top y (On _).top Bdl.top Bdl.top le_top le_top
  rw [bot_tens, bot_sup_eq] at t
  simpa [← two_mul] using t.span h bot x (On _).top (On _).bot y Bdl.top k.1 le_top bot_le

theorem Stable.span (h' : Stable a m X') (h : Stable a m X) (k' : Stable a m Y') (k : Stable a m Y) (q : 0 ≤ a) (x' : On S X') (x : On S X)
    (y' : On Sᶜ Y') (y : On Sᶜ Y) (bX' : Bdl X') (bX : Bdl X) (bY' : Bdl Y') (bY : Bdl Y) (lX : X' ≤ X) (lY : Y' ≤ Y) :
    Stable (2 * a) (5 * (Nat.card ι + Nat.card κ) * m) (X'.tens Y ⊔ X.tens Y') :=
  (((h'.low bX').tens (k.low bY) x' y).sup ((h.low bX).tens (k'.low bY') x y')).stable
    (((h.high bX).tens (k.high bY) x y q).span (h'.high bX') (k'.high bY') x' x y' y bX bY lX lY) (by linarith)

open Filter in
theorem Best.span {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} {c L'} [∀ n, Tensor (L n)] [∀ n, Degrees (L n)] [∀ n, Invariant (L n)]
    [∀ n, PreModel₂ (L n)] [Ranked L'] [Degrees L'] {Λ : Limit 𝒰 L c L'} {X' X Y' Y} {A' A : L'.Sub ι} {B' B : L'.Sub κ}
    (h' : Λ.Best X' A') (h : Λ.Best X A) (k' : Λ.Best Y' B') (k : Λ.Best Y B) (x' : ∀ n, On S (X' n)) (x : ∀ n, On S (X n))
    (y' : ∀ n, On Sᶜ (Y' n)) (y : ∀ n, On Sᶜ (Y n)) (lX : ∀ n, X' n ≤ X n) (lY : ∀ n, Y' n ≤ Y n) :
    Λ.Best (fun n => (X' n).tens (Y n) ⊔ (X n).tens (Y' n)) (A'.tens B ⊔ A.tens B') := by
  refine ((h'.lim.tens k.lim).sup (h.lim.tens k'.lim)).best_of_stable
    (fun n => Bdl.sup (Bdl.tens (h'.bdl n) (k.bdl n)) (Bdl.tens (h.bdl n) (k'.bdl n))) fun ε e => ?_
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (5 * (Nat.card ι + Nat.card κ))
  obtain ⟨a, q, s⟩ := ((eventually_ge_atTop 0).and <| (h'.stable d).and <| (h.stable d).and <| (k'.stable d).and (k.stable d)).exists
  refine ⟨2 * a, by positivity, ?_⟩
  filter_upwards [s.1, s.2.1, s.2.2.1, s.2.2.2] with n s' s t' t Z z
  have := Λ.pos n
  linear_combination s'.span s t' t (by positivity) (x' n) (x n) (y' n) (y n) (h'.bdl n) (h.bdl n) (k'.bdl n) (k.bdl n) (lX n) (lY n) Z z + c n * l

end GaussianFoundations.Limit
