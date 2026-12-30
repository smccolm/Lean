-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.ConvexAnalysis

noncomputable section
namespace GaussianFoundations
open Filter Topology

/-- Closure, rank and degree laws for the lattice used in the slope filtration. -/
structure HarderNarasimhanLattice {α : Type*} [Lattice α] (P : α → Prop) (r d : α → ℝ) : Prop where
  sup {x y} : P x → P y → P (x ⊔ y)
  inf {x y} : P x → P y → P (x ⊓ y)
  mono {x y} : P x → P y → x ≤ y → r x ≤ r y
  modular {x y} : P x → P y → r (x ⊔ y) + r (x ⊓ y) = r x + r y
  supermodular {x y} : P x → P y → d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)
  torsion {x y} : P x → P y → x < y → r x = r y → d x < d y
  bounded {b} : P b → ∃ C, ∀ x, P x → x ≤ b → d x ≤ C

namespace HarderNarasimhanLattice
variable {α β γ : Type*} [Lattice α] [Lattice β] [Lattice γ] {P : α → Prop} {r d : α → ℝ} {a b c e x : α} {s t v w C : ℝ}

/-- Conditions for rank degree lattice with fields `left`, `right`, `le`. See `HarderNarasimhanLattice.le_h0`. -/
structure Pair (P : α → Prop) (a b : α) : Prop where
  left : P a
  right : P b
  le : a ≤ b

theorem Pair.refl (h : P a) : Pair P a a := ⟨h, h, le_rfl⟩
theorem Pair.trans (h : Pair P a b) (h' : Pair P b c) : Pair P a c := ⟨h.1, h'.2, h.3.trans h'.3⟩

/-- Construction for rank degree lattice used in `HarderNarasimhanLattice.le_h0`, `HarderNarasimhanLattice.h0_le`. -/
def h0 (_ : HarderNarasimhanLattice P r d) (a b : α) (w : ℝ) : ℝ := sSup ((fun x => d x - d a + w * (r x - r a)) '' {x | P x ∧ a ≤ x ∧ x ≤ b})

/-- `S.h0 a b w - (d b - d a + w * (r b - r a))`, as used in `HarderNarasimhanLattice.le_h1`, `HarderNarasimhanLattice.h1_le`. -/
def h1 (S : HarderNarasimhanLattice P r d) (a b : α) (w : ℝ) : ℝ := S.h0 a b w - (d b - d a + w * (r b - r a))

/-- `∀ x, P x → a ≤ x → x ≤ b → d x - d a ≤ t * (r x - r a)`, as used in `HarderNarasimhanLattice.le_iff`, `HarderNarasimhanLattice.Mor.le`. -/
def Le (_ : HarderNarasimhanLattice P r d) (a b : α) (t : ℝ) : Prop := ∀ x, P x → a ≤ x → x ≤ b → d x - d a ≤ t * (r x - r a)

/-- `∀ x, P x → a ≤ x → x ≤ b → t * (r b - r x) ≤ d b - d x`, as used in `HarderNarasimhanLattice.ge_iff`, `HarderNarasimhanLattice.Mor.ge`. -/
def QuotientSlopesGe (_ : HarderNarasimhanLattice P r d) (a b : α) (t : ℝ) : Prop := ∀ x, P x → a ≤ x → x ≤ b → t * (r b - r x) ≤ d b - d x

variable (S : HarderNarasimhanLattice P r d)
include S

theorem pair_sup (h : Pair P a b) (h' : Pair P c e) : Pair P (a ⊔ c) (b ⊔ e) := ⟨S.sup h.1 h'.1, S.sup h.2 h'.2, sup_le_sup h.3 h'.3⟩
theorem pair_inf (h : Pair P a b) (h' : Pair P c e) : Pair P (a ⊓ c) (b ⊓ e) := ⟨S.inf h.1 h'.1, S.inf h.2 h'.2, inf_le_inf h.3 h'.3⟩
theorem rank_nonneg (h : Pair P a b) : 0 ≤ r b - r a := sub_nonneg.2 (S.mono h.1 h.2 h.3)

theorem eq_of_le (h : Pair P a b) (hr : r b ≤ r a) (hd : d b ≤ d a) : a = b :=
  h.3.eq_of_not_lt fun l => (S.torsion h.1 h.2 l (hr.antisymm' (S.mono h.1 h.2 h.3))).not_ge hd

theorem length_nonneg (h : Pair P a b) (hr : r b ≤ r a) : d a ≤ d b := le_of_not_gt fun l => l.ne (by rw [S.eq_of_le h hr l.le])

theorem h0_sub_h1 (a b : α) (w : ℝ) : S.h0 a b w - S.h1 a b w = d b - d a + w * (r b - r a) := sub_sub_cancel ..

theorem le_h0 (h : Pair P a b) (hx : P x) (l : a ≤ x) (l' : x ≤ b) (w : ℝ) : d x - d a + w * (r x - r a) ≤ S.h0 a b w := by
  obtain ⟨C, hC⟩ := S.bounded h.2
  refine le_csSup ⟨C - d a + |w| * (r b - r a), ?_⟩ ⟨x, ⟨hx, l, l'⟩, rfl⟩
  rintro _ ⟨y, ⟨hy, l, l'⟩, rfl⟩
  nlinarith [hC y hy l', S.mono h.1 hy l, S.mono hy h.2 l', le_abs_self w, abs_nonneg w]

theorem h0_le (h : Pair P a b) (H : ∀ x, P x → a ≤ x → x ≤ b → d x - d a + w * (r x - r a) ≤ C) : S.h0 a b w ≤ C :=
  csSup_le ⟨_, a, ⟨h.1, le_rfl, h.3⟩, rfl⟩ <| by rintro _ ⟨y, ⟨hy, l, l'⟩, rfl⟩; exact H y hy l l'

theorem le_h1 (h : Pair P a b) (hx : P x) (l : a ≤ x) (l' : x ≤ b) (w : ℝ) : d x - d b - w * (r b - r x) ≤ S.h1 a b w := by
  unfold h1; linarith [S.le_h0 h hx l l' w]

theorem h1_le (h : Pair P a b) (H : ∀ x, P x → a ≤ x → x ≤ b → d x - d b - w * (r b - r x) ≤ C) : S.h1 a b w ≤ C :=
  sub_le_iff_le_add.2 (S.h0_le h fun x hx l l' => by linarith [H x hx l l'])

theorem h0_nonneg (h : Pair P a b) (w : ℝ) : 0 ≤ S.h0 a b w := by simpa using S.le_h0 h h.1 le_rfl h.3 w
theorem h1_nonneg (h : Pair P a b) (w : ℝ) : 0 ≤ S.h1 a b w := sub_nonneg.2 (S.le_h0 h h.2 h.3 le_rfl w)

theorem h0_self (h : P a) (w : ℝ) : S.h0 a a w = 0 :=
  (S.h0_nonneg (.refl h) w).antisymm' (S.h0_le (.refl h) fun x _ l l' => by simp [l.antisymm l'])
theorem h1_self (h : P a) (w : ℝ) : S.h1 a a w = 0 := by simp [h1, S.h0_self h]

theorem h0_mono (h : Pair P a b) : Monotone (S.h0 a b) := fun v w hw =>
  S.h0_le h fun x hx l l' => by nlinarith [S.le_h0 h hx l l' w, S.mono h.1 hx l]

theorem h1_anti (h : Pair P a b) : Antitone (S.h1 a b) := fun v w hw =>
  S.h1_le h fun x hx l l' => by nlinarith [S.le_h1 h hx l l' v, S.mono hx h.2 l']

theorem h0_le_add (h : Pair P a b) (l : v ≤ w) : S.h0 a b w ≤ S.h0 a b v + (w - v) * (r b - r a) := by
  have := S.h1_anti h l
  unfold h1 at this; linarith

theorem abs_h0_sub_le (h : Pair P a b) (v w : ℝ) : |S.h0 a b v - S.h0 a b w| ≤ (r b - r a) * |v - w| := by
  wlog l : w ≤ v generalizing v w
  · simpa only [abs_sub_comm] using this w v (le_of_not_ge l)
  rw [abs_of_nonneg (sub_nonneg.2 l), abs_of_nonneg (sub_nonneg.2 (S.h0_mono h l))]; linarith [S.h0_le_add h l]

theorem continuous_h0 (h : Pair P a b) : Continuous (S.h0 a b) := (LipschitzWith.of_dist_le' (S.abs_h0_sub_le h)).continuous
theorem continuous_h1 (h : Pair P a b) : Continuous (S.h1 a b) := (S.continuous_h0 h).sub (by fun_prop)

theorem h0_sub_le (h : Pair P a b) (h' : Pair P b c) (w : ℝ) : S.h0 a b w ≤ S.h0 a c w :=
  S.h0_le h fun _ hx l l' => S.le_h0 (h.trans h') hx l (l'.trans h'.3) w

theorem h1_quot_le (h : Pair P a b) (h' : Pair P b c) (w : ℝ) : S.h1 b c w ≤ S.h1 a c w :=
  S.h1_le h' fun _ hx l l' => S.le_h1 (h.trans h') hx (h.3.trans l) l' w

theorem h0_sub_le_add (h : Pair P a b) (h' : Pair P b c) (l : -w ≤ t) : S.h0 a b w ≤ (w + t) * (r b - r a) + S.h0 a c (-t) := by
  linarith [S.h0_le_add h (neg_le.1 l), S.h0_sub_le h h' (-t)]

theorem h0_subadd (h : Pair P a b) (h' : Pair P b c) (w : ℝ) : S.h0 a c w ≤ S.h0 a b w + S.h0 b c w :=
  S.h0_le (h.trans h') fun x hx l l' => by
    linear_combination S.le_h0 h (S.inf hx h.2) (le_inf l h.3) inf_le_right w + S.le_h0 h' (S.sup hx h.2) le_sup_right (sup_le l' h'.3) w +
      S.supermodular hx h.2 - w * S.modular hx h.2

theorem h1_subadd (h : Pair P a b) (h' : Pair P b c) (w : ℝ) : S.h1 a c w ≤ S.h1 a b w + S.h1 b c w := by
  unfold h1; linarith [S.h0_subadd h h' w]

theorem le_iff (h : Pair P a b) : S.Le a b t ↔ S.h0 a b (-t) ≤ 0 :=
  ⟨fun H => S.h0_le h fun x hx l l' => by linarith [H x hx l l'], fun H x hx l l' => by linarith [S.le_h0 h hx l l' (-t)]⟩

theorem ge_iff (h : Pair P a b) : S.QuotientSlopesGe a b t ↔ S.h1 a b (-t) ≤ 0 :=
  ⟨fun H => S.h1_le h fun x hx l l' => by linarith [H x hx l l'], fun H x hx l l' => by linarith [S.le_h1 h hx l l' (-t)]⟩

variable {P' : β → Prop} {r' d' : β → ℝ} (T : HarderNarasimhanLattice P' r' d') {f : α → β} {g : β → α} {a' b' : β}

/-- Conditions for rank degree lattice with fields including `gc`, `image`, `preimage`, `rank`. See `HarderNarasimhanLattice.mor_id`. -/
structure Mor (S : HarderNarasimhanLattice P r d) (T : HarderNarasimhanLattice P' r' d') (f : α → β) (g : β → α) : Prop where
  gc : GaloisConnection f g
  image {x : α} : P x → P' (f x)
  preimage {x : α} {z : β} : P x → P' z → P (x ⊓ g z)
  rank {x : α} {z : β} : P x → P' z → r (x ⊓ g z) + r' (f x ⊔ z) = r x + r' z
  degree {x : α} {z : β} : P x → P' z → d x + d' z ≤ d (x ⊓ g z) + d' (f x ⊔ z)

theorem mor_id : Mor S S (fun x => x) fun x => x :=
  ⟨.id, id, S.inf, fun h h' => by linarith [S.modular h h'], fun h h' => by linarith [S.supermodular h h']⟩

namespace Mor
variable {S T} (m : Mor S T f g) (h : Pair P a b) (h' : Pair P' a' b')
include m h h'

theorem h0_le (hb : f b ≤ b') (ha : b ⊓ g a' = a) (w : ℝ) : S.h0 a b w ≤ T.h0 a' b' w :=
  S.h0_le h fun x hx l l' => by
    have e : x ⊓ g a' = a := by order
    have h1 := m.rank hx h'.1
    have h2 := m.degree hx h'.1
    rw [e] at h1 h2
    linear_combination T.le_h0 h' (T.sup (m.image hx) h'.1) le_sup_right (sup_le ((m.gc.monotone_l l').trans hb) h'.3) w + h2 - w * h1

theorem h1_le (ha : f a ≤ a') (hb : f b ⊔ a' = b') (w : ℝ) : T.h1 a' b' w ≤ S.h1 a b w :=
  T.h1_le h' fun z hz l l' => by
    have e : f b ⊔ z = b' := by order
    have h1 := m.rank h.2 hz
    have h2 := m.degree h.2 hz
    rw [e] at h1 h2
    linear_combination S.le_h1 h (m.preimage h.2 hz) (le_inf h.3 (m.gc.le_u (ha.trans l))) inf_le_left w + h2 - w * h1

theorem h0_eq (ha : f a ≤ a') (hb : f b ⊔ a' = b') (hr : r' b' - r' a' = r b - r a) (hd : d' b' - d' a' ≤ d b - d a)
    (inj : b ⊓ g a' = a) (w : ℝ) : T.h0 a' b' w = S.h0 a b w := by
  refine (m.h0_le h h' (hb ▸ le_sup_left) inj w).antisymm' ?_
  have := m.h1_le h h' ha hb w
  rw [h1, h1, hr] at this; linarith

theorem le (hb : f b ≤ b') (ha : b ⊓ g a' = a) (H : T.Le a' b' t) : S.Le a b t :=
  (S.le_iff h).2 ((m.h0_le h h' hb ha _).trans ((T.le_iff h').1 H))

theorem ge (ha : f a ≤ a') (hb : f b ⊔ a' = b') (H : S.QuotientSlopesGe a b t) : T.QuotientSlopesGe a' b' t :=
  (T.ge_iff h').2 ((m.h1_le h h' ha hb _).trans ((S.ge_iff h).1 H))

end Mor

theorem h0_inf_le (h : Pair P a b) (hx : P x) (w : ℝ) : S.h0 (a ⊓ x) (b ⊓ x) w ≤ S.h0 a b w :=
  S.mor_id.h0_le (S.pair_inf h (.refl hx)) h inf_le_left (by have := h.3; order) w

theorem h1_sup_le (h : Pair P a b) (hx : P x) (w : ℝ) : S.h1 (a ⊔ x) (b ⊔ x) w ≤ S.h1 a b w :=
  S.mor_id.h1_le h (S.pair_sup h (.refl hx)) le_sup_left (by have := h.3; order) w

theorem h0_inf_inf (h : Pair P a b) (h' : Pair P c e) (w : ℝ) : S.h0 (a ⊓ c) (b ⊓ e) w ≤ S.h0 a b w + S.h0 c e w :=
  (S.h0_subadd (S.pair_inf h (.refl h'.1)) (S.pair_inf (.refl h.2) h') w).trans <|
    add_le_add (S.h0_inf_le h h'.1 w) (by simpa only [inf_comm b] using S.h0_inf_le h' h.2 w)

theorem h1_sup_sup (h : Pair P a b) (h' : Pair P c e) (w : ℝ) : S.h1 (a ⊔ c) (b ⊔ e) w ≤ S.h1 a b w + S.h1 c e w :=
  (S.h1_subadd (S.pair_sup h (.refl h'.1)) (S.pair_sup (.refl h.2) h') w).trans <|
    add_le_add (S.h1_sup_le h h'.1 w) (by simpa only [sup_comm b] using S.h1_sup_le h' h.2 w)

theorem le_self (a : α) (t : ℝ) : S.Le a a t := fun x _ l l' => by simp [l.antisymm l']
theorem ge_self (a : α) (t : ℝ) : S.QuotientSlopesGe a a t := fun x _ l l' => by simp [l.antisymm l']

theorem mul_h0_le (h : Pair P a b) (h' : Pair P' a' b') (hC : 0 ≤ C)
    (H : ∀ x, P x → a ≤ x → x ≤ b → ∃ z, P' z ∧ a' ≤ z ∧ z ≤ b' ∧ C * (d x - d a + w * (r x - r a)) ≤ d' z - d' a' + v * (r' z - r' a')) :
    C * S.h0 a b w ≤ T.h0 a' b' v := by
  obtain rfl | hC := hC.eq_or_lt
  · simpa using T.h0_nonneg h' v
  refine (le_div_iff₀' hC).1 (S.h0_le h fun x hx l l' => (le_div_iff₀' hC).2 ?_)
  obtain ⟨z, hz, k, k', e⟩ := H x hx l l'
  exact e.trans (T.le_h0 h' hz k k' v)

variable {S}

theorem Le.mono (H : S.Le a b s) (h : P a) (l : s ≤ t) : S.Le a b t := fun x hx k k' => by nlinarith [H x hx k k', S.mono h hx k]
theorem QuotientSlopesGe.mono (H : S.QuotientSlopesGe a b t) (h : P b) (l : s ≤ t) : S.QuotientSlopesGe a b s := fun x hx k k' => by nlinarith [H x hx k k', S.mono hx h k']
theorem Le.sub (H : S.Le a c t) (l : b ≤ c) : S.Le a b t := fun x hx k k' => H x hx k (k'.trans l)
theorem QuotientSlopesGe.quot (H : S.QuotientSlopesGe a c t) (l : a ≤ b) : S.QuotientSlopesGe b c t := fun x hx k k' => H x hx (l.trans k) k'

theorem Le.trans (H : S.Le a b t) (H' : S.Le b c t) (h : Pair P a b) (h' : Pair P b c) : S.Le a c t :=
  (S.le_iff (h.trans h')).2 ((S.h0_subadd h h' _).trans (add_nonpos ((S.le_iff h).1 H) ((S.le_iff h').1 H')))
theorem QuotientSlopesGe.trans (H : S.QuotientSlopesGe a b t) (H' : S.QuotientSlopesGe b c t) (h : Pair P a b) (h' : Pair P b c) : S.QuotientSlopesGe a c t :=
  (S.ge_iff (h.trans h')).2 ((S.h1_subadd h h' _).trans (add_nonpos ((S.ge_iff h).1 H) ((S.ge_iff h').1 H')))
theorem Le.inf (H : S.Le a b t) (H' : S.Le c e t) (h : Pair P a b) (h' : Pair P c e) : S.Le (a ⊓ c) (b ⊓ e) t :=
  (S.le_iff (S.pair_inf h h')).2 ((S.h0_inf_inf h h' _).trans (add_nonpos ((S.le_iff h).1 H) ((S.le_iff h').1 H')))
theorem QuotientSlopesGe.sup (H : S.QuotientSlopesGe a b t) (H' : S.QuotientSlopesGe c e t) (h : Pair P a b) (h' : Pair P c e) : S.QuotientSlopesGe (a ⊔ c) (b ⊔ e) t :=
  (S.ge_iff (S.pair_sup h h')).2 ((S.h1_sup_sup h h' _).trans (add_nonpos ((S.ge_iff h).1 H) ((S.ge_iff h').1 H')))

theorem Le.h0_eq (H : S.Le a b t) (h : Pair P a b) (l : t + w ≤ 0) : S.h0 a b w = 0 :=
  (S.h0_nonneg h w).antisymm' ((S.h0_mono h (by linarith)).trans ((S.le_iff h).1 H))
theorem QuotientSlopesGe.h1_eq (H : S.QuotientSlopesGe a b t) (h : Pair P a b) (l : 0 ≤ t + w) : S.h1 a b w = 0 :=
  (S.h1_nonneg h w).antisymm' ((S.h1_anti h (by linarith)).trans ((S.ge_iff h).1 H))
theorem QuotientSlopesGe.h0_eq (H : S.QuotientSlopesGe a b t) (h : Pair P a b) (l : 0 ≤ t + w) : S.h0 a b w = d b - d a + w * (r b - r a) :=
  sub_eq_zero.1 (H.h1_eq h l)

theorem Le.h0_le (H : S.Le a b t) (h : Pair P a b) (w : ℝ) : S.h0 a b w ≤ max (t + w) 0 * (r b - r a) := by
  obtain l | l := le_total (t + w) 0
  · simp [H.h0_eq h l, l]
  · rw [max_eq_left l]; linarith [S.h0_le_add h (show -t ≤ w by linarith), (S.le_iff h).1 H]

end HarderNarasimhanLattice
end GaussianFoundations
