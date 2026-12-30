-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Orders.Products

noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf Filter Topology MeasureTheory
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L]

/-- `∃ η, Tendsto η (hyperfilter ℕ) (𝓝 0) ∧ ∀ n, f n ≤ η n`, as used in `Places.Proof.Null.le`, `Places.Proof.Null.add`. -/
def Null (f : ℕ → ℝ) : Prop := ∃ η, Tendsto η (hyperfilter ℕ) (𝓝 0) ∧ ∀ n, f n ≤ η n

namespace Null
variable {f g : ℕ → ℝ} {a : ℝ}

theorem zero : Null fun _ => 0 := ⟨_, tendsto_const_nhds, fun _ => le_rfl⟩
theorem of_tendsto (h : Tendsto f (hyperfilter ℕ) (𝓝 a)) (l : a ≤ 0) : Null f := ⟨_, tendsto_sub_nhds_zero_iff.2 h, fun _ => by linarith⟩
theorem mono (h : Null f) (l : ∀ n, g n ≤ f n) : Null g := h.imp fun _ h => ⟨h.1, fun n => (l n).trans (h.2 n)⟩
theorem add : Null f → Null g → Null fun n => f n + g n := fun ⟨_, s, h⟩ ⟨_, t, k⟩ => ⟨_, add_zero (0 : ℝ) ▸ s.add t, fun n => add_le_add (h n) (k n)⟩

theorem mul (p : 0 ≤ a) : Null f → Null fun n => a * f n :=
  fun ⟨η, s, h⟩ => ⟨fun n => a * η n, by simpa using s.const_mul a, fun n => mul_le_mul_of_nonneg_left (h n) p⟩

theorem le (t : Tendsto f (hyperfilter ℕ) (𝓝 a)) : Null f → a ≤ 0 := fun ⟨_, s, h⟩ => le_of_tendsto_of_tendsto' t s h

end Null

section
variable {F F' G G' A H P Q U U' X Y : L.Sheaf Unit} (z w : Lat L) {S : Set Site}

/-- `len G F - cut F G z`, as used in `Places.Proof.rest_eq`, `Places.Proof.rest_le`. -/
def rest (F G : L.Sheaf Unit) (z : Lat L) : ℝ := len G F - cut F G z

theorem rest_inf : rest (F ⊓ G) G z = rest F G z := by rw [rest, cut_inf, inf_comm, len_self_inf, rest]

theorem rest_eq (h : IsLat Y X) (s : sat G ≤ sat F) (a : Sheaf.Apart Y F := by off_sites) (b : Sheaf.Apart Y G := by off_sites)
    (c : Sheaf.Apart X F := by off_sites) (d : Sheaf.Apart X G := by off_sites) :
    sat (Y • G) ≤ sat (X • F) ∧ rest F G (lat Y X) = len (Y • G) (X • F) / rk (sat X) := by
  have e := len_sup_eq (X • G) (Y • G) (X • F)
  rw [sup_eq_left.2 (Sheaf.smul_le_smul_left d h.le), len_smul_right d c s, sup_comm] at e
  refine ⟨by rw [sat_smul b, sat_smul c, h.sat_eq]; gcongr, ?_⟩
  rw [rest, h.cut a b c d]; have := h.pos; field_simp; linarith

theorem rest_nonneg (s : sat G ≤ sat F) : 0 ≤ rest F G z := by
  fresh z Y X h (F.prod G)
  exact (rest_eq h s).2 ▸ div_nonneg (len_nonneg (rest_eq h s).1) h.pos.le

theorem rest_mono (s : sat G' ≤ sat F') (l : F' ≤ F) (k : G ≤ G') : rest F G z ≤ rest F' G' z := by
  fresh z Y X h ((F.prod G).prod (F'.prod G'))
  rw [(rest_eq h s).2, (rest_eq h ((sat.mono k).trans (s.trans (sat.mono l)))).2]
  exact div_le_div_of_nonneg_right (len_mono (Sheaf.smul_le_smul_right ‹_› k) (Sheaf.smul_le_smul_right ‹_› l) (rest_eq h s).1) h.pos.le

theorem rest_sup_inf (s : sat G ≤ sat F) (t : sat G' ≤ sat F') :
    rest (F ⊔ F') (G ⊔ G') z ≤ rest F G z + rest F' G' z ∧ rest (F ⊓ F') (G ⊓ G') z ≤ rest F G z + rest F' G' z := by
  fresh z Y X h ((F.prod G).prod (F'.prod G'))
  rw [(rest_eq h s).2, (rest_eq h t).2, (rest_eq (F := F ⊔ F') (G := G ⊔ G') h (by simp only [Hom.map_sup]; gcongr)).2,
    (rest_eq (F := F ⊓ F') (G := G ⊓ G') h (by simp only [Hom.map_inf]; gcongr)).2]
  simp (disch := off_sites) only [Sheaf.Apart.smul_sup, Sheaf.Apart.smul_inf, ← add_div, div_le_div_iff_of_pos_right h.pos]
  exact ⟨len_sup_sup (rest_eq h s).1 (rest_eq h t).1, len_inf_inf (rest_eq h s).1 (rest_eq h t).1⟩

theorem rest_le (s : sat G ≤ sat F) : rest F G w ≤ rest F G z + rk (sat G) * (z - w).col := by
  obtain ⟨x, -, e⟩ := exists_lat (inf_le_right : F ⊓ G ≤ G) (by simpa)
  have t := mul_le_mul_of_nonneg_left (col_triangle x z w) (rk_nonneg (sat G))
  rw [col_sub x, col_sub x] at t
  simp only [cut_inf, col_eq] at e t
  simp only [rest, e]; linarith

theorem rest_mul (s : sat G ≤ sat F) (t : sat G' ≤ sat F') (a : Sheaf.Apart (F.prod G) (F'.prod G')) :
    rest (F * F') (G * G') (z + w) ≤ rk (sat G') * rest F G z + rk (sat G) * rest F' G' w := by
  simp only [apart_prod, prod_apart] at a
  fresh z Y X h ((F.prod G).prod (F'.prod G'))
  fresh w Y' X' k (((F.prod G).prod (F'.prod G')).prod (Y.prod X))
  have e : sat (F ⊓ G) = sat G := by simpa
  have e' : sat (F' ⊓ G') = sat G' := by simpa
  have u : sat (G * G') ≤ sat ((F ⊓ G) * (F' ⊓ G')) := by simp (disch := off_sites) only [sat_mul, e, e', le_rfl]
  have l := len_mul_le (Y := Y * G) (X := X * (F ⊓ G)) (Y' := Y' * G') (X' := X' * (F' ⊓ G'))
    (by simp (disch := off_sites) only [sat_mul, e, h.sat_eq]) (by simp (disch := off_sites) only [sat_mul, e', k.sat_eq])
  refine (rest_mono _ u ((Sheaf.Apart.mul_le_mul_left (I' := F) (by off_sites) inf_le_left).trans
    (Sheaf.Apart.mul_le_mul_right (J' := F') (by off_sites) inf_le_left)) le_rfl).trans ?_
  rw [← rest_inf (F := F), ← rest_inf (F := F'), lat_add h k, (rest_eq h e.ge).2, (rest_eq k e'.ge).2, (rest_eq (h.mul k) u).2]
  simp (disch := off_sites) only [← Sheaf.mul_def, rk_mul, e, e'] at l ⊢
  rw [mul_mul_mul_comm Y, mul_mul_mul_comm X]; have := h.pos; have := k.pos; field_simp; linarith

/-- `w.col - cut P U w / rk (sat U)`, as used in `Places.Proof.fill_le`, `Places.Proof.fill_bot`. -/
def fill (P U : L.Sheaf Unit) (w : Lat L) : ℝ := w.col - cut P U w / rk (sat U)

theorem fill_mono (h : P ≤ Q) (U) : fill P U w ≤ fill Q U w := sub_le_sub_left (div_le_div_of_nonneg_right (cut_anti w h U) (by simp)) _
theorem fill_bot (h : 0 < rk (sat U)) : fill ⊥ U w = 0 := by rw [fill, cut_bot, mul_div_cancel_left₀ _ h.ne', sub_self]
theorem fill_le (P U : L.Sheaf Unit) : fill P U w ≤ w.col := sub_le_self _ (div_nonneg (cut_nonneg ..) (by simp))

theorem cut_height (h : IsLat Y X) (l : P ≤ U) (a : Sheaf.Apart Y P := by off_sites) (b : Sheaf.Apart Y U := by off_sites)
    (c : Sheaf.Apart X P := by off_sites) (d : Sheaf.Apart X U := by off_sites) :
    cut P U (lat Y X) = (height (X * P ⊔ Y * U) - height (X * U)) / rk (sat X) := by
  rw [h.cut a b c d, len_of_ge (sup_le (Sheaf.smul_le_smul_right d l) (Sheaf.smul_le_smul_left d h.le))]; rfl

theorem exists_piece (p : 0 < rk (sat U)) (q : 0 < rk (sat U')) (a : A ≤ U) (b : P ≤ U) (c : Q ≤ U') (d : H ≤ A * U')
    (o : Sheaf.Apart (U.prod (A.prod P)) (U'.prod Q)) :
    ∃ y : Lat L, y.col = fill (A ⊔ P) U w - fill A U w ∧ fill H (U * U') w + fill Q U' y ≤ fill (H ⊔ P * Q) (U * U') w := by
  simp only [apart_prod, prod_apart] at o
  fresh w Y X h ((U.prod (A.prod P)).prod (H.prod (U'.prod Q)))
  have u := h.mul (⟨le_rfl, rfl, p⟩ : IsLat U U)
  have l : X * A ⊔ Y * U ≤ X * (A ⊔ P) ⊔ Y * U := sup_le_sup_right (Sheaf.Apart.mul_le_mul_right (by off_sites) le_sup_left) _
  have l' : X * (A ⊔ P) ⊔ Y * U ≤ X * U := sup_le (Sheaf.Apart.mul_le_mul_right ‹_› (sup_le a b)) u.le
  have k := (u.upper le_sup_right (l.trans l')).lower l l'
  have r := (congrArg rk (u.upper le_sup_right l').sat_eq).trans (rk_mul ‹_›)
  have d' : H ≤ U * U' := d.trans (Sheaf.Apart.mul_le_mul_left ‹_› a)
  have e : P * Q ≤ U * U' := (Sheaf.Apart.mul_le_mul_left ‹_› b).trans (Sheaf.Apart.mul_le_mul_right ‹_› c)
  have m : len (X * (P * Q)) ((X * A ⊔ Y * U) * U') ≤ len (X * (P * Q)) (X * H ⊔ Y * (U * U')) := by
    simp (disch := off_sites) only [Sheaf.Apart.sup_mul, mul_assoc]
    exact len_mono le_rfl (sup_le_sup_right (Sheaf.Apart.mul_le_mul_right (by off_sites) d) _)
      ((sat.mono (Sheaf.Apart.mul_le_mul_right (by off_sites) e)).trans ((h.sat_smul (G := U * U') (by off_sites) (by off_sites)).ge.trans (sat.mono le_sup_right)))
  have f : (X * (A ⊔ P) ⊔ Y * U) * Q ⊔ (X * A ⊔ Y * U) * U' = X * (P * Q) ⊔ (X * A ⊔ Y * U) * U' := by
    rw [Sheaf.Apart.mul_sup ‹_› ‹_›, sup_comm (X * A), sup_assoc, Sheaf.Apart.sup_mul (by off_sites) (by off_sites), sup_assoc,
      sup_eq_right.2 (Sheaf.Apart.mul_le_mul_right (I := X * A ⊔ Y * U) (by off_sites) c), mul_assoc]
  have := h.pos
  refine ⟨lat (X * A ⊔ Y * U) (X * (A ⊔ P) ⊔ Y * U), ?_, ?_⟩ <;> simp only [fill]
  · rw [k.col, r, cut_height h a, cut_height h (sup_le a b)]; field_simp; ring
  · rw [k.col, cut_height k c, cut_height h d', cut_height h (sup_le d' e), f, height_mul (I := X * (A ⊔ P) ⊔ Y * U) (by off_sites), r,
      Sheaf.Apart.mul_sup (J := H) ‹_› (by off_sites), sup_comm (X * H) (X * _), sup_assoc, rk_mul (I := U) ‹_›]
    rw [len, len, height_mul (I := X * A ⊔ Y * U) (by off_sites), k.sat_eq, r] at m
    field_simp; linarith

end

variable {P P' G G' U U' : ℕ → L.Sheaf Unit} {I : L.Sheaf Unit} {S : Set Site} {v : Spot (Lim (Lat L))} {b b' : ℝ≥0∞} {τ τ' : ℝ} {K K' : Lim (Lat L)}

/-- Conditions for norm with fields `le`, `sat_le`, `null`. See `Places.Proof.Kills.mono`. -/
structure Kills (K : Lim (Lat L)) (P G U : ℕ → L.Sheaf Unit) : Prop where
  le (n) : P n ≤ U n
  sat_le (n) : sat (P n) ≤ sat (G n)
  null : Null fun n => rest (G n) (P n) (K.seq n) / rk (sat (U n))

theorem Kills.mono (h : Kills K P G U) (l : Below K K') : Kills K' P G U := ⟨h.le, h.sat_le, (h.null.add (.of_tendsto (K - K').tendsto l)).mono fun n => by
  refine (div_le_div_of_nonneg_right (rest_le (K.seq n) _ (h.sat_le n)) (rk_nonneg (sat (U n)))).trans ?_
  rw [add_div, add_le_add_iff_left, mul_comm]
  exact div_le_of_le_mul₀ (by simp) (col_nonneg _) (mul_le_mul_of_nonneg_left (rk_mono (sat.mono (h.le n))) (col_nonneg ((K - K').seq n)))⟩

/-- `b ≠ ∞ → ∃ K, ord K v ≤ b ∧ Kills K.rep P G U`, as used in `Places.Proof.KillsAt.mul`, `Places.Proof.KillsAt.self`. -/
def KillsAt (v : Spot (Lim (Lat L))) (b : ℝ≥0∞) (P G U : ℕ → L.Sheaf Unit) : Prop := b ≠ ∞ → ∃ K, ord K v ≤ b ∧ Kills K.rep P G U

theorem ord_zero (v : Spot (Lim (Lat L))) : ord 0 v = 0 := congrFun (Measure.eq_of_ae_eq (g := fun _ => 0)
  ((col_rep_eq_zero (J := 0)).1 (le_of_eq (by simpa using IdealMonoid₂.col_rep_add (0 : IdealMonoid₂ (Lim (Lat L))) 0))) (continuous_ord _) continuous_const) v

namespace KillsAt

theorem self (h : ∀ n, P n ≤ U n) : KillsAt v 0 P U U := fun _ => ⟨0, (ord_zero v).le, h, fun n => sat.mono (h n),
  Null.zero.mono fun n => by rw [← rest_inf, inf_eq_right.2 (h n)]; simp [rest]⟩

theorem mono (h : KillsAt v b P G U) (l : b ≤ b') (p : ∀ n, P' n ≤ P n) (g : ∀ n, G n ≤ G' n) : KillsAt v b' P' G' U := fun f =>
  (h (ne_top_of_le_ne_top f l)).imp fun _ ⟨o, h⟩ => ⟨o.trans l, fun n => (p n).trans (h.le n), fun n => (sat.mono (p n)).trans ((h.sat_le n).trans (sat.mono (g n))),
    h.null.mono fun n => div_le_div_of_nonneg_right (rest_mono _ (h.sat_le n) (g n) (p n)) (by simp)⟩

theorem sup_inf (h : KillsAt v b P G U) (k : KillsAt v b' P' G' U) :
    KillsAt v (max b b') (fun n => P n ⊔ P' n) (fun n => G n ⊔ G' n) U ∧ KillsAt v (max b b') (fun n => P n ⊓ P' n) (fun n => G n ⊓ G' n) U := by
  refine forall_and.1 fun f => ?_
  obtain ⟨⟨J, a, h⟩, K, c, k⟩ := h (ne_top_of_le_ne_top f le_sup_left), k (ne_top_of_le_ne_top f le_sup_right)
  replace h := h.mono (le_sup_left : J ≤ J ⊔ K)
  replace k := k.mono (le_sup_right : K ≤ J ⊔ K)
  have o := (ord_sup J K v).trans_le (max_le_max a c)
  have r n := rest_sup_inf ((J ⊔ K).rep.seq n) (h.sat_le n) (k.sat_le n)
  refine ⟨⟨_, o, fun n => sup_le (h.le n) (k.le n), fun n => ?_, (h.null.add k.null).mono fun n => ?_⟩,
    _, o, fun n => inf_le_left.trans (h.le n), fun n => ?_, (h.null.add k.null).mono fun n => ?_⟩ <;> simp only [Hom.map_sup, Hom.map_inf, ← add_div]
  exacts [sup_le_sup (h.sat_le n) (k.sat_le n), div_le_div_of_nonneg_right (r n).1 (by simp), inf_le_inf (h.sat_le n) (k.sat_le n),
    div_le_div_of_nonneg_right (r n).2 (by simp)]

theorem mul (h : KillsAt v b P G U) (k : KillsAt v b' P' G' U') (a : ∀ n, Sheaf.Apart (((G n).prod (P n)).prod (U n)) (((G' n).prod (P' n)).prod (U' n))) :
    KillsAt v (b + b') (fun n => P n * P' n) (fun n => G n * G' n) fun n => U n * U' n := fun f => by
  obtain ⟨⟨J, x, h⟩, K, y, k⟩ := (ENNReal.add_ne_top.1 f).imp h k
  refine ⟨J + K, (ord_add ..).trans_le (add_le_add x y), .mono ⟨fun n => ?_, fun n => ?_, (h.null.add k.null).mono fun n => ?_⟩ (IdealMonoid₂.rep_add J K).2⟩ <;>
    specialize a n <;> have c := (apart_prod.1 (prod_apart.1 a).1).1 <;> simp only [apart_prod, prod_apart] at a <;> casesm* _ ∧ _
  · exact (Sheaf.Apart.mul_le_mul_left ‹_› (h.le n)).trans (Sheaf.Apart.mul_le_mul_right ‹_› (k.le n))
  · rw [sat_mul ‹_›, sat_mul ‹_›]; exact inf_le_inf (h.sat_le n) (k.sat_le n)
  refine (div_le_div_of_nonneg_right (rest_mul (J.rep.seq n) (K.rep.seq n) (h.sat_le n) (k.sat_le n) c) (rk_nonneg (sat (U n * U' n)))).trans ?_
  rw [rk_mul ‹_›, add_div, mul_div_mul_comm (rk (sat (P n))), mul_comm (rk (sat (U n))), mul_div_mul_comm]
  exact add_le_add
    (mul_le_of_le_one_left (div_nonneg (rest_nonneg _ (h.sat_le n)) (by simp)) (div_le_one_of_le₀ (rk_mono (sat.mono (k.le n))) (by simp)))
    (mul_le_of_le_one_left (div_nonneg (rest_nonneg _ (k.sat_le n)) (by simp)) (div_le_one_of_le₀ (rk_mono (sat.mono (h.le n))) (by simp)))

end KillsAt
end GaussianFoundations.Places.Proof
