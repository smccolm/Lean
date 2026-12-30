-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Lattice.Pairs

noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {X Y U : L.Sheaf Unit} {F F' G G' H : L.Sheaf ι} (z w : Lat L)

theorem exists_cut (F G : L.Sheaf ι) : ∃ φ : Lat L → ℝ, ∀ Y X, IsLat Y X → Sheaf.Apart Y (F.prod G) → Sheaf.Apart X (F.prod G) →
    φ (lat Y X) = len (X • G) (X • F ⊔ Y • G) / rk (sat X) :=
  exists_lift _ _ fun g Y X h => by rw [← len_move g (X • G)]; simp [move_prod_eq h]

/-- `(exists_cut F G).choose`, as used in `Places.cut_inf`, `Places.cut_sup`. -/
def cut (F G : L.Sheaf ι) : Lat L → ℝ := (exists_cut F G).choose

section
variable (h : IsLat Y X) (a : Sheaf.Apart Y F) (b : Sheaf.Apart Y G) (c : Sheaf.Apart X F) (d : Sheaf.Apart X G)
include h

include b d in
theorem IsLat.sat_smul : sat (Y • G) = sat (X • G) := by rw [Sheaf.sat_smul b, Sheaf.sat_smul d, h.sat_eq]

include a b c d

theorem IsLat.cut : cut F G (lat Y X) = len (X • G) (X • F ⊔ Y • G) / rk (sat X) :=
  (exists_cut F G).choose_spec Y X h (apart_prod.2 ⟨a, b⟩) (apart_prod.2 ⟨c, d⟩)

theorem IsLat.cut_of_le (l : F ≤ G) : Places.cut F G (lat Y X) = rk (sat G) * (lat Y X).col - len (X • F) (Y • G) / rk (sat X) := by
  rw [h.cut a b c d, len_of_ge (sup_le (smul_le_smul_right d l) (smul_le_smul_left d h.le)), h.col, len, height_smul b, height_smul d, h.sat_eq]; ring

end

theorem len_sup_congr (l : H ≤ G) (e : F ⊓ G = F' ⊓ G) : len G (F ⊔ H) = len G (F' ⊔ H) := by
  simp only [len_eq, inf_comm G, sup_comm _ H, sup_inf_assoc_of_le _ l, e]

@[simp] theorem cut_move (g) (F G : L.Sheaf ι) : cut (move g F) (move g G) z = cut F G z := by
  fresh z Y X h (F.prod G)
  rw [h.cut (F := F), ← lat_move g, (h.move g).cut, ← len_move g (X • G)] <;> simp [*]

theorem cut_inf (F G : L.Sheaf ι) : cut (F ⊓ G) G z = cut F G z := by
  fresh z Y X h (F.prod G)
  simp (disch := off_sites) only [h.cut, Sheaf.Apart.smul_inf]
  rw [len_sup_congr (F' := X • F) (Sheaf.smul_le_smul_left ‹_› h.le) (by simp)]

theorem cut_sup (F G : L.Sheaf ι) : cut F (F ⊔ G) z = cut F G z := by
  fresh z Y X h (F.prod G)
  simp (disch := off_sites) only [h.cut, Sheaf.Apart.smul_sup, len]
  have : Y • F ≤ X • F := Sheaf.smul_le_smul_left ‹_› h.le
  congr 3 <;> order

theorem cut_map (f : Mat ι κ) (F : L.Sheaf κ) (G : L.Sheaf ι) : cut F (G.map f) z = cut (F.comap f) G z := by
  fresh z Y X h (((F.comap f).prod (G.map f)).prod (F.prod G))
  simp (disch := off_sites) only [h.cut, smul_map, smul_comap]
  rw [len_sup_congr (F' := (X • F).comap f) (Sheaf.smul_le_smul_left ‹_› h.le) (by rw [inf_assoc, inf_eq_right.2 (smul_le_pow X G)])]
  have a := len_sup_eq ((X • G).map f) ((Y • G).map f) (X • F)
  rw [← Lin.Sub.map_sup, len_map, len_sup_eq, len_map f (Y • G)] at a
  rw [sup_comm, ← add_right_cancel a, sup_comm]

theorem cut_anti (l : F ≤ F') (G : L.Sheaf ι) : cut F' G z ≤ cut F G z := by
  fresh z Y X h (F'.prod (F.prod G))
  simp (disch := off_sites) only [h.cut]
  exact div_le_div_of_nonneg_right (len_anti_right (sup_le_sup_right (Sheaf.smul_le_smul_right ‹_› l) _)
    (inf_le_left.trans (by simp [h.sat_smul, *]))) h.pos.le

theorem cut_mono (F : L.Sheaf ι) (l : G ≤ G') : cut F G z ≤ cut F G' z := by
  wlog k : F ≤ G generalizing G G'
  · simpa only [cut_sup] using this (sup_le_sup_left l F) le_sup_left
  fresh z Y X h (G'.prod (F.prod G))
  have e {G : L.Sheaf ι} (l : F ≤ G) (a : Sheaf.Apart Y G) (b : Sheaf.Apart X G) : sat (X • F) ≤ sat (Y • G) :=
    h.sat_smul a b ▸ sat.mono (Sheaf.smul_le_smul_right b l)
  rw [h.cut_of_le ‹_› ‹_› ‹_› ‹_› k, h.cut_of_le ‹_› ‹_› ‹_› ‹_› (k.trans l)]
  gcongr
  exacts [h.col ▸ div_nonneg (sub_nonneg.2 (height_anti h.le h.sat_eq.ge)) h.pos.le, h.pos.le,
    len_mono le_rfl (Sheaf.smul_le_smul_right ‹_› l) (e k ‹_› ‹_›)]

@[simp] theorem cut_self (F : L.Sheaf ι) : cut F F z = 0 := by
  fresh z Y X h F
  simp [h.cut, len_of_le, *]

theorem cut_nonneg (F G : L.Sheaf ι) : 0 ≤ cut F G z := by simpa [cut_sup] using cut_mono z F (le_sup_left (a := F) (b := G))

theorem cut_bot (G : L.Sheaf ι) : cut ⊥ G z = rk (sat G) * z.col := by
  fresh z Y X h G
  simp [h.cut_of_le, *]

theorem cut_triangle (F G H : L.Sheaf ι) : cut F H z ≤ cut F G z + cut G H z := by
  wlog k : F ≤ G ∧ G ≤ H generalizing G H
  · have := this (F ⊔ G) (F ⊔ G ⊔ H) (by simp)
    rw [cut_sup, cut_sup] at this
    linarith [cut_mono z F (le_sup_right : H ≤ F ⊔ G ⊔ H), cut_anti z (le_sup_right : G ≤ F ⊔ G) H]
  fresh z Y X h (H.prod (F.prod G))
  simp (disch := off_sites) only [h.cut, ← add_div]
  have a : X • F ≤ X • G := Sheaf.smul_le_smul_right ‹_› ‹_›
  have b : X • G ≤ X • H := Sheaf.smul_le_smul_right ‹_› ‹_›
  have c := len_sup_eq (X • H) (X • G) (X • F ⊔ Y • H)
  rw [← sup_assoc, sup_eq_left.2 a, sup_eq_left.2 b, add_comm] at c
  have d : len (X • G) (X • F ⊔ Y • H) ≤ len (X • G) (X • F ⊔ Y • G) :=
    len_mono le_rfl (sup_le_sup_left (Sheaf.smul_le_smul_right ‹_› ‹_›) _) (by simp [h.sat_smul, *])
  exact div_le_div_of_nonneg_right (by linarith) h.pos.le

theorem cut_smul (a : Sheaf.Apart U F) (b : Sheaf.Apart U G) : cut (U • F) (U • G) z = rk (sat U) * cut F G z := by
  fresh z Y X h (U.prod (F.prod G))
  simp (disch := off_sites) only [h.cut, smul_comm _ U, ← Sheaf.Apart.smul_sup]
  rw [len_smul_right (by off_sites) (by off_sites) (by simp [h.sat_smul, *]), mul_div_assoc]

theorem IsLat.cut_add (h : IsLat Y X) (a : Sheaf.Apart Y F) (b : Sheaf.Apart Y G) (c : Sheaf.Apart X F) (d : Sheaf.Apart X G) (w : Lat L) :
    Places.cut F G (lat Y X + w) - Places.cut F G (lat Y X) = Places.cut (X • F) (Y • G) w / rk (sat X) := by
  fresh w Y' X' k ((Y.prod X).prod (F.prod G))
  have m := h.mul k
  have e := len_smul_right (I := X') (F := X • G) (F' := X • F ⊔ Y • G) (by off_sites) (by off_sites) (by simp [h.sat_smul, *])
  have s := len_sup_eq (X' • X • G) (X' • Y • G) (X' • X • F ⊔ Y' • Y • G)
  have p : Y' • Y • G ≤ X' • Y • G := Sheaf.smul_le_smul_left (by off_sites) k.le
  rw [sup_eq_left.2 (Sheaf.smul_le_smul_right (by off_sites) (Sheaf.smul_le_smul_left d h.le)), sup_left_comm, sup_eq_left.2 p,
    ← Sheaf.Apart.smul_sup (by off_sites) (by off_sites), e] at s
  simp (disch := off_sites) only [lat_add h k, h.cut, k.cut, m.cut, rk_mul]
  simp only [mul_comm X, mul_comm Y, mul_smul, s]
  have := h.pos; have := k.pos; field_simp; ring

theorem cut_sat (l : F ≤ G) : cut F G z = (rk (sat G) - rk (sat F)) * z.col + cut F (G ⊓ sheaf (sat F)) z := by
  fresh z Y X h ((sheaf (sat F)).prod (F.prod G))
  rw [h.cut_of_le ‹_› ‹_› ‹_› ‹_› l, h.cut_of_le ‹_› (by off_sites) ‹_› (by off_sites) (le_inf l (le_sheaf_sat F)), smul_inf_sheaf ‹_› ‹_›, len_eq, len_eq,
    ← inf_assoc, inf_eq_left.2 (inf_le_left.trans ((smul_le_self X F).trans (le_sheaf_sat F)))]
  simp [sat.mono l]; ring

theorem prod_sup_prod {L : Lin} (F G : L.Sub ι) (F' G' : L.Sub κ) : F.prod F' ⊔ G.prod G' = (F ⊔ G).prod (F' ⊔ G') := by
  refine le_antisymm (by unfold prod; apply sup_le <;> gcongr <;> simp) fun x h => ?_
  obtain ⟨⟨a, p, b, q, e⟩, a', p', b', q', e'⟩ := (mem_prod.1 h).imp mem_sup.1 mem_sup.1
  exact mem_sup.2 ⟨Sum.elim a a', mem_prod.2 ⟨p, p'⟩, Sum.elim b b', mem_prod.2 ⟨q, q'⟩, funext (Sum.rec (congrFun e) (congrFun e'))⟩

theorem cut_prod (F G : L.Sheaf ι) (F' G' : L.Sheaf κ) : cut (F.prod F') (G.prod G') z = cut F G z + cut F' G' z := by
  fresh z Y X h ((F.prod F').prod (G.prod G'))
  simp [h.cut, apart_prod, smul_prod, prod_sup_prod, add_div, *]

theorem cut_map_le (f : Mat ι κ) (l : F ≤ G) : cut (F.map f) ⊤ z - cut (G.map f) ⊤ z ≤ cut F ⊤ z - cut G ⊤ z := by
  fresh z Y X h (((F.map f).prod (G.map f)).prod (F.prod G))
  have m : X • F ≤ X • G := Sheaf.smul_le_smul_right ‹_› l
  have a K : len (X • G) K - len (X • F) K = len (X • G) (X • F ⊔ K) := by rw [sub_eq_iff_eq_add, ← len_sup_eq, sup_eq_left.2 m]
  simp (disch := first | off_sites | exact le_top) only [h.cut_of_le, smul_map, len_map, a, sub_sub_sub_cancel_left, ← sub_div]
  refine div_le_div_of_nonneg_right (len_mono le_rfl (sup_le_sup_left ?_ _) ((sat.mono (smul_le_pow X G)).trans (by simp [h.sat_eq]))) h.pos.le
  exact (smul_comap (F := ⊤) f (by simp)).le.trans inf_le_left

theorem cut_add_cut_le (l : F ≤ G) (l' : G ≤ H) (s : sat H ≤ sat F) : cut F G z + cut G H w ≤ cut F H (w + z) := by
  fresh z Y X h (H.prod (F.prod G))
  fresh w Y' X' k ((Y.prod X).prod (H.prod (F.prod G)))
  have e : sat F = sat H := (sat.mono (l.trans l')).antisymm s
  have e' : sat G = sat H := (sat.mono l').antisymm (s.trans (sat.mono l))
  have t := len_triangle (F := X' • X • F) (G := X' • Y • G) (H := Y' • Y • H) ?_ ?_
  rw [len_smul_right (I := X') (by off_sites) (by off_sites), smul_comm X' Y, smul_comm Y' Y, len_smul_right (I := Y) (by off_sites) (by off_sites)] at t
  any_goals (simp (disch := off_sites) only [sat_smul, e, e', h.sat_eq, k.sat_eq, le_rfl])
  have m := k.mul h
  have := l.trans l'
  simp (disch := off_sites) only [lat_add k h, h.cut_of_le, k.cut_of_le, m.cut_of_le, h.col, k.col, m.col, rk_mul, height_mul, mul_smul, smul_comm Y' Y,
    h.sat_eq, k.sat_eq, e'] at t ⊢
  have := h.pos; have := k.pos; field_simp; linarith

theorem cut_top_eq (h : IsLat Y X) (a : Sheaf.Apart Y F) (b : Sheaf.Apart X F) :
    len (X • F) (Y.pow ι) = rk (sat X) * (Nat.card ι * (lat Y X).col - cut F ⊤ (lat Y X)) := by
  have := h.pos; simp [h.cut_of_le, a, b]; field_simp

theorem IsLat.col_inf (h : IsLat Y X) (z : Lat L) : (lat Y X ⊓ z).col = Places.cut Y X z / rk (sat X) := by
  fresh z Y' X' k (Y.prod X)
  have m := h.min k
  simp (disch := off_sites) only [lat_inf h k, m.col, k.cut, ← Sheaf.mul_def, mul_comm X', mul_comm Y', len_of_ge m.le, rk_mul]; ring

theorem IsLat.col_sub {X' Y' : L.Sheaf Unit} (h : IsLat Y X) (k : IsLat Y' X') (a : Sheaf.Apart Y Y' := by off_sites) (b : Sheaf.Apart X Y' := by off_sites)
    (c : Sheaf.Apart Y X' := by off_sites) (d : Sheaf.Apart X X' := by off_sites) :
    (lat Y X - lat Y' X').col = len (X * Y') (Y * X') / (rk (sat X) * rk (sat X')) := by
  rw [lat_sub h k, (h.diff k).col, len_eq, inf_comm, rk_mul b, k.sat_eq]

end GaussianFoundations.Places
