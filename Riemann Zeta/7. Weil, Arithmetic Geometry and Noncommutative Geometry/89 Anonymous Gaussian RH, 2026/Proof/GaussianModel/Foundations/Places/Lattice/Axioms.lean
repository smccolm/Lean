import GaussianModel.Foundations.Places.Lattice.CutFunction
import GaussianModel.Foundations.Places.Lattice.Limit

noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {X Y X' Y' U : L.Sheaf Unit} {F F' G : L.Sheaf ι}

theorem cut_supermodular (l : F ≤ G) (l' : F' ≤ G) (z : Lat L) : cut F G z + cut F' G z ≤ cut (F ⊔ F') G z + cut (F ⊓ F') G z := by
  fresh z Y X h (F'.prod (F.prod G))
  have := sup_le l l'
  have : F ⊓ F' ≤ G := inf_le_left.trans l
  have a := len_sup_eq (X • F) (X • F ⊓ X • F') (Y • G)
  have b : len (X • F) (X • F' ⊔ Y • G) ≤ len (X • F) (X • F ⊓ X • F' ⊔ Y • G) := len_mono le_rfl (sup_le_sup_right inf_le_right _)
    ((sat.mono (Sheaf.smul_le_smul_right (I := X) ‹_› l)).trans (by simp [h.sat_smul, *]))
  rw [sup_inf_self] at a
  simp (disch := off_sites) only [h.cut_of_le, Sheaf.Apart.smul_sup, Sheaf.Apart.smul_inf, len_sup_eq]
  have := h.pos; field_simp; linarith

theorem IsLat.col_mul_inf (h : IsLat Y X) (k : IsLat U U) (z : Lat L) (a : Sheaf.Apart Y U := by off_sites) (b : Sheaf.Apart X U := by off_sites) :
    (lat (Y * U) (X * U) ⊓ z).col = (lat Y X ⊓ z).col := by
  rw [(h.mul k).col_inf, h.col_inf, rk_mul b, mul_comm Y, mul_comm X, Sheaf.mul_def, Sheaf.mul_def, cut_smul z a.symm b.symm]
  have := k.pos; field_simp

theorem len_mul_le (s : sat Y = sat X) (s' : sat Y' = sat X') (a : Sheaf.Apart Y Y' := by off_sites) (b : Sheaf.Apart X Y' := by off_sites)
    (c : Sheaf.Apart X X' := by off_sites) : len (Y * Y') (X * X') ≤ rk (sat X') * len Y X + rk (sat X) * len Y' X' := by
  rw [← s', ← len_mul_left a b s.le, ← len_mul_right b c s'.le]
  apply len_triangle <;> simp [sat_mul, *]

theorem IsLat.sat_swap (h : IsLat Y X) (k : IsLat Y' X') (b : Sheaf.Apart X Y' := by off_sites) (c : Sheaf.Apart Y X' := by off_sites) :
    sat (X * Y') = sat (Y * X') := by rw [sat_mul b, sat_mul c, h.sat_eq, k.sat_eq]

instance : AddCommMonoid (Lat L) :=
  have c (x y : Lat L) : x + y = y + x := by
    fresh x Y X h (⊤ : L.Sheaf Unit)
    fresh y Y' X' k (Y.prod X)
    rw [lat_add h k, lat_add k h, mul_comm Y, mul_comm X]
  have z (x : Lat L) : x + 0 = x := by
    fresh x Y X h (⊤ : L.Sheaf Unit)
    exact (lat_add h .top).trans (by simp)
  { add_comm := c, add_zero := z, zero_add := fun x => (c ..).trans (z x), nsmul := nsmulRec
    add_assoc := fun x y z => by
      fresh x Y X h (⊤ : L.Sheaf Unit)
      fresh y Y' X' k (Y.prod X)
      fresh z B A l ((Y.prod X).prod (Y'.prod X'))
      rw [lat_add h k, lat_add k l, lat_add (h.mul k) l, lat_add h (k.mul l), mul_assoc, mul_assoc] }

namespace Lat
variable (q x y z x' y' : Lat L)

protected theorem inf_comm : x ⊓ y = y ⊓ x := by
  fresh x Y X h (⊤ : L.Sheaf Unit)
  fresh y Y' X' k (Y.prod X)
  rw [lat_inf h k, lat_inf k h]; simp only [mul_comm, sup_comm]

theorem col_sub : (x - y).col = x.col - (x ⊓ y).col := by
  fresh x Y X h (⊤ : L.Sheaf Unit)
  fresh y Y' X' k (Y.prod X)
  rw [h.col_sub k, lat_inf h k, (h.min k).col, h.col, len, sup_comm]
  simp (disch := off_sites) only [height_mul, rk_mul, h.sat_eq]
  have := h.pos; have := k.pos; field_simp; ring

theorem supermodular : (q ⊓ x).col + (q ⊓ y).col ≤ (q ⊓ (x ⊓ y)).col + (q ⊓ (x ⊔ y)).col := by
  fresh x Y X h (⊤ : L.Sheaf Unit)
  fresh y Y' X' k (Y.prod X)
  simp only [Lat.inf_comm q]
  rw [← h.col_mul_inf k.hi q, ← k.col_mul_inf h.hi q, mul_comm Y', mul_comm X', lat_inf h k, lat_sup h k, (h.mul k.hi).col_inf, (h.hi.mul k).col_inf,
    (h.min k).col_inf, (h.max k).col_inf, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (cut_supermodular (h.mul k.hi).le (h.hi.mul k).le q) (by simp)

theorem col_sub_inf : ((q - x) ⊓ y).col = (q ⊓ (x + y)).col - (q ⊓ x).col ∧ ((q - x) ⊓ y).col ≤ (q ⊓ y).col := by
  fresh q Y X h (⊤ : L.Sheaf Unit)
  fresh x Y' X' k (Y.prod X)
  rw [lat_sub h k, (h.diff k).col_inf, cut_inf]
  constructor
  · rw [h.col_inf, h.col_inf, ← sub_div, k.cut_add ‹_› ‹_› ‹_› ‹_›, rk_mul (by off_sites), k.sat_eq, mul_comm Y, mul_comm X, div_div, mul_comm (rk _)]; rfl
  · rw [← h.col_mul_inf k.lo y, (h.mul k.lo).col_inf]
    exact div_le_div_of_nonneg_right (cut_anti y (h.lo.mul k).le _) (by simp)

theorem col_add_sub_add : (x + y - (x' + y')).col ≤ (x - x').col + (y - y').col := by
  fresh x Y X h (⊤ : L.Sheaf Unit)
  fresh x' Y' X' h' (Y.prod X)
  fresh y B A k ((Y.prod X).prod (Y'.prod X'))
  fresh y' B' A' k' (((Y.prod X).prod (Y'.prod X')).prod (B.prod A))
  have t := len_mul_le (h.sat_swap h') (k.sat_swap k')
  rw [lat_add h k, lat_add h' k', (h.mul k).col_sub (h'.mul k'), h.col_sub h', k.col_sub k', mul_mul_mul_comm X, mul_mul_mul_comm Y]
  simp (disch := off_sites) only [rk_mul, h.sat_eq, k.sat_eq] at t ⊢
  have := h.pos; have := k.pos; have := h'.pos; have := k'.pos; field_simp; linarith

theorem col_sub_sub_sub : (x - y - (x' - y')).col ≤ (x + y' - (x' + y)).col := by
  fresh x Y X h (⊤ : L.Sheaf Unit)
  fresh x' Y' X' h' (Y.prod X)
  fresh y B A k ((Y.prod X).prod (Y'.prod X'))
  fresh y' B' A' k' (((Y.prod X).prod (Y'.prod X')).prod (B.prod A))
  rw [lat_add h k', lat_add h' k, (h.mul k').col_sub (h'.mul k), lat_sub h k, lat_sub h' k', (h.diff k).col_sub (h'.diff k')]
  simp (disch := off_sites) only [rk_mul, k.sat_eq, k'.sat_eq, Sheaf.Apart.mul_inf, Sheaf.Apart.inf_mul]
  refine div_le_div_of_nonneg_right ((len_inf_right ?_ _).trans_eq (by congr 1 <;> ac_rfl)) (by simp [mul_nonneg]) |>.trans_eq (congrArg _ (by ring))
  simp (disch := off_sites) only [sat_mul, h.sat_eq, h'.sat_eq, k.sat_eq, k'.sat_eq, le_rfl]

theorem col_sup_sub : |((x - z) ⊔ (y - z)).col - (x ⊔ y - z).col| ≤ (z - z).col := by
  suffices ∀ z' : Lat L, |((x - z) ⊔ (y - z')).col - (x ⊔ y - z).col| ≤ max (z - z').col (z' - z).col by simpa using this z
  intro z'
  fresh x Y X h (⊤ : L.Sheaf Unit)
  fresh y Y' X' h' (Y.prod X)
  fresh z B A k ((Y.prod X).prod (Y'.prod X'))
  fresh z' B' A' k' (((Y.prod X).prod (Y'.prod X')).prod (B.prod A))
  have t {P R : L.Sheaf Unit} (s : sat P = sat R) (a : Sheaf.Apart (X * Y') P) (b : Sheaf.Apart (X * Y') R) (C) :
      height (C ⊓ X * Y' * R) - height (C ⊓ X * Y' * P) ≤ rk (sat (X * Y')) * len P R := by
    have e : sat (X * Y' * P) = sat (X * Y' * R) := by rw [sat_mul a, sat_mul b, s]
    rw [← len_mul_right a b s.le, inf_comm C, inf_comm C]
    linarith [len_inf_right e.le C, len_swap (X * Y' * P ⊓ C) (X * Y' * R ⊓ C), len_nonneg (F := X * Y' * R ⊓ C) (G := X * Y' * P ⊓ C) (by simp [e])]
  have a := t (k.sat_swap k') (by off_sites) (by off_sites) (Y * A * (X' * B'))
  have b := t (k.sat_swap k').symm (by off_sites) (by off_sites) (Y * A * (X' * B'))
  have e := len_mul_left (I := X * X' * B) (I' := (Y * X' ⊓ X * Y') * A ⊓ X * X' * B) (J := B') (by off_sites) (by off_sites) ((h.max h').diff k).sat_eq.ge
  rw [len_of_ge ((h.max h').diff k).le, len_of_ge (((h.max h').diff k).mul k'.lo).le] at e
  replace a := t (k.sat_swap k') (by off_sites) (by off_sites) (Y * A * (X' * B') ⊓ X * B * (X' * B'))
  replace b := t (k.sat_swap k').symm (by off_sites) (by off_sites) (Y * A * (X' * B') ⊓ X * B * (X' * B'))
  have u : ((Y * X' ⊓ X * Y') * A ⊓ X * X' * B) * B' = Y * A * (X' * B') ⊓ X * B * (X' * B') ⊓ X * Y' * (A * B') := by
    simp (disch := off_sites) only [Sheaf.Apart.inf_mul]; ac_rfl
  have v : (Y * A ⊓ X * B) * (X' * B') ⊓ X * B * (Y' * A' ⊓ X' * B') = Y * A * (X' * B') ⊓ X * B * (X' * B') ⊓ X * Y' * (B * A') := by
    simp (disch := off_sites) only [Sheaf.Apart.inf_mul, Sheaf.Apart.mul_inf]; ac_rfl
  rw [u, mul_assoc (X * X'), mul_mul_mul_comm X X'] at e
  rw [k.col_sub k', k'.col_sub k, lat_sub h k, lat_sub h' k', lat_sup h h', lat_sub (h.max h') k, lat_sup (h.diff k) (h'.diff k'),
    ((h.diff k).max (h'.diff k')).col, ((h.max h').diff k).col, v, mul_comm A', mul_comm B', abs_sub_le_iff]
  simp (disch := off_sites) only [rk_mul, k.sat_eq, k'.sat_eq, h'.sat_eq] at a b e ⊢
  have := h.pos; have := k.pos; have := h'.pos; have := k'.pos
  refine ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩ <;> field_simp <;> linarith

end Lat

instance : Lattices (Lat L) where
  col := Lat.col
  inf_comm := Lat.inf_comm
  sup_comm x y := by
    fresh x Y X h (⊤ : L.Sheaf Unit)
    fresh y Y' X' k (Y.prod X)
    rw [lat_sup h k, lat_sup k h]; simp only [mul_comm, inf_comm]
  inf_assoc x y z := by
    fresh x Y X h (⊤ : L.Sheaf Unit)
    fresh y Y' X' k (Y.prod X)
    fresh z B A l ((Y.prod X).prod (Y'.prod X'))
    rw [lat_inf h k, lat_inf k l, lat_inf (h.min k) l, lat_inf h (k.min l)]
    simp (disch := off_sites) only [Sheaf.Apart.sup_mul, Sheaf.Apart.mul_sup, mul_assoc, sup_assoc]
  sup_assoc x y z := by
    fresh x Y X h (⊤ : L.Sheaf Unit)
    fresh y Y' X' k (Y.prod X)
    fresh z B A l ((Y.prod X).prod (Y'.prod X'))
    rw [lat_sup h k, lat_sup k l, lat_sup (h.max k) l, lat_sup h (k.max l)]
    simp (disch := off_sites) only [Sheaf.Apart.inf_mul, Sheaf.Apart.mul_inf, mul_assoc, inf_assoc]
  col_nonneg x := by simpa [cut_bot] using cut_nonneg x ⊥ (⊤ : L.Sheaf Unit)
  col_add x y := by
    fresh x Y X h (⊤ : L.Sheaf Unit)
    fresh y Y' X' k (Y.prod X)
    rw [lat_add h k, (h.mul k).col, h.col, k.col]
    simp (disch := off_sites) only [height_mul, rk_mul, h.sat_eq, k.sat_eq]
    have := h.pos; have := k.pos; field_simp; ring
  col_sup x y := by
    fresh x Y X h (⊤ : L.Sheaf Unit)
    fresh y Y' X' k (Y.prod X)
    rw [lat_sup h k, lat_inf h k, (h.min k).col, (h.max k).col, h.col, k.col, eq_sub_of_add_eq (height_sup_add_inf ..)]
    simp (disch := off_sites) only [height_mul, rk_mul, h.sat_eq, k.sat_eq]
    have := h.pos; have := k.pos; field_simp; ring
  col_sub := Lat.col_sub
  supermodular := Lat.supermodular
  col_sub_inf q x y := (Lat.col_sub_inf q x y).1
  col_sub_inf_le q x y := (Lat.col_sub_inf q x y).2
  col_inf_sup_le q x y := by
    fresh x Y X h (⊤ : L.Sheaf Unit)
    fresh y Y' X' k (Y.prod X)
    rw [q.inf_comm, q.inf_comm, lat_sup h k, lat_add h k, (h.max k).col_inf, (h.mul k).col_inf]
    exact div_le_div_of_nonneg_right (cut_anti q (le_inf (h.lo.mul k).le (h.mul k.lo).le) _) (by simp)
  col_add_sub_add := Lat.col_add_sub_add
  col_sub_sub_sub := Lat.col_sub_sub_sub
  col_sup_sub := Lat.col_sup_sub

@[simp] theorem col_eq (x : Lat L) : col x = x.col := rfl

theorem IsLat.col_sub_le (h : IsLat Y X) (k : IsLat Y' X') (l : Y ≤ Y') (l' : X' ≤ X) (z : Lat L) : (lat Y' X' - z).col ≤ (lat Y X - z).col := by
  fresh z B A m ((Y.prod X).prod (Y'.prod X'))
  rw [h.col_sub m, k.col_sub m, (h.upper (l.trans k.le) l').sat_eq]
  exact div_le_div_of_nonneg_right (len_mono (Sheaf.Apart.mul_le_mul_left (by off_sites) l') (Sheaf.Apart.mul_le_mul_left (by off_sites) l)
    (h.sat_swap m).le) (by simp [mul_nonneg])

end GaussianFoundations.Places
