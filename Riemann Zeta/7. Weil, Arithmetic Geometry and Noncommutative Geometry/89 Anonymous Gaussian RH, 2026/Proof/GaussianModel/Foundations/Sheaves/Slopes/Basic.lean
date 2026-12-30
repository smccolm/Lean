-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Basic
import GaussianModel.Foundations.Slopes.RankDegreeLattice

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] [Core L] {ι κ : Type} {β : Type*} [Finite ι] [Finite κ]

/-- Construction for slopes used in `Sheaf.H0_eq`, `Sheaf.le_H0`. -/
def H0 (F' F : L.Sheaf ι) (w : ℝ) : ℝ := sSup ((fun G => height F' - height G + w * (rk (sat G) - rk (sat F'))) '' Set.Icc F' F)

/-- Construction for slopes used in `Sheaf.H1_eq`, `Sheaf.le_H1`. -/
def H1 (F' F : L.Sheaf ι) (w : ℝ) : ℝ := H0 F' F w - (height F' - height F + w * (rk (sat F) - rk (sat F')))

/-- Predicate for slopes used in `Sheaf.Below.sub`, `Sheaf.Below.inf`. -/
def Below (F' F : L.Sheaf ι) (a : ℝ) : Prop := ∀ G, F' ≤ G → G ≤ F → height F' - height G ≤ a * (rk (sat G) - rk (sat F'))

/-- Predicate for slopes used in `Sheaf.above_eq`, `Sheaf.above_iff`. -/
def Above (F' F : L.Sheaf ι) (a : ℝ) : Prop := ∀ G, F' ≤ G → G ≤ F → a * (rk (sat F) - rk (sat G)) ≤ height G - height F

open Classical in
/-- Construction for slopes used in `Sheaf.Step_eq`, `Sheaf.le_Step`. -/
def Step (F' F : L.Sheaf ι) (a : ℝ) : L.Sheaf ι := if h : ∃ G, IsGreatest {G | F' ≤ G ∧ G ≤ F ∧ Above F' G a} G then h.choose else F'

variable {F' F G' G : L.Sheaf ι} {K' K : L.Sheaf κ} {a b v w C : ℝ}

/-- Construction for slopes used in `Sheaf.lattice_mor`, `Sheaf.H0_eq`. -/
theorem lattice : HarderNarasimhanLattice (fun _ : L.Sheaf ι => True) (fun F => rk (sat F)) fun F => -height F where
  sup _ _ := trivial
  inf _ _ := trivial
  mono _ _ h := rk_mono (sat.mono h)
  modular _ _ := by simp only [Hom.map_sup, Hom.map_inf, rk_sup_add_inf]
  supermodular {F G} _ _ := by linarith [height_sup_add_inf F G]
  torsion _ _ h e := neg_lt_neg (height_lt h (sat_eq_of_rk_le h.le e.ge).ge)
  bounded _ := ⟨0, by simp⟩

theorem toPair (h : F' ≤ F) : HarderNarasimhanLattice.Pair (fun _ => True) F' F := ⟨trivial, trivial, h⟩

theorem H0_eq : H0 F' F = lattice.h0 F' F := by
  ext w; simp only [H0, HarderNarasimhanLattice.h0, neg_sub_neg, true_and]; rfl
theorem H1_eq : H1 F' F = lattice.h1 F' F := by ext w; simp only [H1, HarderNarasimhanLattice.h1, H0_eq, neg_sub_neg]
theorem below_eq : Below F' F a ↔ lattice.Le F' F a := by simp only [Below, HarderNarasimhanLattice.Le, neg_sub_neg, true_imp_iff]
theorem above_eq : Above F' F a ↔ lattice.QuotientSlopesGe F' F a := by simp only [Above, HarderNarasimhanLattice.QuotientSlopesGe, neg_sub_neg, true_imp_iff]

theorem rk_sat_fibre (f : Mat ι κ) (F : L.Sheaf ι) (K : L.Sheaf κ) :
    rk (sat (F ⊓ K.comap f)) + rk (sat (F.map f ⊔ K)) = rk (sat F) + rk (sat K) := by
  have h := rk_exact f (sat F ⊓ (sat K).comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at h
  rw [Hom.map_inf, Hom.map_sup, Hom.map_map, Hom.map_comap]
  linarith [rk_exact f (sat F), rk_sup_add_inf ((sat F).map f) (sat K)]

theorem lattice_mor (f : Mat ι κ) : HarderNarasimhanLattice.Mor (lattice (L := L)) lattice (map f) (comap f) :=
  ⟨gc f, id, fun _ _ => trivial, fun _ _ => rk_sat_fibre .., fun {F K} _ _ => by linarith [height_fibre f F K]⟩

theorem le_H0 (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : height F' - height G + w * (rk (sat G) - rk (sat F')) ≤ H0 F' F w := by
  rw [H0_eq]; linarith [lattice.le_h0 (toPair (h.trans h')) trivial h h' w]

theorem H0_le (h : F' ≤ F) (H : ∀ G, F' ≤ G → G ≤ F → height F' - height G + w * (rk (sat G) - rk (sat F')) ≤ C) : H0 F' F w ≤ C := by
  rw [H0_eq]; exact lattice.h0_le (toPair h) fun G _ l l' => by linarith [H G l l']

theorem H0_sub_H1 (F' F : L.Sheaf ι) (w : ℝ) : H0 F' F w - H1 F' F w = height F' - height F + w * (rk (sat F) - rk (sat F')) :=
  sub_sub_cancel ..

theorem H0_bot (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ F w = w * rk (sat F) - height F + H1 ⊥ F w := by
  simp only [H1, height_bot, Lax.map_bot, rk_bot]; ring

theorem le_H1 (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : height F - height G - w * (rk (sat F) - rk (sat G)) ≤ H1 F' F w := by
  rw [H1]; linarith [le_H0 h h' w]

theorem H1_le (h : F' ≤ F) (H : ∀ G, F' ≤ G → G ≤ F → height F - height G - w * (rk (sat F) - rk (sat G)) ≤ C) : H1 F' F w ≤ C := by
  rw [H1_eq]; exact lattice.h1_le (toPair h) fun G _ l l' => by linarith [H G l l']

theorem H0_nonneg (h : F' ≤ F) (w : ℝ) : 0 ≤ H0 F' F w := by simpa using le_H0 le_rfl h w
theorem H1_nonneg (h : F' ≤ F) (w : ℝ) : 0 ≤ H1 F' F w := by simpa using le_H1 h le_rfl w
@[simp] theorem H0_self (F : L.Sheaf ι) (w : ℝ) : H0 F F w = 0 := by rw [H0_eq]; exact lattice.h0_self trivial w
@[simp] theorem H1_self (F : L.Sheaf ι) (w : ℝ) : H1 F F w = 0 := by simp [H1]
theorem H0_mono (h : F' ≤ F) : Monotone (H0 F' F) := by rw [H0_eq]; exact lattice.h0_mono (toPair h)
theorem H1_anti (h : F' ≤ F) : Antitone (H1 F' F) := by rw [H1_eq]; exact lattice.h1_anti (toPair h)
theorem continuous_H0 (h : F' ≤ F) : Continuous (H0 F' F) := by rw [H0_eq]; exact lattice.continuous_h0 (toPair h)
theorem continuous_H1 (h : F' ≤ F) : Continuous (H1 F' F) := by rw [H1_eq]; exact lattice.continuous_h1 (toPair h)

theorem H0_le_add (h : F' ≤ F) (l : v ≤ w) : H0 F' F w ≤ H0 F' F v + (w - v) * (rk (sat F) - rk (sat F')) := by
  rw [H0_eq]; exact lattice.h0_le_add (toPair h) l

theorem H0_sub_le (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : H0 F' G w ≤ H0 F' F w := H0_le h fun _ l l' => le_H0 l (l'.trans h') w
theorem H1_quot_le (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : H1 G F w ≤ H1 F' F w := H1_le h' fun _ l l' => le_H1 (h.trans l) l' w

theorem H0_sub_le_add (h : F' ≤ G) (h' : G ≤ F) (l : -w ≤ a) : H0 F' G w ≤ (w + a) * (rk (sat G) - rk (sat F')) + H0 F' F (-a) := by
  simp only [H0_eq]; exact lattice.h0_sub_le_add (toPair h) (toPair h') l

theorem H0_subadd (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : H0 F' F w ≤ H0 F' G w + H0 G F w := by
  simp only [H0_eq]; exact lattice.h0_subadd (toPair h) (toPair h') w

theorem H1_subadd (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : H1 F' F w ≤ H1 F' G w + H1 G F w := by
  simp only [H1]; linarith [H0_subadd h h' w]

theorem H0_inf_inf (h : F' ≤ F) (h' : G' ≤ G) (w : ℝ) : H0 (F' ⊓ G') (F ⊓ G) w ≤ H0 F' F w + H0 G' G w := by
  simp only [H0_eq]; exact lattice.h0_inf_inf (toPair h) (toPair h') w

theorem H1_sup_sup (h : F' ≤ F) (h' : G' ≤ G) (w : ℝ) : H1 (F' ⊔ G') (F ⊔ G) w ≤ H1 F' F w + H1 G' G w := by
  simp only [H1_eq]; exact lattice.h1_sup_sup (toPair h) (toPair h') w

theorem H0_finsetInf_le {s : Finset β} {F' F : β → L.Sheaf ι} (h : ∀ k ∈ s, F' k ≤ F k) (w : ℝ) :
    H0 (s.inf F') (s.inf F) w ≤ ∑ k ∈ s, H0 (F' k) (F k) w := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.inf_cons, Finset.sum_cons]; linarith [ih h.2, H0_inf_inf h.1 (Finset.inf_mono_fun h.2) w]

theorem H1_finsetSup_le {s : Finset β} {F' F : β → L.Sheaf ι} (h : ∀ k ∈ s, F' k ≤ F k) (w : ℝ) :
    H1 (s.sup F') (s.sup F) w ≤ ∑ k ∈ s, H1 (F' k) (F k) w := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.sup_cons, Finset.sum_cons]; linarith [ih h.2, H1_sup_sup h.1 (Finset.sup_mono_fun h.2) w]

theorem H0_le_of_map (f : Mat ι κ) (h : K' ≤ K) (l : F.map f ≤ K) (e : F ⊓ K'.comap f = F') (w : ℝ) : H0 F' F w ≤ H0 K' K w := by
  simp only [H0_eq]; exact (lattice_mor f).h0_le (toPair (e ▸ inf_le_left)) (toPair h) l e w

theorem H0_comap_le (f : Mat ι κ) (h : K' ≤ K) (w : ℝ) : H0 (K'.comap f) (K.comap f) w ≤ H0 K' K w :=
  H0_le_of_map f h ((gc f).l_u_le K) (inf_eq_right.2 (comap_mono f h)) w

theorem H1_map_le (f : Mat ι κ) (h : F' ≤ F) (w : ℝ) : H1 (F'.map f) (F.map f) w ≤ H1 F' F w := by
  simp only [H1_eq]; exact (lattice_mor f).h1_le (toPair h) (toPair (map_mono f h)) le_rfl (sup_eq_left.2 (map_mono f h)) w

theorem H0_map_sup (f : Mat ι κ) (F : L.Sheaf ι) (G : L.Sheaf κ) (w : ℝ) : H0 G (F.map f ⊔ G) w = H0 (F ⊓ G.comap f) F w := by
  simp only [H0_eq]
  exact (lattice_mor f).h0_eq (toPair inf_le_left) (toPair le_sup_right) (map_le_iff.2 inf_le_right) rfl
    (by linarith [rk_sat_fibre f F G]) (by linarith [height_fibre f F G]) rfl w

theorem H1_map_sup (f : Mat ι κ) (F : L.Sheaf ι) (G : L.Sheaf κ) (w : ℝ) : H1 G (F.map f ⊔ G) w = H1 (F ⊓ G.comap f) F w := by
  rw [H1, H1, H0_map_sup]; linear_combination height_fibre f F G - w * rk_sat_fibre f F G

theorem H0_sup (F G : L.Sheaf ι) (w : ℝ) : H0 G (F ⊔ G) w = H0 (F ⊓ G) F w := by simpa using H0_map_sup 1 F G w
theorem H1_sup (F G : L.Sheaf ι) (w : ℝ) : H1 G (F ⊔ G) w = H1 (F ⊓ G) F w := by simpa using H1_map_sup 1 F G w
theorem H0_map (f : Mat ι κ) (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ (F.map f) w = H0 (F ⊓ ker f) F w := by simpa using H0_map_sup f F ⊥ w
theorem H1_map (f : Mat ι κ) (F : L.Sheaf ι) (w : ℝ) : H1 ⊥ (F.map f) w = H1 (F ⊓ ker f) F w := by simpa using H1_map_sup f F ⊥ w

theorem inf_comap_map_eq {f : Mat ι κ} (h : F' ≤ F) (k : F ⊓ ker f ≤ F') : F ⊓ (F'.map f).comap f = F' := by
  rw [comap_map, inf_comm, sup_inf_assoc_of_le _ h, inf_comm, sup_eq_left.2 k]

theorem H0_map_eq {f : Mat ι κ} (h : F' ≤ F) (k : F ⊓ ker f ≤ F') (w : ℝ) : H0 (F'.map f) (F.map f) w = H0 F' F w := by
  simpa only [inf_comap_map_eq h k, sup_eq_left.2 (map_mono f h)] using H0_map_sup f F (F'.map f) w

theorem H1_map_eq {f : Mat ι κ} (h : F' ≤ F) (k : F ⊓ ker f ≤ F') (w : ℝ) : H1 (F'.map f) (F.map f) w = H1 F' F w := by
  simpa only [inf_comap_map_eq h k, sup_eq_left.2 (map_mono f h)] using H1_map_sup f F (F'.map f) w

theorem inf_ker_pull_le (e : κ ≃ ι) : F ⊓ ker (.pull e) ≤ F' := fun x h => by
  have : ∀ k, x (e k) = 0 := by simpa [funext_iff] using (mem_inf.1 h).2
  rw [show x = 0 from funext (e.surjective.forall.2 this)]; exact zero_mem _

theorem H0_reindex (e : ι ≃ κ) (h : F' ≤ F) (w : ℝ) : H0 (F'.reindex e) (F.reindex e) w = H0 F' F w := by
  simp only [reindex_eq_map, H0_map_eq h (inf_ker_pull_le _)]

theorem H1_reindex (e : ι ≃ κ) (h : F' ≤ F) (w : ℝ) : H1 (F'.reindex e) (F.reindex e) w = H1 F' F w := by
  simp only [reindex_eq_map, H1_map_eq h (inf_ker_pull_le _)]

theorem H1_torsion (h : F' ≤ F) (s : sat F ≤ sat F') (w : ℝ) : H1 F' F w = 0 := by
  refine (H1_le h fun G l l' => ?_).antisymm (H1_nonneg h w)
  have t := s.trans (sat.mono l)
  rw [t.antisymm (sat.mono l')]; linarith [height_anti l' t]

theorem H0_torsion (h : F' ≤ F) (s : sat F ≤ sat F') (w : ℝ) : H0 F' F w = height F' - height F := by
  simpa [H1_torsion h s, s.antisymm (sat.mono h)] using H0_sub_H1 F' F w

theorem H1_le_of_sat_le (h : F' ≤ G) (h' : G ≤ F) (s : sat F ≤ sat G) (w : ℝ) : H1 F' F w ≤ H1 F' G w := by
  simpa [H1_torsion h' s] using H1_subadd h h' w

theorem H1_quot_torsion (h : F' ≤ G) (h' : G ≤ F) (s : sat G ≤ sat F') (w : ℝ) : H1 G F w = H1 F' F w :=
  (H1_quot_le h h' w).antisymm (by simpa [H1_torsion h s] using H1_subadd h h' w)

theorem H0_quot_torsion (h : F' ≤ G) (h' : G ≤ F) (s : sat G ≤ sat F') (w : ℝ) : H0 F' F w = height F' - height G + H0 G F w := by
  have := H1_quot_torsion h h' s w
  rw [H1, H1, s.antisymm (sat.mono h)] at this; linarith

theorem H1_le_of_map {G' G : L.Sheaf κ} (f : Mat ι κ) (h : F' ≤ F) (h' : G' ≤ G) (l' : F'.map f ≤ G') (l : F.map f ≤ G)
    (s : sat G ≤ (sat F).map f ⊔ sat G') (w : ℝ) : H1 G' G w ≤ H1 F' F w := by
  refine (H1_le_of_sat_le le_sup_right (sup_le l h') (by rwa [Hom.map_sup, Hom.map_map]) w).trans ?_
  rw [H1_map_sup]; exact H1_quot_le (le_inf h (map_le_iff.1 l')) inf_le_left w

theorem below_iff (h : F' ≤ F) : Below F' F a ↔ H0 F' F (-a) ≤ 0 := by rw [below_eq, H0_eq]; exact lattice.le_iff (toPair h)
theorem above_iff (h : F' ≤ F) : Above F' F a ↔ H1 F' F (-a) ≤ 0 := by rw [above_eq, H1_eq]; exact lattice.ge_iff (toPair h)
@[simp] theorem below_self (F : L.Sheaf ι) (a : ℝ) : Below F F a := by simp [below_iff]
@[simp] theorem above_self (F : L.Sheaf ι) (a : ℝ) : Above F F a := by simp [above_iff]

theorem below_bot (F : L.Sheaf ι) : Below ⊥ F 0 := fun G _ _ => by simp

theorem above_of_height (h : height F = 0) (F' : L.Sheaf ι) : Above F' F 0 := fun G _ _ => by simp [h]

theorem above_top (F : L.Sheaf ι) : Above F ⊤ 0 := above_of_height height_top F

namespace Below
theorem mono (H : Below F' F a) (l : a ≤ b) : Below F' F b := below_eq.2 ((below_eq.1 H).mono trivial l)
theorem sub (H : Below F' F a) (l : G ≤ F) : Below F' G a := fun _ h h' => H _ h (h'.trans l)
theorem H0_eq (H : Below F' F a) (h : F' ≤ F) (l : a + w ≤ 0) : H0 F' F w = 0 := by rw [Sheaf.H0_eq]; exact (below_eq.1 H).h0_eq (toPair h) l

theorem H0_le (H : Below F' F a) (h : F' ≤ F) (w : ℝ) : H0 F' F w ≤ max (a + w) 0 * (rk (sat F) - rk (sat F')) := by
  rw [Sheaf.H0_eq]; exact (below_eq.1 H).h0_le (toPair h) w

theorem trans (H : Below F' G a) (H' : Below G F a) (h : F' ≤ G) (h' : G ≤ F) : Below F' F a :=
  below_eq.2 ((below_eq.1 H).trans (below_eq.1 H') (toPair h) (toPair h'))

theorem inf (H : Below F' F a) (H' : Below G' G a) (h : F' ≤ F) (h' : G' ≤ G) : Below (F' ⊓ G') (F ⊓ G) a :=
  below_eq.2 ((below_eq.1 H).inf (below_eq.1 H') (toPair h) (toPair h'))

theorem of_map (H : Below K' K a) (f : Mat ι κ) (h : K' ≤ K) (l : F.map f ≤ K) (e : F ⊓ K'.comap f = F') : Below F' F a :=
  (below_iff (e ▸ inf_le_left)).2 ((H0_le_of_map f h l e _).trans ((below_iff h).1 H))

theorem saturated (H : Below F' F a) (h : F' ≤ F) : F ⊓ sheaf (sat F') = F' := by
  have l := le_inf h (le_sheaf_sat F')
  have s : sat (F ⊓ sheaf (sat F')) = sat F' := by simpa using sat.mono h
  have := H _ l inf_le_left
  rw [s] at this; exact (eq_of_le l s.le (by linarith)).symm

end Below

namespace Above
theorem mono (H : Above F' F a) (l : b ≤ a) : Above F' F b := above_eq.2 ((above_eq.1 H).mono trivial l)
theorem quot (H : Above F' F a) (l : F' ≤ G) : Above G F a := fun _ h h' => H _ (l.trans h) h'
theorem H1_eq (H : Above F' F a) (h : F' ≤ F) (l : 0 ≤ a + w) : H1 F' F w = 0 := by rw [Sheaf.H1_eq]; exact (above_eq.1 H).h1_eq (toPair h) l

theorem H0_eq (H : Above F' F a) (h : F' ≤ F) (l : 0 ≤ a + w) : H0 F' F w = height F' - height F + w * (rk (sat F) - rk (sat F')) := by
  rw [← H0_sub_H1, H.H1_eq h l, sub_zero]

theorem trans (H : Above F' G a) (H' : Above G F a) (h : F' ≤ G) (h' : G ≤ F) : Above F' F a :=
  above_eq.2 ((above_eq.1 H).trans (above_eq.1 H') (toPair h) (toPair h'))

theorem sup (H : Above F' F a) (H' : Above G' G a) (h : F' ≤ F) (h' : G' ≤ G) : Above (F' ⊔ G') (F ⊔ G) a :=
  above_eq.2 ((above_eq.1 H).sup (above_eq.1 H') (toPair h) (toPair h'))

theorem finsetSup {s : Finset β} {F : β → L.Sheaf ι} (H : ∀ k ∈ s, Above ⊥ (F k) a) : Above ⊥ (s.sup F) a :=
  Finset.sup_induction (p := (Above ⊥ · a)) (by simp) (fun _ h _ h' => by simpa using Above.sup h h' bot_le bot_le) H

theorem of_map (H : Above F' F a) (f : Mat ι κ) (h : F' ≤ F) (h' : K' ≤ K) (l' : F'.map f ≤ K') (l : F.map f ≤ K)
    (s : sat K ≤ (sat F).map f ⊔ sat K') : Above K' K a := (above_iff h').2 ((H1_le_of_map f h h' l' l s _).trans ((above_iff h).1 H))

theorem map (H : Above ⊥ F a) (f : Mat ι κ) : Above ⊥ (F.map f) a := H.of_map f bot_le bot_le (by simp) le_rfl (by simp [Hom.map_map])

theorem of_sat_le (H : Above F' G a) (h : F' ≤ G) (h' : G ≤ F) (s : sat F ≤ sat G) : Above F' F a :=
  (above_iff (h.trans h')).2 ((H1_le_of_sat_le h h' s _).trans ((above_iff h).1 H))

theorem le_of_below (H : Above G' G b) (H' : Below F' F a) (l : a < b) (h : F' ≤ F) (h' : G' ≤ G) (m' : G' ≤ F') (m : G ≤ F) : G ≤ F' := by
  have p := H (G ⊓ F') (le_inf h' m') inf_le_left
  have q := H' (G ⊔ F') le_sup_right (sup_le m h)
  have r := lattice.modular (x := G) (y := F') trivial trivial
  have s := sat_eq_of_rk_le (le_sup_right : F' ≤ G ⊔ F') <| by
    rw [show rk (sat G) - rk (sat (G ⊓ F')) = rk (sat (G ⊔ F')) - rk (sat F') by linarith] at p
    nlinarith [height_sup_add_inf G F']
  rw [← H'.saturated h, s]; exact le_inf m (le_sup_left.trans (le_sheaf_sat _))

end Above

theorem H0_bot_le (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ F w ≤ max w 0 * rk (sat F) := by simpa [rk_bot] using (below_bot F).H0_le bot_le w

theorem H0_top (F : L.Sheaf ι) (h : 0 ≤ w) : H0 F ⊤ w = height F + w * (Nat.card ι - rk (sat F)) := by
  simpa using (above_top F).H0_eq (w := w) le_top (by simpa)

end GaussianFoundations.Sheaf
