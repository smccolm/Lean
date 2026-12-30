-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Height.DefinableSubspaces

noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology Lin.Sub
open scoped ENNReal

variable {R J : Type} [Ring R] {ι κ : Type} [Fintype ι] [Fintype κ] {O : Subring (RealShiftAlgebra R)} {ℓ : ConstFun J (RealShiftAlgebra R)}

variable (R) in
open Classical in
/-- Construction for local degrees used in `Cube.dg_anti₂`, `Cube.dom_one_dg`. -/
def dg (a : ι → ℝ) : Rows R ι := .of fun i => Pi.single i (sh R (a i))

theorem shiftDiagonal_eq [DecidableEq ι] (a : ι → ℝ) : dg R a = .of fun i => Pi.single i (sh R (a i)) := by unfold dg; congr!

@[simp] theorem shiftDiagonal_zero : dg R (0 : ι → ℝ) = 1 := by
  classical
  rw [← rows_one, rows, lift_one, shiftDiagonal_eq]
  exact congrArg Rows.of (funext₂ fun i k => by simp [Matrix.one_eq_pi_single])

theorem up_shiftDiagonal (e : ℝ) (a : ι → ℝ) : up e (dg R fun i => a i + e) = dg R a := by
  classical
  simp only [shiftDiagonal_eq, up, Rows.map_of, upL_apply, ← Pi.single_smul, smul_eq_mul, ← sh_add, neg_add_cancel_comm_assoc]

theorem dg_map_lin_le_of_single_mem {a : ι → ℝ} {a' : κ → ℝ} {f : Matrix κ ι R}
    (h : ∀ k i, AddMonoidAlgebra.single (a' k - a i) (f k i) ∈ O) : RowsInSpan O ((dg R a').map (lin f)) (dg R a) := by
  classical
  rw [shiftDiagonal_eq, shiftDiagonal_eq, Rows.map_of]; rintro _ ⟨k, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun O).2 ⟨fun i => ⟨_, h k i⟩, funext fun i => ?_⟩
  simp [lin_apply, Pi.single_apply, Subring.smul_def, lift, sh]

theorem dg_anti₂ [IsOrder O] {a a' : ι → ℝ} (h : a ≤ a') : RowsInSpan O (dg R a') (dg R a) := by
  classical
  simpa using dg_map_lin_le_of_single_mem (O := O) (a := a) (a' := a') (f := 1) fun k i => by
    obtain rfl | e := eq_or_ne k i
    exacts [by rw [Matrix.one_apply_eq]; exact IsOrder.sh_mem (sub_nonneg.2 (h k)), by simp [e]]

theorem dom_one_dg (a : ι → ℝ) : Dom 1 (dg R a) := by
  classical
  have := (dg_map_lin_le_of_single_mem (O := (⊤ : Subring (RealShiftAlgebra R))) (a := a) (a' := 0) (f := (1 : Matrix ι ι R)) (by simp)).dom
  rwa [map_lin_one, shiftDiagonal_zero] at this

theorem dg_sum_elim_eq_map_sup_map [DecidableEq ι] [DecidableEq κ] (a : ι → ℝ) (b : κ → ℝ) : dg R (Sum.elim a b) =
    (dg R a).map (lin (fromCols 1 0)) ⊔ (dg R b).map (lin (fromCols 0 1)) := by
  simp only [shiftDiagonal_eq, Rows.map_of]
  refine Rows.ext (Eq.trans (congrArg Set.range ?_) (Set.Sum.elim_range ..))
  funext i k; cases i <;> cases k <;>
    simp [lin_apply, lift, Pi.single_apply, Matrix.one_apply, eq_comm, -AddMonoidAlgebra.singleZeroRingHom_apply]

theorem rows_ofMat_le (f : Mat ι κ) : RowsInSpan O (rows (ofMat R f)) 1 := by
  simpa using dg_map_lin_le_of_single_mem (O := O) (a := 0) (a' := 0) (f := ofMat R f) fun k i => by
    simpa [ofMat, AddMonoidAlgebra.intCast_def] using intCast_mem O (f.row k i)

theorem map_fst_graph [DecidableEq ι] (f : Matrix κ ι R) (B) (m : Rows R ι) :
    (m.map (lin (fromCols 1 0))).map (graphMap f B) = m := by
  ext; simp [graphMap, lin_apply, lift, fromCols_map, -AddMonoidAlgebra.singleZeroRingHom_apply]

theorem map_snd_graph [DecidableEq ι] [DecidableEq κ] (f : Matrix κ ι R) (B) (m : Rows R κ) :
    (m.map (lin (fromCols 0 1))).map (graphMap f B) = up B (m.map (lin f)) := by
  simp only [up, Rows.map_map]; congr 1
  refine LinearMap.ext fun x => Eq.trans (b := x ᵥ* (sh R (-B) • lift f)) ?_
    (congrFun (mul_sh_smul (.of fun _ : Unit => x) _ _) ())
  simp [graphMap, lin_apply, lift, fromCols_map, -AddMonoidAlgebra.singleZeroRingHom_apply]

variable {L : Lin} [Module R L.M] [Acts R L] [Ranked L] {c : J → L.Sub Unit}

variable (ℓ c) in
/-- `(gauge ℓ c Y m n).toReal`, as used in `Cube.IsLength.ell_up`, `Cube.IsLength.ell_sup`. -/
def ell (Y : L.Sub ι) (m n : Rows R ι) : ℝ := (gauge ℓ c Y m n).toReal

variable (ℓ c) in
/-- `ell ℓ c Y 1 (dg R a) - ell ℓ c Y (dg R a) 1`, as used in `Cube.IsLength.delta_sub`, `Cube.IsLength.delta_add`. -/
def delta (a : ι → ℝ) (Y : L.Sub ι) : ℝ := ell ℓ c Y 1 (dg R a) - ell ℓ c Y (dg R a) 1

namespace IsLength
variable (h : IsLength O (ranks R c) ℓ) {Y Y' : L.Sub ι} {Z : L.Sub κ} {m n k : Rows R ι} {a a' : ι → ℝ}
include h

theorem ell_chain (d : IsDefinableSubspace R c Y) (dn : Dom 1 n) (m m') :
    ell ℓ c Y (m ⊔ m') n = ell ℓ c Y m n + ell ℓ c Y m' (n ⊔ m) := by
  rw [ell, (h.isGauge Y).chain, ENNReal.toReal_add (h.ne_top d dn) (h.ne_top d dn.inl)]; rfl

theorem ell_split (d : IsDefinableSubspace R c Y) (dn : Dom 1 n) (l : RowsInSpan O m k) :
    ell ℓ c Y k n = ell ℓ c Y m n + ell ℓ c Y k (n ⊔ m) := by
  rw [ell, (h.isGauge Y).split l, ENNReal.toReal_add (h.ne_top d dn) (h.ne_top d dn.inl)]; rfl

theorem ell_sup (l : RowsInSpan O k n) (m) : ell ℓ c Y m (k ⊔ n) = ell ℓ c Y m n :=
  congrArg ENNReal.toReal ((h.isGauge Y).congr .rfl .rfl (l.sup .rfl) RowsInSpan.rfl.inr)

theorem ell_up (d : IsDefinableSubspace R c Y) (dn : Dom 1 n) {e : ℝ} (he : 0 ≤ e) : ell ℓ c Y (up e n) n = e * rk Y := by
  rw [ell, h.rank_full d dn he, ENNReal.toReal_ofReal (mul_nonneg he (rk_nonneg _))]

theorem ell_retract [DecidableEq ι] {f : Matrix ι κ R} (g : Matrix κ ι R) (hf : ∀ x ∈ Z, act f x ∈ Y)
    (hg : ∀ x ∈ Y, act g x ∈ Z) (e : f * g = 1) {k : Rows R κ} (l : RowsInSpan O (n.map (lin f)) k)
    (l' : RowsInSpan O (k.map (lin g)) n) : ell ℓ c Z (m.map (lin f)) k = ell ℓ c Y m n :=
  congrArg _ <| (((h.isGauge Z).mono .rfl l).trans (gauge_map hf ..)).antisymm <|
    ((h.isGauge Y).mono (by simp [e]) l').trans (gauge_map hg ..)

theorem ell_const (C : ι → J) (m) : ell ℓ c (const fun k => c (C k)) m 1 = len ℓ C m := by
  classical
  have := h.isOrder
  obtain ⟨e, l, he⟩ := (((dom_one m).eventually O).and (eventually_ge_atTop 0)).exists
  have r := h.sat_rank (C := C) (1 : Matrix ι ι R) e he
  rw [rows_one] at r
  rw [← h.sat_one, ell, ((h.isGauge _).count (h.gauge_sat C) (fun m n => ?_) l
    (by simp [r, ranks, h.rank_full (.const C) .rfl he]) (by simp [r])).1]
  refine le_trans (le_cut fun k hk => (h.gauge_sat C).mono (by simp) (RowsInSpan.sup (by simp) fun x hx => ?_))
    (Form.le_gauge ⟨ι, Empty, C, 0, 1⟩ (by simp [Form.sub]) m n)
  simp [show x = 0 by simpa [show (rows (0 : Matrix Empty ι R)).1 = ∅ from Set.range_eq_empty _] using hk hx]

theorem delta_sub (d : IsDefinableSubspace R c Y) (l : a ≤ a') :
    delta ℓ c a' Y - delta ℓ c a Y = ell ℓ c Y (dg R a) (dg R a') := by
  have := h.isOrder
  have h1 := h.ell_chain d (dom_one_dg a') (dg R a) 1
  rw [sup_comm, h.ell_chain d (dom_one_dg a'), h.ell_sup (dg_anti₂ l), sup_comm] at h1
  unfold delta; linarith [h.ell_split d .rfl (dg_anti₂ l)]

theorem delta_add (d : IsDefinableSubspace R c Y) (a : ι → ℝ) (e : ℝ) :
    delta ℓ c (fun i => a i + e) Y = delta ℓ c a Y + e * rk Y := by
  have key (a : ι → ℝ) (e) (he : 0 ≤ e) : delta ℓ c (fun i => a i + e) Y - delta ℓ c a Y = e * rk Y := by
    rw [h.delta_sub d fun i => by simpa, ← up_shiftDiagonal e a, h.ell_up d (dom_one_dg _) he]
  obtain he | he := le_total 0 e
  · linarith [key a e he]
  · have := key (fun i => a i + e) (-e) (by simpa); simp only [add_neg_cancel_right] at this; linarith

theorem delta_prod (d : IsDefinableSubspace R c Y) (d' : IsDefinableSubspace R c Z) (a : ι → ℝ) (b : κ → ℝ) :
    delta ℓ c (Sum.elim a b) (Y.prod Z) = delta ℓ c a Y + delta ℓ c b Z := by
  classical
  have z {ι κ : Type} [Fintype ι] (m : Rows R ι) (n : Rows R κ) : RowsInSpan O (m.map (lin 0)) n := by
    rintro _ ⟨x, -, rfl⟩; simp [lin_apply, lift]
  have key (a a' b b') : ell ℓ c (Y.prod Z) (dg R (Sum.elim a b)) (dg R (Sum.elim a' b')) =
      ell ℓ c Y (dg R a) (dg R a') + ell ℓ c Z (dg R b) (dg R b') := by
    rw [dg_sum_elim_eq_map_sup_map a, h.ell_chain (d.prod d') (dom_one_dg _), dg_sum_elim_eq_map_sup_map]; congr 1
    · exact h.ell_retract (fromRows 1 0) (by simp +contextual) (by simp) (by simp [fromCols_mul_fromRows])
        RowsInSpan.rfl.inl (by simp [fromCols_mul_fromRows, z])
    · exact h.ell_retract (fromRows 0 1) (by simp) (by simp) (by simp [fromCols_mul_fromRows])
        RowsInSpan.rfl.inr.inl (by simp [fromCols_mul_fromRows, z])
  have h1 := key a 0 b 0
  have h2 := key 0 a 0 b
  simp only [Sum.elim_zero_zero, shiftDiagonal_zero] at h1 h2
  unfold delta; linarith

theorem tendsto_graph [DecidableEq ι] (d : IsDefinableSubspace R c Y) (f : Matrix κ ι R) (m) :
    Tendsto (fun B => ell ℓ c Y (up B (rows f) ⊔ Rows.map (graphMap f B) m) 1 - ell ℓ c Y (up B (rows f)) 1)
      atTop (𝓝 (ell ℓ c ((Y ⊓ kernel f).prod (image f Y)) m 1)) := by
  classical
  have := h.isOrder
  have dX := (d.ker f).prod (d.image f)
  set X := (Y ⊓ kernel f).prod (image f Y)
  have one B : Rows.map (graphMap f B) 1 = 1 ⊔ up B (rows f) := by
    rw [← shiftDiagonal_zero, ← Sum.elim_zero_zero, dg_sum_elim_eq_map_sup_map, Rows.map_sup, map_fst_graph, map_snd_graph]; simp
  simp only [h.ell_chain d .rfl, add_sub_cancel_left, ← one]
  have upper (m n) (l : RowsInSpan O 1 n) x (hx : ell ℓ c X m n < x) :
      ∀ᶠ B in atTop, ell ℓ c Y (m.map (graphMap f B)) (n.map (graphMap f B)) < x := by
    have i := h.iInf_le_ker (d.prod (d.image f)) (f * fromCols (1 : Matrix ι ι R) (0 : Matrix ι κ R)) m l.dom
    rw [show Y.prod (image f Y) ⊓ _ = X by ext; simp [X]; tauto] at i
    obtain ⟨b, hb⟩ := iInf_lt_iff.1 (i.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt (h.ne_top dX l.dom)).2 hx))
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 0] with B l1 l2
    refine ENNReal.toReal_lt_of_lt_ofReal ((((h.isGauge Y).mono .rfl ?_).trans (h.graph_le f l2 _ _)).trans_lt hb)
    rw [Rows.map_sup, map_up, ← rows_map_lin, map_fst_graph]
    exact RowsInSpan.rfl.sup (.trans (by rw [one]; exact (up_le_up l1).inr) (l.map _))
  refine tendsto_order.2 ⟨fun x hx => ?_, upper m 1 .rfl⟩
  obtain ⟨e, l, he⟩ := (((dom_one m).eventually O).and (eventually_ge_atTop 0)).exists
  have s := h.ell_split dX .rfl l
  rw [h.ell_up dX .rfl he, rk_prod, rk_kernel_add_image] at s
  filter_upwards [upper (up e 1) (1 ⊔ m) RowsInSpan.rfl.inl (e * rk Y - x) (by linarith)] with B hB
  have dB : Dom 1 (Rows.map (graphMap f B) 1) := by rw [one]; exact Dom.rfl.inl
  have s := h.ell_split d dB (l.map (graphMap f B))
  rw [map_up, h.ell_up d dB he] at s; rw [map_up, Rows.map_sup] at hB; linarith

theorem det_le (d : IsDefinableSubspace R c Y) {f : Matrix κ ι R} {a : ι → ℝ} {a' : κ → ℝ}
    (hf : ∀ k i, AddMonoidAlgebra.single (a' k - a i) (f k i) ∈ O) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ B in atTop, ell ℓ c Y (up B (rows f)) 1 ≤ B * rk (image f Y) +
      (delta ℓ c a (Y ⊓ kernel f) + delta ℓ c a' (image f Y) - delta ℓ c a Y) + η := by
  classical
  wlog l : Sum.elim a a' ≤ 0 generalizing a a'
  · obtain ⟨e, he⟩ := Finite.exists_le (Sum.elim a a')
    refine (this (a := fun i => a i + -e) (a' := fun i => a' i + -e) (by simpa using hf)
      fun i => by have := he i; cases i <;> simpa using this).mono fun B hB => ?_
    rw [h.delta_add d, h.delta_add (d.ker f), h.delta_add (d.image f), ← rk_kernel_add_image f Y] at hB; linarith
  have := h.isOrder
  have la : a ≤ 0 := fun i => l (.inl i)
  have neg {ι : Type} [Fintype ι] {Y : L.Sub ι} (d : IsDefinableSubspace R c Y) {a} (l : a ≤ 0) :
      ell ℓ c Y (dg R a) 1 = -delta ℓ c a Y := by rw [← shiftDiagonal_zero, ← h.delta_sub d l]; simp [delta]
  have t := h.tendsto_graph d f (dg R (Sum.elim a a'))
  rw [neg ((d.ker f).prod (d.image f)) l, h.delta_prod (d.ker f) (d.image f)] at t
  filter_upwards [t.eventually_const_lt (sub_lt_self _ hη), eventually_ge_atTop 0] with B hB B0
  suffices ell ℓ c Y (up B (rows f) ⊔ Rows.map (graphMap f B) (dg R (Sum.elim a a'))) 1 ≤
    -delta ℓ c a Y + B * rk (image f Y) by linarith
  rw [dg_sum_elim_eq_map_sup_map, Rows.map_sup, map_fst_graph, map_snd_graph, sup_left_comm, h.ell_chain d .rfl, neg d la]
  have lf : RowsInSpan O (rows f) ((dg R a').map (lin f)) := by
    simpa using (dg_anti₂ (O := O) (a := a') (a' := 0) fun i => l (.inr i)).map (lin f)
  refine add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal (mul_nonneg B0 (rk_nonneg _)) ?_)
  rw [← h.rank d f (dom_map_lin ..) lf.dom B0]
  exact (h.isGauge Y).mono ((lf.up B).sup .rfl) (dg_map_lin_le_of_single_mem hf).inr

theorem le_ell_zero (hl : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (C : κ → J) (b : ℝ), 0 ≤ b →
      ℓ (f.map (AddMonoidAlgebra.single (-b))) C = b * ranks R c f C)
    (d : IsDefinableSubspace R c Y) (f : Matrix κ ι R) {B : ℝ} (hB : 0 ≤ B) :
    B * rk (image f Y) ≤ ell ℓ c Y (up B (rows f)) 1 := by
  refine (ENNReal.ofReal_le_iff_le_toReal (h.ne_top d .rfl)).1 ?_
  obtain ⟨φ, rfl⟩ := d
  have st {ι : Type} [Fintype ι] (f : Matrix ι φ.κ R) b (hb : 0 ≤ b) :
      len ℓ φ.C (up b (rows f)) = b * ranks R c f φ.C := by rw [up_rows, h.len_of, hl _ _ _ hb]
  rw [← h.form_rank φ f hB]
  refine le_trans (le_cut fun k (hk : Dom k _) => (cut_le _ (Dom.rfl.sup hk)).trans ?_) (φ.le_gauge le_rfl _ _)
  simp only [map_up, rows_map_lin, one_map_lin]
  rw [h.sat_eq_cond (st ((f * φ.p).fromRows φ.g))]
  · refine le_trans ?_ (((h.gauge_cond _).mono (n := rows φ.p ⊔ (rows (f * φ.p) ⊔ (rows φ.g ⊔ k))) .rfl
      (.of_le (by order))).trans (cond_le_sat _ _))
    have z : len ℓ φ.C (rows φ.p) = 0 := by simpa using st φ.p 0 le_rfl
    simp [cond, sup_assoc, h.len_null_sup z]
  all_goals rw [rows_fromRows]
  exacts [.of_le (by order), Dom.rfl.inl.up B, Dom.rfl.inl.sup (Dom.rfl.sup hk).inr]

end IsLength
end GaussianFoundations.Cube
