-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Reduction.Defs
import GaussianModel.Foundations.Sheaves.Reduction.Length
import GaussianModel.Foundations.Sheaves.Reduction.Specialisation
import GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations
open Lin.Sub Reduction
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {U V V' : L.Div} {N X X' : L.Sub ι} {Y Y' : L.Sub κ} {Q Q' : L.Sub Unit}
  {R : L.Sub (ι ⊕ κ)} {f : Mat ι κ} {S : Set Site} {D : ι → L.Div} {E : κ → L.Div}

namespace Reduction

private theorem lenAt_eq_vol {g : Mat (ι ⊕ κ) ι} (l : ∀ i, D i ≤ 0) (i : f.Integral D fun _ => -V)
    (j : g.Integral (Sum.elim (fun _ => 0) fun _ => -V) D) (e : ∀ x : ι → L.M, g.app (Sum.elim x (f.app x)) = x) :
    ∀ X : L.Sub ι, lenAt V f X = -vol D X := eq_of_eq_on_bundle₂ (c' := (continuous_vol D).neg) fun X h => by
  have := deg_map_eq (X := X.map (.pair (1 : Mat ι ι) f)) (Mat.Integral.fst.pair j) (Mat.Integral.fst.pair (i.comp .snd)) (Bdl.map h)
    (by simp [e])
  rw [show (X.map (.pair (1 : Mat ι ι) f)).map (.pair .fst g) = X.map (.pair (1 : Mat ι ι) 1) by ext; simp [e], deg_diag _ _ h,
    inf_eq_right.2 l, deg, deg, ht_map_eq .fst h (by simp)] at this
  unfold lenAt; linarith

theorem lenAt_fst (p : 0 ≤ V) (R : L.Sub (ι ⊕ κ)) : lenAt V .fst R = -vol (Sum.elim (fun _ => -V) fun _ => 0) R :=
  lenAt_eq_vol (g := .pull (Sum.elim .inr fun k => .inl (.inr k))) (by simp [p]) .fst (.pull (by simp)) (by simp [funext_iff]) R

theorem lenAt_snd (p : 0 ≤ V) (R : L.Sub (ι ⊕ κ)) : lenAt V .snd R = -vol (Sum.elim (fun _ => 0) fun _ => -V) R :=
  lenAt_eq_vol (g := .pull (Sum.elim (fun i => .inl (.inl i)) .inr)) (by simp [p]) .snd (.pull (by simp)) (by simp [funext_iff]) R

variable {u : (ι → L.M) → κ → L.M}

private theorem deg_graph_eq (g : ∀ x y, R.Rel x y ↔ u x = y) (b : Bdl R) (d : deg (Sum.elim D E) R = deg D ⊤) {A B : L.Div}
    (hD : ∀ i, A ≤ D i) (hE : ∀ k, E k ≤ B) : deg (Sum.elim (fun _ => A) fun _ => B) R = Nat.card ι * ddeg A := by
  have h1 := deg_le_map (.fst (D := fun _ => A) (E := fun _ => B)) b fun x m e => by
    have e : (fun i => x (.inl i)) = 0 := by simpa using e
    have := ((g ..).1 (e ▸ mem_iff_rel.1 m)).symm.trans ((g 0 0).1 .zero)
    ext (i | k); exacts [congrFun e i, congrFun this k]
  have h2 := deg_mono (D := Sum.elim (fun _ => A) E) (D' := Sum.elim (fun _ => A) fun _ => B) (by simp [hE]) R
  have h3 := vol_sub_mono (D := Sum.elim (fun _ => A) E) (D' := Sum.elim D E) (by simp [hD]) (le_top (a := R))
  rw [← prod_top, vol_prod, vol_prod] at h3
  rw [graph_map_fst g] at h1
  simp only [deg, vol_const, rk_top, ht_top] at *; linarith

theorem vol_graph_eq (g : ∀ x y, R.Rel x y ↔ u x = y) (b : Bdl R) (d : deg (Sum.elim D E) R = deg D ⊤) (dis : U ⊓ V = 0) {C C' : L.Div}
    (hD : ∀ i, -U ≤ D i) (hE : ∀ k, E k ≤ U + C) (l : C ≤ C') (c : |C| ≤ V) (c' : |C'| ≤ V) :
    vol (Sum.elim (fun _ => 0) fun _ => C) R = vol (Sum.elim (fun _ => 0) fun _ => C') R := by
  obtain ⟨p, q⟩ := le_inf_iff.1 dis.ge
  have e {C} (c : |C| ≤ V) : vol (Sum.elim (fun _ => -U) fun _ => U + C) R =
      vol (Sum.elim (fun _ => -U) fun _ => U) R + vol (Sum.elim (fun _ => 0) fun _ => C) R := by
    rw [← vol_add_of_disjoint (by simp [abs_of_nonneg p]) (by simp [q, c]) dis]; congr 1; ext1 (_ | _) <;> simp
  have h := deg_graph_eq g b d hD hE
  have h' := deg_graph_eq g b d hD fun k => (hE k).trans (add_le_add le_rfl l)
  rw [deg, e ‹_›] at h h'; linarith

end Reduction

variable [Reductions L]

theorem mul_rk_map_red (p : 0 ≤ V) (f : Mat ι κ) (X : L.Sub ι) : ddeg V * rk ((red V X).map f) = lenAt V f X := by
  obtain e | q := (divisor_degree_nonneg p).eq_or_lt
  · have := lenAt_le f X p
    rw [← e] at this ⊢; linarith [lenAt_nonneg f X p]
  · rw [rk_map_red ⟨p, q⟩, mul_div_cancel₀ _ q.ne']

theorem mul_distAt_eq (p : 0 ≤ V) (X X' : L.Sub ι) : ddeg V * distAt V X X' = ddeg V * dist (red V X) (red V X') := by
  rw [mul_distAt _ _ p, ← mul_rk_map_red p, Lax.map_prod, ← Lin.Sub.sup_eq_map, rk_sup_eq_dist]; simp; ring

theorem mul_distAt_nonneg (p : 0 ≤ V) (X X' : L.Sub ι) : 0 ≤ ddeg V * distAt V X X' :=
  mul_distAt_eq p X X' ▸ mul_nonneg (divisor_degree_nonneg p) dist_nonneg

theorem mul_distAt_mono (p : 0 ≤ V) (h : V ≤ V') (X X' : L.Sub ι) : ddeg V * distAt V X X' ≤ ddeg V' * distAt V' X X' := by
  have := le_mul_distAt_add X X' p (sub_nonneg.2 h)
  rw [add_sub_cancel] at this; linarith [mul_distAt_nonneg (sub_nonneg.2 h) X X']

theorem rk_inf_red (p : PosDiv V) (X X' : L.Sub ι) : rk (red V X ⊓ red V X') = rk (X ⊓ X') + (dist X X' - distAt V X X') / 2 := by
  rw [distAt_eq p, rk_inf_eq_dist, rk_inf_eq_dist]; simp; ring

theorem keeps_red (h : PosDiv V → ddeg V * rk (X.map f) ≤ lenAt V f X) : Keeps (red V) f X := by
  by_cases p : PosDiv V
  · rw [Keeps, rk_map_red p, le_div_iff₀' p.pos]; exact h p
  · exact (rk_map_red_of_not p f X).ge

theorem Neutral.keeps (h : Neutral N) (V : L.Div) (f : Mat ι κ) : Keeps (red V) f N := keeps_red fun p => (lenAt_neutral f p.nonneg h).ge

theorem red_map (f : Mat ι κ) (h : Neutral X) : red V (X.map f) = (red V X).map f := (Neutral.keeps h V f).map_eq

theorem red_sup (h : Neutral X) (h' : Neutral X') : red V (X ⊔ X') = red V X ⊔ red V X' := by
  simp [Lin.Sub.sup_eq_map, red_map _ (Neutral.prod h h')]

theorem red_inf_comap (f : Mat ι κ) (h : Neutral X) (h' : Neutral Y) : red V (X ⊓ Y.comap f) = red V X ⊓ (red V Y).comap f := by
  refine eq_of_le_of_rk_le (inf_comap_le _) ?_
  rw [Spec.rk_eq, Reduction.rk_inf_comap, Reduction.rk_inf_comap, ← red_map f h, exc, exc, ← red_sup (Neutral.map h) h']; simp

theorem red_inf (h : Neutral X) (h' : Neutral X') : red V (X ⊓ X') = red V X ⊓ red V X' := by simpa using red_inf_comap 1 h h'
theorem red_comap (f : Mat ι κ) (h : Neutral Y) : red V (Y.comap f) = (red V Y).comap f := by simpa using red_inf_comap f Neutral.top h

/-- Construction for reduction used in `redNeutral_apply`. -/
def redNeutral (V : L.Div) : PartialRankEmbedding (Neutral (L := L)) (Red V) :=
  ⟨⟨fun X => red V X, red_inf, fun f _ => red_map f, fun f _ => red_comap f⟩, fun _ => (red V).rk_eq _⟩

@[simp] theorem redNeutral_apply : redNeutral V X = red V X := rfl

theorem dist_red (h : Neutral X) (h' : Neutral X') : dist (red V X) (red V X') = dist X X' := (redNeutral V).dist_eq h h'
theorem distAt_neutral (p : PosDiv V) (h : Neutral X) (h' : Neutral X') : distAt V X X' = dist X X' := by rw [distAt_eq p, dist_red h h']

theorem red_comap_of_le (l : Y ≤ map f ⊤) : red V (Y.comap f) = (red V Y).comap f := by
  simpa using (Neutral.keeps Neutral.top V f).inf_comap l

theorem red_map_of_le (h : Neutral N) (k : N ⊓ ker f ≤ X) (l : X ≤ N) : red V (X.map f) = (red V X).map f :=
  ((Neutral.keeps h V f).of_le k l).map_eq

theorem red_relImage (h : Neutral R) (k : R.comap .inl ≤ X) (l : X ≤ R.map .fst) : red V (R.relImage X) = (red V R).relImage (red V X) :=
  (Neutral.keeps h V _).relImage (Neutral.keeps h V _) k l

theorem distAt_relImage (p : PosDiv V) (n : Neutral R) (h : X ∈ Set.Icc (R.comap .inl) (R.map .fst))
    (h' : X' ∈ Set.Icc (R.comap .inl) (R.map .fst)) : distAt V (R.relImage X) (R.relImage X') = distAt V X X' := by
  rw [distAt_eq p, distAt_eq p, (Neutral.keeps n V _).dist_relImage (Neutral.keeps n V _) h h']

theorem distAt_comap (p : PosDiv V) (l : Y ≤ map f ⊤) (l' : Y' ≤ map f ⊤) : distAt V (Y.comap f) (Y'.comap f) = distAt V Y Y' := by
  simpa using distAt_relImage (R := (relOfMat f).relSymm) (X := Y) (X' := Y') p (Neutral.relSymm Neutral.relOfMat)
    (by simpa [← relPreimage_bot, ← relPreimage_top]) (by simpa [← relPreimage_bot, ← relPreimage_top])

theorem distAt_map (p : PosDiv V) (l : ker f ≤ X) (l' : ker f ≤ X') : distAt V (X.map f) (X'.map f) = distAt V X X' := by
  rw [← distAt_comap p (map_mono f le_top) (map_mono f le_top), comap_map, comap_map, sup_eq_left.2 l, sup_eq_left.2 l']

theorem rk_inf_pow_red {Z : (Red V).Sub ι} (h : RedOn V S Z) (h' : On Sᶜ Q) : rk (Z ⊓ (red V Q).pow ι) = rk Z * rk Q := by
  rw [← tens_unit, rk_reindex, rk_tens_red h h']

theorem red_tens (h : Indep X Y) : red V (X.tens Y) = (red V X).tens (red V Y) := by
  refine eq_of_le_of_rk_le (by simpa [tens] using (red V).inf_le (X.left κ) (Y.right ι)) ?_
  have ⟨_, a, b⟩ := h
  rw [rk_tens_red (On.redOn a) b, Spec.rk_eq, Spec.rk_eq, rk_tens h]

theorem red_inf_pow (h : Indep X Q) : red V (X ⊓ Q.pow ι) = red V X ⊓ (red V Q).pow ι := by
  rw [← tens_unit, ← tens_unit, Lax.map_reindex, red_tens h]

theorem distAt_tens_left (p : PosDiv V) (h : Indep X Y) (h' : Indep X' Y) : distAt V (X.tens Y) (X'.tens Y) = distAt V X X' * rk Y := by
  have ⟨S, a, b⟩ : Indep (X.prod X') Y := by indep
  have := rk_tens_red ((RedOn V S).inf (On.redOn ((On S).map (f := .fst) a)) (On.redOn ((On S).map (f := .snd) a))) b
  rw [map_fst_prod, map_snd_prod, ← inf_idem (red V Y), tens_inf, ← red_tens h, ← red_tens h', rk_inf_eq_dist, rk_inf_eq_dist] at this
  simp only [Spec.rk_eq, rk_tens h, rk_tens h', ← distAt_eq p] at this; linarith

theorem distAt_tens_right (p : PosDiv V) (h : Indep X Y) (h' : Indep X Y') : distAt V (X.tens Y) (X.tens Y') = rk X * distAt V Y Y' := by
  rw [← tens_comm Y, ← tens_comm Y', distAt_reindex p, distAt_tens_left p h.symm h'.symm, mul_comm]

theorem distAt_inf_pow (p : PosDiv V) (h : Indep X Q) (h' : Indep X' Q) : distAt V (X ⊓ Q.pow ι) (X' ⊓ Q.pow ι) = distAt V X X' * rk Q := by
  rw [← tens_unit, ← tens_unit, distAt_reindex p, distAt_tens_left p h h']

variable {u : (ι → L.M) → κ → L.M} (g : ∀ x y, R.Rel x y ↔ u x = y) (b : Bdl R) (d : deg (Sum.elim D E) R = deg D ⊤) (dis : U ⊓ V = 0)
  (hD : ∀ i, -U ≤ D i)
include g b d dis hD

theorem reduces_of_deg (hE : ∀ k, E k ≤ U) : Reduces (red V) u (act (red V) u) := by
  refine let ⟨_, r⟩ := (keeps_red fun p => ?_).reduces g; r.to_act
  have h := vol_graph_eq (C := 0) g b d dis hD (by simpa) p.nonneg (by simp [p.nonneg]) (abs_of_nonneg p.nonneg).le
  have := vol_add_const (Sum.elim (fun _ => -V) fun _ => 0) V R
  rw [show (fun i : ι ⊕ κ => Sum.elim (fun _ => -V) (fun _ => 0) i + V) = Sum.elim (fun _ => 0) fun _ => V by ext1 (_ | _) <;> simp,
    ← h, Sum.elim_lam_const_lam_const, vol_zero, rk_graph g] at this
  rw [lenAt_fst p.nonneg, graph_map_fst g, rk_top]; linarith

theorem reduces_zero_of_deg (hE : ∀ k, E k ≤ U - V) (p : PosDiv V) : Reduces (red V) u fun _ => 0 := by
  have r := reduces_of_deg g b d dis hD fun k => (hE k).trans (sub_le_self _ p.nonneg)
  have h := vol_graph_eq (C := -V) g b d dis hD (by simpa only [← sub_eq_add_neg]) (neg_nonpos.2 p.nonneg)
    (by simp [abs_of_nonneg p.nonneg]) (by simp [p.nonneg])
  have z : (red V R).map .snd = ⊥ := by
    rw [← rk_eq_zero, rk_map_red p, lenAt_snd p.nonneg, h, Sum.elim_lam_const_lam_const, vol_zero]; simp
  convert r with x
  exact (z.le (mem_map_snd.2 ⟨x, (r.rel_iff g ..).2 rfl⟩)).symm

end GaussianFoundations
