-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Slopes.Basic
import GaussianModel.Foundations.Sheaves.Presentations
import GaussianModel.Foundations.Slopes.HarderNarasimhanSteps
import GaussianModel.Foundations.Slopes.Degree

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub Topology MeasureTheory
open Filter (Tendsto atTop atBot)
variable {L : Lin} [World L] [Core L] {ι κ α : Type} [Finite ι] [Finite κ] {F' F G' G : L.Sheaf ι} {a b w : ℝ}

namespace Pres
variable (p : Pres L ι) {Y Y' : L.Sub p.κ}

/-- `p.X ⊓ (sat G).comap p.f`, as used in `Sheaf.Pres.lift_le`, `Sheaf.Pres.map_lift`. -/
def lift (G : L.Sheaf ι) : L.Sub p.κ := p.X ⊓ (sat G).comap p.f

/-- `(sheaf Y ⊓ ideals p.V).map p.f`, as used in `Sheaf.Pres.push_mono`, `Sheaf.Pres.push_lift`. -/
def push (Y : L.Sub p.κ) : L.Sheaf ι := (sheaf Y ⊓ ideals p.V).map p.f

theorem bundle_lift (G : L.Sheaf ι) : Bdl (p.lift G) := Bdl.inf p.bdl (Bdl.comap (isBundle_sat G))
theorem K_le_lift (G : L.Sheaf ι) : p.K ≤ p.lift G := inf_le_inf_left _ (comap_mono _ bot_le)
theorem lift_le (G : L.Sheaf ι) : p.lift G ≤ p.X := inf_le_left
theorem lift_mono (h : F ≤ G) : p.lift F ≤ p.lift G := inf_le_inf_left _ (comap_mono _ (sat.mono h))
theorem push_mono (b : Bdl Y) (h : Y' ≤ Y) : p.push Y' ≤ p.push Y := map_mono _ (inf_le_inf_right _ (sheaf_mono b h))
theorem map_lift (h : G ≤ p.val) : (p.lift G).map p.f = sat G := by rw [lift, map_inf_comap, ← sat_val, inf_eq_right.2 (sat.mono h)]

theorem push_lift (G : L.Sheaf ι) : p.push (p.lift G) = p.val ⊓ sheaf (sat G) := by
  rw [push, lift, sheaf_inf p.bdl (Bdl.comap (isBundle_sat G)), sheaf_comap _ (isBundle_sat G), inf_right_comm, map_inf_comap, val]

omit [Core L] in
theorem inf_ker (l : p.K ≤ Y) (l' : Y ≤ p.X) : Y ⊓ ker p.f = p.K := le_antisymm (inf_le_inf_right _ l') (le_inf l inf_le_right)

theorem height_push (b : Bdl Y) (l : p.K ≤ Y) (l' : Y ≤ p.X) : height (p.push Y) = deg (fun k => -p.V k) p.K - deg (fun k => -p.V k) Y := by
  rw [← p.inf_ker l l']; exact height_val ⟨p.κ, p.V, Y, p.f, p.nonneg, b⟩

end Pres

instance : (lattice (L := L) (ι := ι)).IsComplete where
  out {F' F x c ρ δ} h hx hr hc hd := by
    obtain ⟨p, rfl⟩ := exists_pres F
    let D k := -p.V k
    let S : HarderNarasimhanLattice (fun X : L.Sub p.κ => Bdl X) rk (deg D) := .ofRank (fun h h' => ⟨Bdl.sup h h', Bdl.inf h h', deg_sup_add_inf D h h'⟩)
      ⟨0, fun X b => by linarith [height_inf_ideals p.nonneg b, height_nonneg (sheaf X ⊓ ideals p.V)]⟩
    have r {Y} (l : p.K ≤ Y) (l' : Y ≤ p.X) : rk p.K + rk (Y.map p.f) = rk Y := by rw [← p.inf_ker l l', rk_exact]
    obtain ⟨Y, b, l, l', e, d⟩ := (S.isComplete_of_closed (isClosed_le_deg D)).out (x := fun n => p.lift (x n))
      ⟨p.bundle_lift F', p.bdl, p.lift_le F'⟩ (fun n => ⟨p.bundle_lift _, p.lift_mono (hx n).2.1, p.lift_le _⟩)
      ((hr.const_add (rk p.K)).congr fun n => by
        rw [← r (Y := p.lift _ ⊔ p.lift _) ((p.K_le_lift _).trans le_sup_left) (sup_le (p.lift_le _) (p.lift_le _)), Lin.Sub.map_sup,
          p.map_lift (hx _).2.2, p.map_lift (hx _).2.2, Hom.map_sup])
      (hc.const_add (deg D p.K)) fun n => by
        have e := p.height_push (p.bundle_lift (x n)) (p.K_le_lift _) (p.lift_le _)
        rw [p.push_lift] at e; linarith [hd n, height_anti (le_inf (hx n).2.2 (le_sheaf_sat _)) (by simp)]
    have k := (p.K_le_lift _).trans l
    refine ⟨p.push Y, trivial, le_trans ?_ (p.push_mono b l), p.push_mono p.bdl l', ?_, by linarith [p.height_push b k l']⟩
    · rw [p.push_lift]; exact le_inf h.le (le_sheaf_sat _)
    · rw [show sat (p.push Y) = Y.map p.f from Pres.sat_val ⟨p.κ, p.V, Y, p.f, p.nonneg, b⟩]; linarith [r k l']

theorem le_of_saturated (h : F ⊓ sheaf (sat F') = F') : F' ≤ F := h.ge.trans inf_le_left

theorem toSaturated (h : F ⊓ sheaf (sat F') = F') : lattice.Saturated F' F := fun G _ l l' e =>
  le_antisymm (by rw [← h, sat_eq_of_rk_le l e.le]; exact le_inf l' (le_sheaf_sat G)) l

theorem tendsto_H1 (h : F' ≤ F) : Tendsto (H1 F' F) atTop (𝓝 0) := by rw [H1_eq]; exact lattice.tendsto_h1 (toPair h)

theorem tendsto_H0 (h : F ⊓ sheaf (sat F') = F') : Tendsto (H0 F' F) atBot (𝓝 0) := by
  rw [H0_eq]; exact lattice.tendsto_h0 (toPair (le_of_saturated h)) (toSaturated h)

theorem Step_eq (h : F' ≤ F) : Step F' F = lattice.step F' F := by
  funext a
  have p := toPair h
  have g : IsGreatest {G | F' ≤ G ∧ G ≤ F ∧ Above F' G a} (lattice.step F' F a) :=
    ⟨⟨lattice.le_step p a, lattice.step_le p a, above_eq.2 (lattice.ge_step p a)⟩,
      fun G H => (above_eq.1 H.2.2).le_step p (toPair H.1) (lattice.le_step p a) H.2.1⟩
  rw [Step, dite_eq_left ⟨_, g⟩]; exact (Exists.choose_spec ⟨_, g⟩).unique g

theorem le_Step (h : F' ≤ F) (a : ℝ) : F' ≤ Step F' F a := by rw [Step_eq h]; exact lattice.le_step (toPair h) a
theorem Step_le (h : F' ≤ F) (a : ℝ) : Step F' F a ≤ F := by rw [Step_eq h]; exact lattice.step_le (toPair h) a
theorem Step_anti (h : F' ≤ F) : Antitone (Step F' F) := by rw [Step_eq h]; exact lattice.step_anti (toPair h)
theorem above_Step (h : F' ≤ F) (a : ℝ) : Above F' (Step F' F a) a := by rw [Step_eq h, above_eq]; exact lattice.ge_step (toPair h) a
theorem below_Step (h : F' ≤ F) (a : ℝ) : Below (Step F' F a) F a := by rw [Step_eq h, below_eq]; exact lattice.le_quot_step (toPair h) a
theorem Step_saturated (h : F' ≤ F) (a : ℝ) : F ⊓ sheaf (sat (Step F' F a)) = Step F' F a := (below_Step h a).saturated (Step_le h a)
theorem Step_eq_right (h : F' ≤ F) : Step F' F a = F ↔ Above F' F a := by rw [Step_eq h, above_eq]; exact lattice.step_eq_right (toPair h)

theorem Step_eq_left (h : F' ≤ F) (H : Below F' F a) (l : a < b) : Step F' F b = F' := by
  rw [Step_eq h]; exact lattice.step_eq_left (toPair h) (below_eq.1 H) l

theorem Above.le_Step (H : Above G' G a) (h : F' ≤ F) (h' : G' ≤ G) (l' : G' ≤ Step F' F a) (l : G ≤ F) : G ≤ Step F' F a := by
  rw [Step_eq h] at l' ⊢; exact (above_eq.1 H).le_step (toPair h) (toPair h') l' l

theorem H0_Step (h : F' ≤ F) (a : ℝ) : H0 F' F (-a) = height F' - height (Step F' F a) - a * (rk (sat (Step F' F a)) - rk (sat F')) := by
  rw [Step_eq h, H0_eq, lattice.h0_step (toPair h), neg_sub_neg]

theorem H1_Step (h : F' ≤ F) (a : ℝ) : H1 F' F (-a) = height F - height (Step F' F a) + a * (rk (sat F) - rk (sat (Step F' F a))) := by
  rw [H1, H0_Step h]; ring

theorem H0_sub_H0 (h : F' ≤ F) (v w : ℝ) : H0 F' F w - H0 F' F v = ∫ u in v..w, rk (sat (Step F' F (-u))) - rk (sat F') := by
  rw [Step_eq h, H0_eq]; exact lattice.h0_sub_h0 (toPair h) v w

theorem mul_Step_le (h : F' ≤ F) (a w : ℝ) : (a + w) * (rk (sat (Step F' F a)) - rk (sat F')) ≤ H0 F' F w := by
  rw [Step_eq h, H0_eq]; exact lattice.mul_step_le (toPair h) a w

theorem mul_quot_Step_le (h : F' ≤ F) (a w : ℝ) : (-a - w) * (rk (sat F) - rk (sat (Step F' F a))) ≤ H1 F' F w := by
  rw [Step_eq h, H1_eq]; exact lattice.mul_quot_step_le (toPair h) a w

theorem tendsto_Step_atTop (h : F' ≤ F) : Tendsto (fun a => rk (sat (Step F' F a))) atTop (𝓝 (rk (sat F'))) := by
  rw [Step_eq h]; exact lattice.tendsto_step_atTop (toPair h)

theorem tendsto_Step_atBot (h : F' ≤ F) : Tendsto (fun a => rk (sat (Step F' F a))) atBot (𝓝 (rk (sat F))) := by
  rw [Step_eq h]; exact lattice.tendsto_step_atBot (toPair h)

theorem map_Step_le {G' G : L.Sheaf κ} (f : Mat ι κ) (h : F' ≤ F) (h' : G' ≤ G) (l' : F'.map f ≤ G') (l : F.map f ≤ G) (a : ℝ) :
    (Step F' F a).map f ≤ Step G' G a := by
  rw [Step_eq h, Step_eq h']; exact (lattice_mor f).step (toPair h) (toPair h') l' l a

theorem Step_mono (h : F' ≤ F) (h' : G' ≤ G) (l' : F' ≤ G') (l : F ≤ G) (a : ℝ) : Step F' F a ≤ Step G' G a := by
  simpa using map_Step_le 1 h h' (by simpa) (by simpa) a

theorem Step_map_sup (f : Mat ι κ) (F : L.Sheaf ι) (K : L.Sheaf κ) (a : ℝ) :
    Step K (F.map f ⊔ K) a = (Step (F ⊓ K.comap f) F a).map f ⊔ K := by
  have h : K ≤ F.map f ⊔ K := le_sup_right
  refine le_antisymm ?_ (sup_le (map_Step_le f inf_le_left h (map_le_iff.2 inf_le_right) le_sup_left a) (le_Step h a))
  have l := le_Step h a
  have e : (F ⊓ (Step K (F.map f ⊔ K) a).comap f).map f ⊔ K = Step K (F.map f ⊔ K) a := by
    rw [map_inf_comap, inf_comm, inf_sup_assoc_of_le _ l, inf_eq_left.2 (Step_le h a)]
  have m := inf_le_inf_left F (comap_mono f l)
  have H := (above_iff l).1 (above_Step h a)
  rw [← e, H1_map_sup, inf_assoc, inf_eq_right.2 (comap_mono f l), ← above_iff m] at H
  exact e.ge.trans (sup_le_sup_right (map_mono f (H.le_Step inf_le_left m (le_Step inf_le_left a) inf_le_left)) K)

theorem Step_map (f : Mat ι κ) (F : L.Sheaf ι) (a : ℝ) : Step ⊥ (F.map f) a = (Step (F ⊓ ker f) F a).map f := by
  simpa using Step_map_sup f F ⊥ a

theorem H0_prod {G' G : L.Sheaf κ} (h : F' ≤ F) (h' : G' ≤ G) (w : ℝ) : H0 (F'.prod G') (F.prod G) w = H0 F' F w + H0 G' G w := by
  refine ((H0_inf_inf (comap_mono _ h) (comap_mono _ h') w).trans (add_le_add (H0_comap_le _ h w) (H0_comap_le _ h' w))).antisymm ?_
  have m {A B : L.Sheaf ι} {C D : L.Sheaf κ} (h : A ≤ B) (h' : C ≤ D) : A.prod C ≤ B.prod D := inf_le_inf (comap_mono _ h) (comap_mono _ h')
  refine le_trans ?_ (le_H0 (m (le_Step h (-w)) (le_Step h' (-w))) (m (Step_le h _) (Step_le h' _)) w)
  have p := H0_Step h (-w); have q := H0_Step h' (-w)
  simp only [neg_neg, height_prod, Lax.map_prod, rk_prod] at p q ⊢; linarith

theorem H1_prod {G' G : L.Sheaf κ} (h : F' ≤ F) (h' : G' ≤ G) (w : ℝ) : H1 (F'.prod G') (F.prod G) w = H1 F' F w + H1 G' G w := by
  simp only [H1, H0_prod h h', height_prod, Lax.map_prod, rk_prod]; ring

section
variable [Fintype α] {μ : α → Type} [∀ k, Finite (μ k)]

theorem H0_sigma {F' F : ∀ k, L.Sheaf (μ k)} (h : ∀ k, F' k ≤ F k) (w : ℝ) : H0 (sigma F') (sigma F) w = ∑ k, H0 (F' k) (F k) w := by
  apply le_antisymm
  · refine (H0_finsetInf_le (fun k _ => comap_mono _ (h k)) w).trans ?_
    rw [Subsingleton.elim (Fintype.ofFinite α) ‹_›]; exact Finset.sum_le_sum fun k _ => H0_comap_le _ (h k) w
  have m {A B : ∀ k, L.Sheaf (μ k)} (h : ∀ k, A k ≤ B k) : sigma A ≤ sigma B := fun _ x => mem_sigma.2 fun k => h k (mem_sigma.1 x k)
  refine le_trans ?_ (le_H0 (m fun k => le_Step (h k) (-w)) (m fun k => Step_le (h k) _) w)
  simp only [height_sigma, Lax.map_sigma, rk_sigma, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by simpa using (H0_Step (h k) (-w)).le

theorem H1_sigma {F' F : ∀ k, L.Sheaf (μ k)} (h : ∀ k, F' k ≤ F k) (w : ℝ) : H1 (sigma F') (sigma F) w = ∑ k, H1 (F' k) (F k) w := by
  simp only [H1, H0_sigma h, height_sigma, Lax.map_sigma, rk_sigma, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem H0_pi {F' F : α → L.Sheaf ι} (h : ∀ k, F' k ≤ F k) (w : ℝ) : H0 (pi F') (pi F) w = ∑ k, H0 (F' k) (F k) w := by
  rw [← H0_sigma h, ← H0_reindex (.sigmaEquivProd α ι) fun _ x => mem_sigma.2 fun k => h k (mem_sigma.1 x k)]
  congr 1 <;> ext <;> simp

theorem H1_pi {F' F : α → L.Sheaf ι} (h : ∀ k, F' k ≤ F k) (w : ℝ) : H1 (pi F') (pi F) w = ∑ k, H1 (F' k) (F k) w := by
  simp only [H1, H0_pi h, height_pi, Lax.map_pi, rk_pi, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem Above.sigma {F : ∀ k, L.Sheaf (μ k)} (H : ∀ k, Above ⊥ (F k) a) : Above ⊥ (sigma F) a := by
  rw [above_iff bot_le, show (⊥ : L.Sheaf (Σ k, μ k)) = Lin.Sub.sigma fun _ => ⊥ by ext; simp [funext_iff], H1_sigma fun _ => bot_le]
  exact Finset.sum_nonpos fun k _ => (above_iff bot_le).1 (H k)

theorem Above.pi {F : α → L.Sheaf ι} (H : ∀ k, Above ⊥ (F k) a) : Above ⊥ (pi F) a := by
  rw [above_iff bot_le, show (⊥ : L.Sheaf (α × ι)) = Lin.Sub.pi fun _ => ⊥ by ext; simp [funext_iff], H1_pi fun _ => bot_le]
  exact Finset.sum_nonpos fun k _ => (above_iff bot_le).1 (H k)

end

theorem Above.prod {G : L.Sheaf κ} (H : Above ⊥ F a) (H' : Above ⊥ G a) : Above ⊥ (F.prod G) a := by
  rw [above_iff bot_le] at *
  rw [show (⊥ : L.Sheaf (ι ⊕ κ)) = Lin.Sub.prod ⊥ ⊥ by ext; simp [funext_iff], H1_prod bot_le bot_le]; linarith

/-- `lattice.law F' F`, as used in `Sheaf.Law_Ici`, `Sheaf.Law_univ`. -/
def Law (F' F : L.Sheaf ι) : Measure ℝ := lattice.law F' F

instance : IsFiniteMeasure (Law F' F) := inferInstanceAs (IsFiniteMeasure (lattice.law F' F))

theorem Law_univ (h : F' ≤ F) : (Law F' F).real .univ = rk (sat F) - rk (sat F') := lattice.law_univ (toPair h)

theorem Law_Ici (h : F' ≤ F) (a : ℝ) : (Law F' F).real (.Ici a) = rk (sat (Step F' F a)) - rk (sat F') := by
  rw [Step_eq h]; exact lattice.law_Ici (toPair h) a

variable (h : F ⊓ sheaf (sat F') = F')
include h

theorem integrable_Law : Integrable (fun x => x) (Law F' F) := lattice.integrable_law (toPair (le_of_saturated h)) (toSaturated h)

theorem integral_Law : ∫ x, x ∂Law F' F = height F' - height F :=
  (lattice.integral_law (toPair (le_of_saturated h)) (toSaturated h)).trans (neg_sub_neg ..)

theorem H0_eq_integral (w : ℝ) : H0 F' F w = ∫ x, max (x + w) 0 ∂Law F' F := by
  rw [H0_eq]; exact lattice.h0_eq_integral (toPair (le_of_saturated h)) (toSaturated h) w

theorem H1_eq_integral (w : ℝ) : H1 F' F w = ∫ x, max (-x - w) 0 ∂Law F' F := by
  rw [H1_eq]; exact lattice.h1_eq_integral (toPair (le_of_saturated h)) (toSaturated h) w

end GaussianFoundations.Sheaf
