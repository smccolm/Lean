-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Defs
import GaussianModel.Foundations.Classes.Metric
import GaussianModel.Foundations.Sheaves.MonoidAction

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Equiv
variable {L : Lin} [World L] {I J : Type*} {ι κ : Type} [Finite ι] [Finite κ] {X Y Y' : L.Sub ι} {S S' : Set Site} {P Q : Class L}

namespace Class

theorem le_stepClosure (P : Class L) : P ≤ P.stepClosure := le_sInf fun _ h => h.1
theorem stepClosure_le (l : P ≤ Q) (c : Q.Closed) (s : Q.HasSteps) : P.stepClosure ≤ Q := sInf_le ⟨l, c, s⟩

theorem closed_stepClosure (P : Class L) : P.stepClosure.Closed := by
  rw [stepClosure, sInf_eq_iInf]; exact closed_iInf fun _ => closed_iInf fun h => h.2.1

theorem hasSteps_stepClosure (P : Class L) : P.stepClosure.HasSteps := fun _ _ _ _ s h h' a Q m => m.2.2 s (h Q m) (h' Q m) a

theorem HasSteps.perm (h : P.HasSteps) (g : Perm Site) : (P.preimage (perm g).toHom).HasSteps := fun _ _ Y' Y s m m' a => by
  rw [preimage_apply]
  exact step_perm g s a ▸ h ⟨by simpa using s.1, by simpa using s.2, by simpa using s.3⟩ m m' a

end Class

namespace Constants
variable {C : Constants L} {A : I → L.Sub Unit} {B : J → L.Sub Unit}

theorem closed (C : Constants L) : C.Closed := C.ample.closed
protected theorem perm (C : Constants L) (g : Perm Site) (h : C X) : C (perm g X) := C.ample.perm g h
@[simp] theorem perm_iff {g : Perm Site} : C (perm g X) ↔ C X := ⟨fun h => by simpa using C.perm g⁻¹ h, C.perm g⟩
theorem bundle_of_constant (C : Constants L) (h : C X) : Bdl X := (C.neutral h).1
theorem ht_eq (C : Constants L) (h : C X) : ht X = 0 := (C.neutral h).2

theorem expr_le : C.expr A ≤ P ↔ C.toClass ≤ P ∧ ∀ g i, P (perm g (A i)) := by rw [expr, Class.adjoin_le, Prod.forall]
theorem algebraic_le (c : P.Closed) : C.algebraic A ≤ P ↔ C.toClass ≤ P ∧ ∀ g i, P (perm g (A i)) := c.closure_le.trans expr_le

theorem regular_le (c : P.Closed) (s : P.HasSteps) (l : C.toClass ≤ P) (h : ∀ g i, P (perm g (A i))) : C.regular A ≤ P :=
  Class.stepClosure_le ((algebraic_le c).2 ⟨l, h⟩) c s

theorem expr_const (h : C X) : C.expr A X := (expr_le.1 le_rfl).1 h
@[simp] theorem expr_copy (g i) : C.expr A (perm g (A i)) := (expr_le.1 le_rfl).2 g i
@[simp] theorem expr_self (i) : C.expr A (A i) := by simpa using expr_copy (C := C) (A := A) 1 i
theorem algebraic_of_expr (h : C.expr A X) : C.algebraic A X := Class.le_closure _ h
theorem regular_of_algebraic (h : C.algebraic A X) : C.regular A X := Class.le_stepClosure _ h
theorem regular_of_expr (h : C.expr A X) : C.regular A X := regular_of_algebraic (algebraic_of_expr h)
theorem algebraic_const (h : C X) : C.algebraic A X := algebraic_of_expr (expr_const h)
theorem regular_const (h : C X) : C.regular A X := regular_of_expr (expr_const h)
@[simp] theorem algebraic_copy (g i) : C.algebraic A (perm g (A i)) := algebraic_of_expr (expr_copy g i)
@[simp] theorem regular_copy (g i) : C.regular A (perm g (A i)) := regular_of_expr (expr_copy g i)
@[simp] theorem algebraic_self (i) : C.algebraic A (A i) := algebraic_of_expr (expr_self i)
@[simp] theorem regular_self (i) : C.regular A (A i) := regular_of_expr (expr_self i)
theorem closed_algebraic : (C.algebraic A).Closed := Class.closed_closure _
theorem closed_regular : (C.regular A).Closed := Class.closed_stepClosure _

theorem regular_step (s : IsSubbundlePair Y' Y) (h' : C.regular A Y') (h : C.regular A Y) (a) : C.regular A (step Y' Y a) :=
  Class.hasSteps_stepClosure _ s h' h a

theorem isBundle_of_expr (b : ∀ i, Bdl (A i)) (h : C.expr A X) : Bdl X := expr_le.2 ⟨fun _ _ _ => C.bundle_of_constant, by simpa using b⟩ h

theorem expr_perm (g) (h : C.expr A X) : C.expr A (perm g X) :=
  (expr_le (P := (C.expr A).preimage (perm g).toHom)).2 ⟨fun _ _ _ h => expr_const (C.perm g h), fun g' i => by
    simpa only [perm_mul, Class.preimage_apply] using expr_copy (C := C) (A := A) (g * g') i⟩ h

theorem algebraic_perm (g) (h : C.algebraic A X) : C.algebraic A (perm g X) :=
  (closed_algebraic.preimage (perm g)).closure_le.2 (fun _ _ _ h => algebraic_of_expr (expr_perm g h)) h

theorem regular_perm (g) (h : C.regular A X) : C.regular A (perm g X) :=
  Class.stepClosure_le (Q := (C.regular A).preimage (perm g).toHom) (fun _ _ _ h => regular_of_algebraic (algebraic_perm g h))
    (closed_regular.preimage (perm g)) ((Class.hasSteps_stepClosure _).perm g) h

theorem ample_algebraic : (C.algebraic A).Ample :=
  ⟨⟨closed_algebraic, fun g _ => algebraic_perm g⟩, fun ι _ _ => (C.ample.packing ι).imp fun _ h => ⟨h.1, algebraic_const h.2⟩⟩

theorem ample_regular : (C.regular A).Ample :=
  ⟨⟨closed_regular, fun g _ => regular_perm g⟩, fun ι _ _ => (C.ample.packing ι).imp fun _ h => ⟨h.1, regular_const h.2⟩⟩

theorem algebraic_mono (h : ∀ j, C.algebraic A (B j)) : C.algebraic B ≤ C.algebraic A :=
  (algebraic_le closed_algebraic).2 ⟨fun _ _ _ => algebraic_const, fun g j => algebraic_perm g (h j)⟩

theorem regular_mono (h : ∀ j, C.regular A (B j)) : C.regular B ≤ C.regular A :=
  regular_le closed_regular (Class.hasSteps_stepClosure _) (fun _ _ _ => regular_const) fun g j => regular_perm g (h j)

theorem regular_dense : C.regular A ≤ (C.regular A ⊓ Bdl).closure ↔ ∀ g i, (C.regular A ⊓ Bdl).closure (perm g (A i)) := by
  refine ⟨fun h g i => h (regular_copy g i), regular_le (Class.closed_closure _) (fun _ _ _ _ s h' h a => ?_) fun _ _ _ h => ?_⟩
  · have l := (closed_regular (C := C) (A := A)).closure_le.2 (inf_le_left (b := Bdl))
    exact Class.le_closure _ ⟨regular_step s (l h') (l h) a, bundle_step s a⟩
  · exact Class.le_closure _ ⟨regular_const h, C.bundle_of_constant h⟩

theorem exists_regular_subbundle_near (b : ∀ i, Bdl (A i)) (h : C.regular A X) {ε : ℝ} (p : 0 < ε) : ∃ Y, (C.regular A Y ∧ Bdl Y) ∧ dist X Y < ε :=
  Class.closure_iff.1 (regular_dense.2 (fun g i => Class.le_closure _ ⟨regular_copy g i, by simpa using b i⟩) h) ε p

variable [Sheaves L] {F : L.Sheaf ι} {G : L.Sheaf κ}

theorem sheaves_sheaf (h : C.regular A X) : C.sheaves A (sheaf X) := images_sheaf h
theorem sheaves_const (h : C X) : C.sheaves A (sheaf X) := images_sheaf (regular_const h)
theorem regular_sat (h : C.sheaves A F) : C.regular A (sat F) := sat_of_images h
theorem sheaves_move (g) (h : C.sheaves A F) : C.sheaves A (move g F) := images_move (fun _ => regular_perm g) h
@[simp] theorem sheaves_move_iff {g} : C.sheaves A (move g F) ↔ C.sheaves A F := ⟨fun h => by simpa using sheaves_move g⁻¹ h, sheaves_move g⟩
theorem sheaves_product (h : C.sheaves A F) (h' : C.sheaves A G) : C.sheaves A (F ⊠ G) := images_product (fun g _ => regular_perm g) h h'
theorem sheaves_smul {G : L.Sheaf Unit} (h : C.sheaves A G) (h' : C.sheaves A F) : C.sheaves A (G • F) := images_smul (fun g _ => regular_perm g) h h'
theorem sheaves_mul {F G : L.Sheaf Unit} (h : C.sheaves A F) (h' : C.sheaves A G) : C.sheaves A (F * G) := sheaves_smul h h'
theorem sheaves_mono (h : ∀ j, C.regular A (B j)) : C.sheaves B ≤ C.sheaves A := images_mono (regular_mono h)

theorem sheavesOff_iff : C.sheavesOff A S F ↔ C.sheaves A F ∧ Lies Sᶜ F := .rfl
theorem sheavesOff_sheaf (h : C.regular A X) (o : On Sᶜ X) : C.sheavesOff A S (sheaf X) := ⟨sheaves_sheaf h, lies_sheaf o⟩
theorem sheavesOff_anti (l : S' ⊆ S) (h : C.sheavesOff A S F) : C.sheavesOff A S' F := ⟨h.1, Lies.mono h.2 (Set.compl_subset_compl.2 l)⟩

theorem sheavesOff_move (g : Perm Site) (h : C.sheavesOff A S F) : C.sheavesOff A (g '' S) (move g F) :=
  ⟨sheaves_move g h.1, Set.image_compl_eq g.bijective ▸ Lies.image h.2 g⟩

theorem sheavesOff_eq (c : S.Countable) : C.sheavesOff A S = images (C.regular A ⊓ On Sᶜ) := by
  refine le_antisymm ?_ ?_
  · rintro ι _ F ⟨⟨κ, _, X, f, r, b, e⟩, l⟩
    obtain ⟨T, t, o⟩ := exists_on X
    obtain ⟨g, m, d⟩ := Lies.exists_move l c disjoint_compl_left t
    exact ⟨κ, ‹_›, perm g X, f, ⟨regular_perm g r, On.compl (On.image o g) d⟩, by simpa, by rw [← m, ← e]; simp⟩
  · rintro ι _ F ⟨κ, _, X, f, r, b, rfl⟩
    exact Class.map _ (sheavesOff_sheaf r.1 r.2)

end Constants
end GaussianFoundations
