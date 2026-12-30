-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Slopes.Steps
import GaussianModel.Foundations.Sheaves.Supports
import GaussianModel.Foundations.Slopes.SubquotientSlopes

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {a : ℝ}

section
variable [Core L] {X' X : L.Sub ι}

namespace Pres
variable (p : Pres L ι) {Y : L.Sub p.κ}

theorem sat_push (b : Bdl Y) : sat (p.push Y) = Y.map p.f := sat_val ⟨p.κ, p.V, Y, p.f, p.nonneg, b⟩

theorem rk_push (b : Bdl Y) (l : p.K ≤ Y) (l' : Y ≤ p.X) : rk (sat (p.push Y)) = rk Y - rk p.K := by
  rw [p.sat_push b, ← p.inf_ker l l']; linarith [rk_exact p.f Y]

theorem scales {D} (hD : D = fun k => -p.V k) (h : IsSubbundlePair Y p.X) (k : p.K ≤ Y) : HarderNarasimhanLattice.Scales (hn D) lattice Y p.X p.push 1 := by
  subst hD
  refine .of_h0 h zero_le_one (fun Z b l l' => ⟨trivial, p.push_mono b l, p.push_mono p.bdl l', ?_, ?_⟩) fun w => ?_
  · rw [p.rk_push b (k.trans l) l', p.rk_push h.left k h.le]; ring
  · rw [p.height_push b (k.trans l) l', p.height_push h.left k h.le]; ring
  rw [← H0_eq, one_mul]
  refine H0_le (p.push_mono p.bdl h.le) fun G l (l' : G ≤ p.val) => le_trans ?_ <|
    (hn _).le_h0 h (p.bundle_lift G) (le_inf h.le (map_le_iff.1 (p.sat_push h.left ▸ sat.mono l))) (p.lift_le G) w
  have d := p.height_push (p.bundle_lift G) (p.K_le_lift G) (p.lift_le G)
  have r := p.rk_push (p.bundle_lift G) (p.K_le_lift G) (p.lift_le G)
  rw [p.push_lift] at d; rw [p.sat_push (p.bundle_lift G), p.map_lift l'] at r
  rw [p.rk_push h.left k h.le, p.height_push h.left k h.le, r]
  linarith [height_anti (le_inf l' (le_sheaf_sat G)) (by simp)]

theorem alike {G : L.Sheaf ι} (h : p.val ⊓ sheaf (sat G) = G) : HarderNarasimhanLattice.Alike (hn fun k => -p.V k) lattice (p.lift G) p.X G p.val 1 := by
  have := (p.scales rfl ⟨p.bundle_lift G, p.bdl, p.lift_le G⟩ (p.K_le_lift G)).toAlike
  rwa [p.push_lift, h] at this

end Pres

theorem scales_map_sheaf (f : Mat ι κ) (h : IsSubbundlePair X' X) (k : X ⊓ ker f ≤ X') : HarderNarasimhanLattice.Scales (hn 0) lattice X' X (fun Y => (sheaf Y).map f) 1 := by
  let p : Pres L κ := ⟨ι, fun _ => 0, X, f, fun _ => le_rfl, h.right⟩
  have e : p.push = fun Y : L.Sub ι => (sheaf Y).map f := funext fun Y => congrArg (map f) (inf_eq_left.2 fun _ _ => by simp [p])
  exact e ▸ p.scales (funext fun _ => neg_zero.symm) h k

theorem scales_sheaf (h : IsSubbundlePair X' X) : HarderNarasimhanLattice.Scales (hn 0) lattice X' X sheaf 1 := by
  simpa only [Lin.Sub.map_one] using scales_map_sheaf (1 : Mat ι ι) h (by simp)

theorem H0_sheaf (h : IsSubbundlePair X' X) (w : ℝ) : H0 (sheaf X') (sheaf X) w = h0 X' X w := by rw [H0_eq, (scales_sheaf h).h0_eq, one_mul, h0]
theorem H1_sheaf (h : IsSubbundlePair X' X) (w : ℝ) : H1 (sheaf X') (sheaf X) w = h1 X' X w := by rw [H1_eq, (scales_sheaf h).toAlike.h1_eq, one_mul, h1]
theorem H0_bot_sheaf (h : Bdl X) (w : ℝ) : H0 ⊥ (sheaf X) w = h0 ⊥ X w := by simpa using H0_sheaf (isSubbundlePair_bot h) w
theorem H1_bot_sheaf (h : Bdl X) (w : ℝ) : H1 ⊥ (sheaf X) w = h1 ⊥ X w := by simpa using H1_sheaf (isSubbundlePair_bot h) w
theorem Law_sheaf (h : IsSubbundlePair X' X) : Law (sheaf X') (sheaf X) = slopes X' X := by simpa [Law] using (scales_sheaf h).toAlike.law_eq

theorem Step_sheaf (h : IsSubbundlePair X' X) (a : ℝ) : Step (sheaf X') (sheaf X) a = sheaf (step X' X a) := by
  rw [Step_eq (sheaf_mono h.right h.le)]; exact (scales_sheaf h).step_eq a

theorem below_sheaf (h : IsSubbundlePair X' X) : Below (sheaf X') (sheaf X) a ↔ SlopesLe 0 X' X a :=
  below_eq.trans ⟨((scales_sheaf h).toAlike.symm one_ne_zero).le, (scales_sheaf h).toAlike.le⟩

theorem above_sheaf (h : IsSubbundlePair X' X) : Above (sheaf X') (sheaf X) a ↔ SlopesGe 0 X' X a :=
  above_eq.trans ⟨((scales_sheaf h).toAlike.symm one_ne_zero).ge, (scales_sheaf h).toAlike.ge⟩

variable (f : Mat ι κ) (h : Bdl X)
include h

omit [Core L] in
private theorem subq_inf_ker : IsSubbundlePair (X ⊓ ker f) X := ⟨by in_class, h, inf_le_left⟩
private theorem sheaf_inf_ker : sheaf X ⊓ ker f = sheaf (X ⊓ ker f) := by rw [sheaf_inf h (by in_class), sheaf_ker]

theorem H0_map_sheaf (w : ℝ) : H0 ⊥ ((sheaf X).map f) w = h0 (X ⊓ ker f) X w := by rw [H0_map, sheaf_inf_ker f h, H0_sheaf (subq_inf_ker f h)]
theorem H1_map_sheaf (w : ℝ) : H1 ⊥ ((sheaf X).map f) w = h1 (X ⊓ ker f) X w := by rw [H1_map, sheaf_inf_ker f h, H1_sheaf (subq_inf_ker f h)]

theorem Step_map_sheaf (a : ℝ) : Step ⊥ ((sheaf X).map f) a = (sheaf (step (X ⊓ ker f) X a)).map f := by
  rw [Step_map, sheaf_inf_ker f h, Step_sheaf (subq_inf_ker f h)]

omit h in
theorem images_Step {P : Class L} (hP : ∀ {ι : Type} [Finite ι] {Y' Y : L.Sub ι}, IsSubbundlePair Y' Y → P Y' → P Y → P (step Y' Y a))
    {F' F : L.Sheaf ι} (l : F' ≤ F) (h' : P (sat F')) (h : images P F) : images P (Step F' F a) := by
  obtain ⟨κ, _, X, f, hX, b, rfl⟩ := h
  have s : IsSubbundlePair (X ⊓ (sat F').comap f) X := ⟨Bdl.inf b (Bdl.comap (isBundle_sat _)), b, inf_le_left⟩
  refine ⟨κ, ‹_›, _, f, hP s (by in_class) hX, bundle_step s a, ?_⟩
  have e := (scales_map_sheaf f s (inf_le_inf_left _ (comap_mono f bot_le))).step_eq a
  rw [sheaf_inf b (Bdl.comap (isBundle_sat _)), sheaf_comap _ (isBundle_sat _), map_inf_comap, ← Step_eq inf_le_left] at e
  refine e.symm.trans (le_antisymm ?_ (Step_mono l inf_le_left (le_inf l (le_sheaf_sat _)) le_rfl a))
  refine (above_Step inf_le_left a).le_Step l (le_Step inf_le_left a) ?_ (Step_le inf_le_left a)
  rw [← Step_saturated l]; exact inf_le_inf_left _ (sheaf_mono (isBundle_sat _) (sat.mono (le_Step l a)))

end

variable [Moves L] {F' F : L.Sheaf ι} {S : Set Site}

@[simp] theorem H0_move (g) (F' F : L.Sheaf ι) (w : ℝ) : H0 (move g F') (move g F) w = H0 F' F w := by
  have s : Function.Surjective fun G : L.Sheaf ι => move g G := fun G => ⟨_, move_move_inv g G⟩
  unfold H0; congr 1; ext; rw [Set.mem_image, s.exists]; simp

@[simp] theorem H1_move (g) (F' F : L.Sheaf ι) (w : ℝ) : H1 (move g F') (move g F) w = H1 F' F w := by simp [H1]

@[simp] theorem above_move {g} : Above (move g F') (move g F) a ↔ Above F' F a := by
  have s : Function.Surjective fun G : L.Sheaf ι => move g G := fun G => ⟨_, move_move_inv g G⟩
  rw [Above, s.forall]; simp [Above]

@[simp] theorem below_move {g} : Below (move g F') (move g F) a ↔ Below F' F a := by
  have s : Function.Surjective fun G : L.Sheaf ι => move g G := fun G => ⟨_, move_move_inv g G⟩
  rw [Below, s.forall]; simp [Below]

theorem move_Step (g) (F' F : L.Sheaf ι) (a : ℝ) : move g (Step F' F a) = Step (move g F') (move g F) a := by
  have le g {F' F : L.Sheaf ι} (h : F' ≤ F) : move g (Step F' F a) ≤ Step (move g F') (move g F) a :=
    (above_move.2 (above_Step h a)).le_Step (move_le_move.2 h) (move_le_move.2 (le_Step h a)) (le_Step (move_le_move.2 h) a)
      (move_le_move.2 (Step_le h a))
  have junk {F' F : L.Sheaf ι} (h : ¬F' ≤ F) : Step F' F a = F' := dite_eq_right fun ⟨_, H⟩ => h (H.1.1.trans H.1.2.1)
  by_cases h : F' ≤ F
  · exact (le g h).antisymm ((move_le_move (g := g⁻¹)).1 (by simpa only [move_inv_move] using le g⁻¹ ((move_le_move (g := g)).2 h)))
  · rw [junk h, junk (by simpa using h)]

protected theorem Lies.Step (h' : Lies S F') (h : Lies S F) (a : ℝ) : Lies S (Step F' F a) := by
  obtain ⟨T, l, c, e⟩ := h; obtain ⟨T', l', c', e'⟩ := h'
  exact ⟨T ∪ T', Set.union_subset l l', c.union c', fun g hg => by
    rw [move_Step, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩

end GaussianFoundations.Sheaf
