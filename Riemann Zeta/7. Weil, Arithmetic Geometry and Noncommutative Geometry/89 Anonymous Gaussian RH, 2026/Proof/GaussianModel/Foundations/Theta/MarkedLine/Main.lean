import GaussianModel.Foundations.Theta.MarkedLine.CauchyMatrix
import GaussianModel.Foundations.Theta.MarkedLine.Value

noncomputable section
namespace GaussianFoundations.Theta.Jet
open Lin.Sub Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {f : Pol 𝓜} {X : Line 𝓜} {k l m α D : ℕ} {a ρ : K}

theorem mult_iff_jets (S : Finset K) (m α) (hρ : ρ ≠ 0) : f ∈ mult (T a ^ l) ↔ ∀ k < l, (aff a ρ • unit S m α a • f).val k = 0 := by
  obtain ⟨U, -, e⟩ := exists_inv (unit_spec S m α a).1 l
  rw [← mult_iff_jet hρ]
  exact ⟨Submodule.smul_mem _ _, fun h => by simpa using sub_mem (Submodule.smul_mem _ U h) (inv_smul_sub e f)⟩

theorem jets_obey (hρ : ρ ≠ 0) (hl : l ≤ m) : jets X.pts ρ m α f ∈ X.obey m l ↔ f ∈ sols X m ∧ ∀ a ∈ X.unmarkedPoints, f ∈ mult (T a ^ l) := by
  have e b := (smul_obeys_iff (f := f) (m := m) (unit_spec X.pts m α b).1).symm.trans (obeys_iff_jet (X.off b) hρ)
  simp only [Line.obey, Lin.Sub.mem_inter, mem_comap, Mat.pull_app, jets_apply, mem_sols, e, mult_iff_jets X.pts m α hρ, X.mem_unmarkedPoints]
  refine ⟨fun h => ⟨fun b k hk => ?_, fun a ha k hk => ?_⟩, fun h p => ?_⟩
  · by_cases z : X.mark b = ⊤
    exacts [by simp [z], by simpa [z] using h (⟨b, not_imp_comm.1 X.mark_eq_top z⟩, ⟨k, hk⟩)]
  · simpa [ha.2, hk, funext_iff] using h (⟨a, ha.1⟩, ⟨k, by omega⟩)
  · split_ifs with z
    exacts [funext fun _ => h.2 _ ⟨p.1.2, z.1⟩ _ z.2, h.1 _ _ p.2.2]

theorem mem_fractions_obey (hρ : ρ ≠ 0) (hl : l ≤ m) {y} : y ∈ fractions 𝓜 X.pts ρ m α ⊓ X.obey m l ↔
    ∃ f ∈ sols X m, f ∈ below (α * #X.pts - l * #X.unmarkedPoints) ∧ jets X.pts ρ m α (van X.unmarkedPoints l • f) = y := by
  have e {f} := van_sols (X := X) (f := f) (k := l) (m := m) fun _ h => (X.mem_unmarkedPoints.1 h).2
  rw [Lin.Sub.mem_inf, mem_fractions hρ]; constructor
  · rintro ⟨⟨f, d, rfl⟩, h⟩
    rw [jets_obey hρ hl] at h
    obtain ⟨f, rfl⟩ := mem_mult.1 (mult_van h.2)
    exact ⟨f, e.1 h.1, van_below.1 d, rfl⟩
  · rintro ⟨f, h, d, rfl⟩
    exact ⟨⟨_, van_below.2 d, rfl⟩, (jets_obey hρ hl).2 ⟨e.2 h, fun _ h => van_mult h ..⟩⟩

theorem rk_fractions (X : Line 𝓜) (hρ : ρ ≠ 0) (hα : α ≤ m) (hl : l ≤ m) :
    rk (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l) = rk (X.sections m (α * #X.pts - l * #X.unmarkedPoints)) := by
  let A := mat (fun p : X.pts × Fin m => aff p.1.1 ρ * times (unit X.pts m α p.1 * van X.unmarkedPoints l)) (·.2) (α * #X.pts - l * #X.unmarkedPoints)
  have e x : op 𝓜 A x = jets X.pts ρ m α (van X.unmarkedPoints l • poly 𝓜 x) := by ext; simp only [A, op_mat, jets_apply, mul_smul, times_smul]
  rw [← rk_image_eq (𝓜 := 𝓜) (A := A) fun x _ h => ?_]
  · congr 1; ext y; simp only [mem_fractions_obey hρ hl, Theta.mem_image, e, mem_sections]
    refine ⟨fun ⟨f, h, d, z⟩ => ?_, fun ⟨x, h, z⟩ => ⟨_, h, poly_below x, z⟩⟩
    obtain ⟨x, rfl⟩ := exists_poly d; exact ⟨x, h, z⟩
  have : van X.unmarkedPoints l • poly 𝓜 x = 0 := eq_zero_of_mult (below_mono (van_below.2 (poly_below x)) (Nat.mul_le_mul_right _ hα)) fun a ha =>
    (mult_iff_jets X.pts m α hρ).2 fun k hk => congrFun ((e x).symm.trans h) (⟨a, ha⟩, ⟨k, hk⟩)
  exact poly_eq_zero (𝓜 := 𝓜) (by simpa using van_below.1 (below_zero.2 this))

theorem exists_unit (X : Line 𝓜) (α) (hρ : ρ ≠ 0) (h : l + k ≤ m) (a : X.unmarkedPoints) : ∃ V, IsCoprime V (T a.1) ∧ ∀ (f : Pol 𝓜) j,
    (X.window h).app (jets X.pts ρ m α (van X.unmarkedPoints l • f)) (a, j) = (aff a.1 ρ • V • f).val j := by
  refine ⟨pw (.C ρ) ^ l * (unit X.pts m α a * van (X.unmarkedPoints.erase a) l), .mul_left (isCoprime_factorialPower ⟨.C ρ⁻¹, 0, ?_⟩).pow_left
    ((unit_spec ..).1.mul_left (isCoprime_van (notMem_erase _ _) l)), fun f j => ?_⟩
  · simp [← Polynomial.C_mul, hρ]
  have e (f : Pol 𝓜) : aff a.1 ρ • pw (.C ρ) ^ l • f = pw (.C ρ) ^ l • aff a.1 ρ • f := by
    rw [← map_pow]; simp only [← times_smul, ← mul_smul]
    exact congrArg (· • f) (ops_ext (by simp [-map_pow]))
  rw [Line.window, Mat.pull_app]; dsimp only [jets_apply]
  rw [← van_erase a.2, smul_smul, mul_left_comm, mul_smul, aff_T (b := 0) (by simp), shift_val, mul_smul (_ ^ l), e]; simp

theorem layer_le (X : Line 𝓜) (h : l + k ≤ m) (hρ : ρ ≠ 0) : (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l).map (X.window h) ≤
    pi fun a : X.unmarkedPoints => (X.step m a (α * #X.pts - l * #X.unmarkedPoints + k * #X.pts)).pow (Fin k) := map_le_iff.2 fun y hy => by
  obtain ⟨f, hf, d, rfl⟩ := (mem_fractions_obey hρ (by omega)).1 hy
  refine Lin.Sub.mem_pi.2 fun a => Lin.Sub.mem_pow.2 fun j => ?_
  obtain ⟨V, -, e⟩ := exists_unit X α hρ h a
  rw [e]; exact (((Reach.refl a.1 f).smul V).aff ρ).mem_step a.2 hf d j.2 (Nat.le_succ _)

theorem le_layer (X : Line 𝓜) (h : l + k ≤ m) (hρ : ρ ≠ 0) (hD : D + k * #X.pts + l * #X.unmarkedPoints < α * #X.pts) :
    (pi fun a : X.unmarkedPoints => (X.step m a D).pow (Fin k)) ≤ (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l).map (X.window h) := fun v hv => by
  rw [← univ_sum_single v]; refine sum_mem fun ⟨a, j⟩ _ => ?_
  choose V hV e using exists_unit X α hρ h
  obtain ⟨U, -, hU⟩ := exists_inv (hV a) k
  obtain ⟨f, hf, d, z⟩ := mem_step.1 (Lin.Sub.mem_pow.1 (Lin.Sub.mem_pi.1 hv a) j)
  obtain ⟨s, hs, d, here, away⟩ := exists_section a.2 hf d
    ((((((Reach.refl a.1 f).aff 1).smul (T 0 ^ j.1)).op (triangular_proj j)).back a.1 ρ).smul U) k
  refine Lin.Sub.mem_map.2 ⟨_, (mem_fractions_obey hρ (by omega)).2 ⟨s, hs, below_mono d (by omega), rfl⟩, funext fun ⟨b, i⟩ => ?_⟩
  rw [e]
  obtain rfl | ne := eq_or_ne b a
  · rw [(sub_mult_iff hρ).1 (solve hU here) i i.2, aff_back hρ, proj_val]
    simp +contextual [Pi.single_apply, Fin.ext_iff, shift_val, z]
  · rw [(mult_iff_jet hρ).1 (Submodule.smul_mem _ _ (away b (mem_erase.2 ⟨Subtype.val_injective.ne ne, X.unmarkedPoints_subset b.2⟩))) i i.2]
    simp [ne]

instance lines : Lines 𝓜 where
  step_mono := step_mono
  step_le_mark X := step_le_mark X
  step_eq_top X := step_eq_top X
  rk_sections X := rk_sections X
  sum_rk_step X := sum_rk_step X
  sum_dist_step X X' := sum_dist_step X X'
  sumExcessStep X := sum_excess_step_le_sum_mark X
  step_translate X X' := step_translate X X'
  step_dilate X X' := step_dilate X X'
  rk_sections_affine X X' := rk_sections_affine X X'
  rk_fractions X := rk_fractions X
  layer_le X _ _ _ _ _ h hρ _ := layer_le X h hρ
  le_layer X _ _ _ _ _ _ h hρ _ := le_layer X h hρ

end GaussianFoundations.Theta.Jet
