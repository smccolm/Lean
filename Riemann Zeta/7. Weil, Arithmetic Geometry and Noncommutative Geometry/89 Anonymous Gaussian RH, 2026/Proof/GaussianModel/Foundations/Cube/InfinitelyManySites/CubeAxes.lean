-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Defs
import GaussianModel.Foundations.Flag.EuclideanFlags
import GaussianModel.Foundations.ChargedBits.Defs

noncomputable section
namespace GaussianFoundations.Cube
open GaussianFoundations.Cost GaussianFoundations.Flag
open scoped symmDiff RealInnerProductSpace

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P]

/-- `if x ∈ Z then 1 / 2 else -(1 / 2)`, as used in `Cube.corner_compl`, `Cube.Fibre.q_corner`. -/
def corner (Z : Finset s) (x : s) : ℝ := if x ∈ Z then 1 / 2 else -(1 / 2)

theorem corner_compl (Z : Finset s) : corner Zᶜ = -corner Z := by ext x; by_cases h : x ∈ Z <;> simp [corner, h]

theorem corner_induction (I : Set s) {p : (s → ℝ) → Prop} (zero : p 0)
    (step : ∀ ξ, ∀ c > (0 : ℝ), ∀ Z, (∀ a ∈ I, ∀ b ∈ I, (a ∈ Z ↔ b ∈ Z)) → p ξ → p (ξ + c • corner Z))
    (ξ : s → ℝ) (h : ∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) : p ξ := by
  suffices ∀ V : Finset ℝ, p fun x => if ξ x ∈ V then ξ x else 0 by simpa using this (.image ξ .univ)
  intro V
  induction V using Finset.induction with
  | empty => exact zero
  | insert r V m ih =>
    obtain l | rfl | l := lt_trichotomy r 0
    · convert step _ (-r) (by simpa) {x | ξ x ≠ r} (by grind) (step _ (-r) (by simpa) ∅ (by simp) ih) using 1
      ext; simp [corner]; grind
    · convert ih using 1; grind
    · convert step _ r l {x | ξ x = r} (by grind) (step _ r l .univ (by simp) ih) using 1
      ext; simp [corner]; grind

namespace Fibre
variable {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ} (F : Fibre s Φ v C D)

variable (D) in
/-- `(2 * √D) • (WithLp.linearEquiv 2 ℝ (s → ℝ)).symm.toLinearMap`, as used in `Cube.Fibre.inner_vec`, `Cube.Fibre.span`. -/
def vec : (s → ℝ) →ₗ[ℝ] EuclideanSpace ℝ s := (2 * √D) • (WithLp.linearEquiv 2 ℝ (s → ℝ)).symm.toLinearMap

/-- Construction for cube axes used in `Cube.Fibre.q_add`, `Cube.Fibre.q_mem`. -/
def q (ξ : s → ℝ) : Flag (F.L.Sub Unit) := ofVector (fun Z => vec D (corner Z)) F.y (vec D ξ)

variable (hD : 0 < D)
include hD

omit [DecidableEq s] in
theorem inner_vec (ξ η : s → ℝ) : ⟪vec D ξ, vec D η⟫ = 4 * D * ∑ x, ξ x * η x := by
  rw [PiLp.inner_apply, Finset.mul_sum]; congr 1; ext x
  simp [vec]; linear_combination 4 * ξ x * η x * Real.sq_sqrt hD.le

theorem euclid : Euclid (fun Z => vec D (corner Z)) F.y where
  opposite Z := ⟨Zᶜ, by simp [corner_compl], add_eq_zero_iff_ae.2 (F.opposite Z)⟩
  le Z Z' := by
    have e x : corner Z x * corner Z' x = 1 / 4 - if x ∈ Z ∆ Z' then 1 / 2 else 0 := by
      simp only [corner, Finset.mem_symmDiff]; grind
    refine le_of_eq_of_le ?_ (F.pair Z Z')
    simp [inner_vec hD, e]; ring

theorem span : Submodule.span ℝ (Set.range fun Z : Finset s => vec D (corner Z)) = ⊤ := top_unique fun ξ _ => by
  convert corner_induction ∅ (p := fun ξ => vec D ξ ∈ Submodule.span ℝ (Set.range fun Z : Finset s => vec D (corner Z)))
    (by simp) (fun ξ c _ Z _ h => by
      rw [map_add, _root_.map_smul]; exact add_mem h (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Z, rfl⟩)))
    ((2 * √D)⁻¹ • ξ.ofLp) (by simp)
  ext; simp [vec]; field_simp

theorem pair_q (ξ η) : (F.q ξ).pair (F.q η) = 4 * D * ∑ x, ξ x * η x :=
  ((F.euclid hD).pair_eq (span hD) ..).trans (inner_vec hD ..)

theorem q_add : Additive F.q := fun ξ η => by rw [q, map_add]; exact (F.euclid hD).add (span hD) ..

theorem q_smul {c : ℝ} (h : 0 ≤ c) (ξ) : F.q (c • ξ) = c • F.q ξ := by
  rw [q, _root_.map_smul]; exact (F.euclid hD).smul (span hD) h _

theorem q_corner (Z) : F.q (corner Z) = F.y Z := (F.euclid hD).single (span hD) Z

theorem q_mem {p : F.L.Sub Unit → Prop} (l : Flag.IsLat p) (h : ∀ j, p (F.c j)) (ξ t) : F.q ξ t ∈ closure {X | p X} :=
  (F.euclid hD).isIn (span hD) (P := (· ∈ closure {X | p X}))
    ⟨subset_closure l.bot, subset_closure l.top, fun a b => map_mem_closure₂ continuous_inf a b fun _ a _ => l.inf a,
      fun a b => map_mem_closure₂ continuous_sup a b fun _ a _ => l.sup a⟩ isClosed_closure
    (fun Z t => let ⟨j, e⟩ := F.step_mem Z t; subset_closure (e ▸ h j)) _ t

theorem q_maps (I : Set s) (a : A) (g) (σ : s → s)
    (h : ∀ Z : Finset s, (∀ a ∈ I, ∀ b ∈ I, (a ∈ Z ↔ b ∈ Z)) → loc g g * swap Z = swap {x | σ x ∈ Z} * loc g g) :
    ∀ ξ : s → ℝ, (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) →
      ∀ t, ∀ x ∈ F.q ξ t, (MonoidAlgebra.single g a : Op A s) • x ∈ F.q (ξ ∘ σ) t := by
  refine corner_induction I (fun t => ?_) fun ξ c hc Z hZ ih t => ?_
  · rw [Pi.zero_comp, (F.q_add hD).zero, Flag.zero_apply]; split <;> simp
  rw [show (ξ + c • corner Z) ∘ σ = ξ ∘ σ + c • corner {x | σ x ∈ Z} by ext; simp [corner]]
  simp only [F.q_add hD _ _, F.q_smul hD hc.le, F.q_corner hD]
  have e (x : Unit → F.L.M) : act (.of fun _ _ : Unit => (MonoidAlgebra.single g a : Op A s)) x =
    (MonoidAlgebra.single g a : Op A s) • x := by ext; simp [act_apply]
  suffices image (.of fun _ _ => (MonoidAlgebra.single g a : Op A s)) ((F.q ξ + c • F.y Z) t) ≤
    (F.q (ξ ∘ σ) + c • F.y {x | σ x ∈ Z}) t from fun x hx => this ⟨x, hx, e x⟩
  rw [Flag.add_apply (F.q (ξ ∘ σ))]; refine le_glb fun b => ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Lin.Sub.mem_sup.1 (add_le_sup (F.q ξ) (c • F.y Z) (a := b) (b := t - b) (by simp) hx)
  rw [Flag.smul_apply _ hc] at hw ⊢
  exact Lin.Sub.mem_sup.2 ⟨_, ih _ u hu, _, F.equivariant a g _ _ (h Z hZ) _ w hw, by simp [e]⟩

theorem gate_smul_mem {I g} (h : IsGate I g) (a : A) {ξ : s → ℝ} (hξ : ∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) :
    ∀ t, ∀ x ∈ F.q ξ t, (MonoidAlgebra.single g a : Op A s) • x ∈ F.q ξ t := by
  refine F.q_maps hD I a g id (fun Z hZ => ?_) ξ hξ
  have (x y : s → Bool) i : g (fun i => if i ∈ Z then x i else y i) i = if i ∈ Z then g x i else g y i := by
    by_cases m : i ∈ I
    · split <;> exact h.reads _ _ (by grind) i m
    · simp [h.writes _ i m]
  ext <;> simp [loc, swap, swapPerm, Function.Involutive.toPerm, this]

theorem move_q {g : Equiv.Perm (s → Bool)} {σ : s → s} (h : ∀ x, g x = x ∘ σ) (ξ) :
    ∀ t, ∀ x ∈ F.q ξ t, (MonoidAlgebra.single g 1 : Op A s) • x ∈ F.q (ξ ∘ σ) t :=
  F.q_maps hD ∅ 1 g σ (fun Z _ => by ext <;> simp [loc, swap, swapPerm, Function.Involutive.toPerm, h]) ξ (by simp)

theorem tail_edge {Z Z' : Finset s} (h : (Z ∆ Z').card = 1) {t : ℝ} (ht : 0 ≤ t) :
    rk (F.q (corner Z - corner Z') (t + 1)) ≤ C * Real.exp (-t) := by
  have e := F.q_add hD (corner Z') (corner Z - corner Z')
  rw [add_sub_cancel, F.q_corner hD, F.q_corner hD] at e
  generalize F.q (corner Z - corner Z') = w at *
  have i := integrates_meanOn (F.y Z') (w (t + 1))
  have j : Integrates _ _ := ⟨i.1.comp_sub_right 1, (MeasureTheory.integral_sub_right_eq_self _ 1).trans i.2⟩
  refine le_trans (le_trans (by simp) (((j.sub i).add (integrates_meanOn (.const 1) (w (t + 1)))).le
    (integrates_excess_shift (F.y Z) (F.y Z') t) fun u => ?_)) (F.tail Z Z' t h ht)
  have := excess_mono₃ (inf_le_add (F.y Z') w (a := u - 1) (b := t + 1) (c := u + t) (by simp)) (le_refl (F.y Z' u))
  rw [← e, excess_eq_rank_sub_rank_inf₂] at this
  have l := rk_mono (by order : F.y Z' (u - 1) ⊓ w (t + 1) ⊓ F.y Z' u ≤ F.y Z' u ⊓ w (t + 1))
  simp only [Flag.const_apply, sub_nonpos]
  split_ifs <;> simp only [top_inf_eq, bot_inf_eq, rk_bot] <;> linarith

theorem tail_single (x : s) {c t : ℝ} (hc : c ≠ 0) (ht : 0 ≤ t) :
    rk (F.q (Pi.single x c) (|c| * (t + 1))) ≤ C * Real.exp (-t) := by
  obtain ⟨Z, Z', h, e⟩ : ∃ Z Z' : Finset s, (Z ∆ Z').card = 1 ∧ Pi.single x c = |c| • (corner Z - corner Z') := by
    obtain l | l := le_total 0 c
    exacts [⟨{x}, ∅, by simp [symmDiff_def], by ext; simp [corner]; grind⟩,
      ⟨∅, {x}, by simp [symmDiff_def], by ext; simp [corner]; grind⟩]
  rw [e, F.q_smul hD (abs_nonneg c), Flag.smul_apply _ (by positivity), mul_div_cancel_left₀ _ (by positivity)]
  exact F.tail_edge hD h ht

end Fibre
end GaussianFoundations.Cube
