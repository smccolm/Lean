-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Basic
import GaussianModel.Foundations.Fibres.Defs
import GaussianModel.Foundations.Orbits.LinearAlgebra
import GaussianModel.Foundations.Orbits.Integrals

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf MeasureTheory Set Metric Function
variable {Z : Flow} {Θ : Set Z} {a τ : ℝ} {π : Z}

namespace Orbits

/-- Construction for staircase used in `Orbits.bar_slide`, `Orbits.integral_bar`. -/
def bar (a : ℝ) (Θ : Set Z) : Z → ℝ := Θ.indicator fun _ => a

theorem isProfile_bar (n : 0 ≤ a) (c : IsCompact Θ) : IsProfile (bar a Θ) := .const c.measurableSet c.isBounded n
theorem integral_bar (m : MeasurableSet Θ) : ∫ σ, bar a Θ σ = a * volume.real Θ := (integral_indicator_const a m).trans (mul_comm ..)

/-- `(· * u⁻¹) ⁻¹' Θ`, as used in `Orbits.bar_slide`, `Orbits.volume_slide`. -/
def slide (u : Z) (Θ : Set Z) : Set Z := (· * u⁻¹) ⁻¹' Θ

theorem bar_slide : bar a (slide π Θ) = Z.shift π (bar a Θ) := rfl
theorem compact_slide (u) (c : IsCompact Θ) : IsCompact (slide u Θ) := (Homeomorph.mulRight u⁻¹).isCompact_preimage.2 c
@[simp] theorem volume_slide : volume.real (slide π Θ) = volume.real Θ := congrArg ENNReal.toReal (measure_preimage_mul_right ..)

end Orbits

namespace Curve
open Orbits
variable {L F : Lin} [World L] [Sheaves L] [Places L] [Tensor F] (c : Curve L Z) [MovingDivisors c] [Graphs c] {k k' : ℕ} {g : Equiv.Perm Site}

/-- `exc ⊤ (x E ⊔ (x (c.K k (bar τ Θ))).left κ)`, as used in `Curve.area_le`, `Curve.staircase`. -/
def conditions {κ : Type} [Finite κ] (x : c.Valued F) (E : L.Sub (Fin k × κ)) (τ : ℝ) (Θ : Set Z) : ℝ := exc ⊤ (x E ⊔ (x (c.K k (bar τ Θ))).left κ)

/-- `(c.K k' φ').left _ ⊔ (perm g (c.K k φ)).right _`, as used in `Curve.staircase`. -/
def boxKernel (g : Equiv.Perm Site) (k' k : ℕ) (φ' φ : Z → ℝ) : L.Sub (Fin k' × Fin k) := (c.K k' φ').left _ ⊔ (perm g (c.K k φ)).right _

/-- `c.σ.Γ k' (sheaf (perm g (c.K k ψ)))`, as used in `Curve.area_le`, `Curve.exc_top_multiples_sup_le`. -/
def multiples (g : Equiv.Perm Site) (k' k : ℕ) (ψ : Z → ℝ) : L.Sub (Fin k' × Fin k) := c.σ.Γ k' (sheaf (perm g (c.K k ψ)))

variable [RegularDivisors L]

theorem exc_top_K_eq_integral {φ : Z → ℝ} (p : IsProfile φ) (l : ∫ σ, φ σ ≤ k) : exc ⊤ (c.K k φ) = ∫ σ, φ σ := by simp [Orbits.excess_top₂, c.rk_K p, l]

theorem staircase (x : c.Valued F) (per : π ∈ c.periods x) (hg : Disjoint c.σ.sites (g '' c.σ.sites)) {α : Type} [Fintype α] {S : α → Set Z}
    {a b : α → ℝ} (cΘ : IsCompact Θ) (cS : ∀ j, IsCompact (S j)) (dis : Pairwise (Disjoint on S)) (a₀ : ∀ j, 0 ≤ a j) (aτ : ∀ j, a j ≤ τ)
    (b₀ : ∀ j, 0 ≤ b j) (w' : τ * volume.real Θ ≤ k') (w : ∑ j, b j * volume.real (S j) ≤ k) {D D' : L.Sub (Fin k' × Fin k)} (h : c.C D) (h' : c.C D') :
    ∑ j, (a j * volume.real Θ * (b j * volume.real (S j)) - exc D (c.boxKernel g k' k (bar (a j) Θ) (bar (b j) (S j))) -
      exc D' (c.boxKernel g k' k (bar (a j) Θ) (bar (b j) (slide π (S j))))) ≤ c.conditions x (D ⊔ D') τ Θ := by
  have p j := isProfile_bar (b₀ j) (cS j)
  have anti {s t : ℝ} (n : 0 ≤ s) (l : s ≤ t) : c.K k' (bar t Θ) ≤ c.K k' (bar s Θ) :=
    c.K_anti (isProfile_bar n cΘ) (isProfile_bar (n.trans l) cΘ) (fun _ => indicator_le_indicator l) _
  have off φ := On.compl (On.image (c.on_K k φ) g) hg
  have sum (s : Finset α) : s.inf (fun j => c.K k (bar (b j) (S j))) = c.K k (∑ j ∈ s, bar (b j) (S j)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s n ih =>
      have q := IsProfile.sum (s := s) fun j _ => p j
      rw [Finset.inf_cons, ih, Finset.sum_cons, ← c.K_sup (p i) q]
      congr 1; ext σ
      by_cases m : σ ∈ S i
      · have : ∑ j ∈ s, bar (b j) (S j) σ = 0 :=
          Finset.sum_eq_zero fun j o => indicator_of_notMem (disjoint_right.1 (dis (ne_of_mem_of_not_mem o n)) m) _
        simp [this, (p i).nonneg]
      · simpa [show bar (b i) (S i) σ = 0 from indicator_of_notMem m _] using q.nonneg σ
  rw [conditions, x.map_sup h h']
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) <| Orbits.staircase x (A := fun j => c.K k' (bar (a j) Θ))
    (K := fun j => perm g (c.K k (bar (b j) (S j)))) (K' := fun j => perm g (c.K k (bar (b j) (slide π (S j))))) (b := fun j => b j * volume.real (S j))
    (by simp) (by simp) (by simp) (by simp) (c.alg_of_const h) (c.alg_of_const h') (fun _ => c.on_K _ _) (fun _ => off _) (fun _ => off _)
    (fun i j => (le_total _ _).imp (anti (a₀ j)) (anti (a₀ i))) (fun j => anti (a₀ j) (aτ j)) (fun s => ?_) fun s => ?_
  · have e := integral_bar (a := a j) cΘ.measurableSet
    rw [c.exc_top_K_eq_integral (isProfile_bar (a₀ j) cΘ) (e ▸ (mul_le_mul_of_nonneg_right (aτ j) measureReal_nonneg).trans w'), e]; rfl
  · have e : ∫ σ, (∑ j ∈ s, bar (b j) (S j)) σ = ∑ j ∈ s, b j * volume.real (S j) := by
      simp only [Finset.sum_apply, integral_finsetSum s fun j _ => (p j).integrable, integral_bar (cS _).measurableSet]
    rw [← Hom.map_finsetInf, sum, ← (perm g).map_top, Emb.excess_hom_eq, c.exc_top_K_eq_integral (.sum fun j _ => p j), e]
    exact e ▸ (Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (b₀ j) measureReal_nonneg).trans w
  · rw [← c.mem_periods.1 per (s.inf fun j => perm g (c.K k (bar (b j) (S j)))) (c.Alg.finsetInf (by simp)), PHom.map_finsetInf _ (by simp)]
    simp only [bar_slide, c.K_shift (p _), c.tr_perm]

theorem area_le [IsMulCommutative Z] [GraphBoxes c] (lip : c.Lipschitz) : ∃ C ≥ 0, ∀ {g : Equiv.Perm Site}, Disjoint c.σ.sites (g '' c.σ.sites) →
    ∀ {F : Lin} [Tensor F] (x : c.Valued F) {π ψ ψ' B} (P : Stairs ψ ψ' π B) {τ Θ θ} {k' k : ℕ}, π ∈ c.periods x → IsProfile ψ → IsProfile ψ' →
      (∀ σ, Z.exp σ * ψ σ ≤ τ) → IsCompact Θ → Θ ⊆ ball θ P.δ → τ * volume.real Θ ≤ k' → ∫ σ, ψ' σ ≤ k →
      volume.real Θ * P.area C ≤ c.conditions x (c.multiples g k' k ψ ⊔ c.multiples g k' k ψ') τ Θ := by
  obtain ⟨C, C₀, box⟩ := c.boxes lip
  refine ⟨C, C₀, fun {g} hg F _ x π ψ ψ' B P τ Θ θ k' k per p p' hτ cΘ sub w' w => ?_⟩
  have cS j := compact_slide θ (P.compact j)
  have here j := P.near j _ (P.pt_mem j) (P.pt j) (by simpa using P.pos)
  have near j σ θ' (m : θ' ∈ Θ) (h : σ * θ' ∈ slide θ (P.set j)) := P.near j _ h σ (by
    rw [← dist_mul_right _ _ θ]; simpa using mem_ball'.1 (sub m))
  have e ψ φ' φ : exc (c.multiples g k' k ψ) (c.boxKernel g k' k φ' φ) =
      exc ((c.σ.copy g⁻¹).Γ k' (sheaf (c.K k ψ))) ((perm g⁻¹ (c.K k' φ')).left (Fin k) ⊔ (c.K k φ).right (Fin k')) := by
    rw [← (perm g⁻¹).excess_hom_eq, c.σ.copy_Γ, inv_inv, move_sheaf, boxKernel, Hom.map_sup, Lax.map_left, Lax.map_right, perm_inv_perm]; rfl
  have hg' : Disjoint (⇑g⁻¹ '' c.σ.sites) c.σ.sites := by simpa [image_image] using disjoint_image_of_injective g⁻¹.injective hg
  refine le_trans ?_ (c.staircase x per hg cΘ cS (fun i j n => (P.disjoint n).preimage _)
    P.a_nonneg (fun j => (here j).1.trans (hτ _)) P.b_nonneg w' (le_trans ?_ w) (c.σ.const_Γ ..) (c.σ.const_Γ ..))
  · rw [Stairs.area, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have cS' := compact_slide π (cS j)
    have one := (e ψ (bar _ _) (bar _ _)).trans_le <|
      (box hg' p cΘ.measurableSet cΘ.isBounded (cS j).measurableSet (cS j).isBounded (ν := P.ν j) (P.a_nonneg j) (P.b_nonneg j) k' k).1
        fun σ θ' m h => have n := near j σ θ' m h; ⟨n.2.2.1, n.1⟩
    have two := (e ψ' (bar _ _) (bar _ _)).trans_le <|
      (box hg' p' cΘ.measurableSet cΘ.isBounded cS'.measurableSet cS'.isBounded (P.a_nonneg j) (P.b_nonneg j) k' k).2
        (inv_pos.2 ((inv_pos.2 (Z.exp_pos _)).trans_le (here j).2.2.2)) fun σ θ' m h => by
          have n := near j (σ * π⁻¹) θ' m (by rwa [mul_assoc, mul_comm' π⁻¹, ← mul_assoc])
          rw [inv_mul_cancel_right] at n
          exact ⟨inv_le_of_inv_le₀ (Z.exp_pos _) n.2.2.2, n.2.1⟩
    simp only [volume_slide, inv_inv, multiples] at one two ⊢
    linarith
  · have i := p'.integrable.comp_mul_right π
    have m j := (P.compact j).measurableSet
    rw [← integral_mul_right_eq_self ψ' π]
    refine le_trans ?_ (setIntegral_le_integral (s := ⋃ j, P.set j) i (.of_forall fun _ => p'.nonneg _))
    rw [integral_iUnion_fintype m P.disjoint fun _ => i.integrableOn]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [volume_slide]
    exact setIntegral_ge_of_const_le_real (m j) (P.compact j).measure_ne_top (fun s h => (P.near j s h s (by simpa using P.pos)).2.1) i.integrableOn

end GaussianFoundations.Curve
