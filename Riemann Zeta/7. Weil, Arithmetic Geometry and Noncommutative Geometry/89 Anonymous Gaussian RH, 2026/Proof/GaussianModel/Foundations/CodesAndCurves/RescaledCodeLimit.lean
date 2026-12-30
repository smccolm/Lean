-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.RichCodes

noncomputable section
namespace GaussianFoundations.PrimeDivisors
open Filter Topology Probe
variable {Z : Flow} {L₀ L L' : Lin} [World L₀] [World L] [World L'] {P : Type} {D₀ : PrimeDivisors L₀ P} {A₀ : Z → L₀.Sub Unit}

/-- Predicate for rescaled code limit used in `PrimeDivisors.InheritsDistanceBounds.map`, `PrimeDivisors.InheritsDistanceBounds.self`. -/
def InheritsDistanceBounds (D₀ : PrimeDivisors L₀ P) (A₀ : Z → L₀.Sub Unit) (A : Z → L.Sub Unit) : Prop := ∃ D : PrimeDivisors L P, ∀ p z z' (ε : ℝ), ∀ t > (0 : ℝ),
  (∀ ξ : ℝ, distAt ((t * ξ.exp) • D₀.div p) (A₀ (z * Z.real ξ)) (A₀ (z' * Z.real ξ)) ≤ ε) → distAt (t • D.div p) (A z) (A z') ≤ ε

theorem InheritsDistanceBounds.self : D₀.InheritsDistanceBounds A₀ A₀ := ⟨D₀, fun p z z' ε t _ h => by simpa using h 0⟩

theorem InheritsDistanceBounds.map {A : Z → L.Sub Unit} (h : D₀.InheritsDistanceBounds A₀ A) (φ : Ext L L') : D₀.InheritsDistanceBounds A₀ fun z => φ (A z) :=
  have ⟨D, h⟩ := h
  ⟨⟨fun p => φ.div (D.div p), fun p => ext_div_nonneg φ (D.div_nonneg p), fun p => by rw [φ.divisorDegree_div, D.divisorDegree_div],
    fun e => by rw [← ext_div_inf, D.div_inf e, map_zero]⟩, by simpa only [← map_smul, ext_distAt]⟩

theorem InheritsDistanceBounds.limit {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} [∀ n, World (L n)] {k ξ : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 L k L') {A : ∀ n, Z → (L n).Sub Unit}
    {A' : Z → L'.Sub Unit} (h : ∀ n, D₀.InheritsDistanceBounds A₀ (A n)) (hk : ∀ n, k n = Real.exp (ξ n))
    (H : ∀ z, Λ.To (fun n => A n (z * Z.real (ξ n))) (A' z)) : D₀.InheritsDistanceBounds A₀ A' := by
  choose D hD using h
  choose V e V0 one using fun p => Λ.exists_div_of_tendsto (V := fun n => k n • (D n).div p) (C := 1)
    (fun n => smul_nonneg (Λ.pos n).le ((D n).div_nonneg p)) (by simp [(D _).divisorDegree_div, (Λ.pos _).ne'])
  refine ⟨⟨V, V0, one, fun d => Λ.div_ext fun n => by simpa [e] using smul_inf_smul (Λ.pos n).le (Λ.pos n).le ((D n).div_inf d)⟩,
    fun p z z' ε t t0 h => le_of_tendsto' ((H z).tendsto_distAt (H z') (by simp [one, t0.ne'])) fun n => ?_⟩
  rw [map_smul, e, smul_smul]
  exact hD n _ _ _ _ _ (mul_pos t0 (Λ.pos n)) fun η => by simpa [hk, Real.exp_add, Z.real_add, mul_assoc] using h (ξ n + η)

theorem InheritsDistanceBounds.congruent {A : Z → L.Sub Unit} (h : D₀.InheritsDistanceBounds A₀ A) {ℓ : P → ℝ} (pos : ∀ p, 0 < ℓ p) : ∃ D : PrimeDivisors L P, ∀ {p u ε h}, 0 < h →
    (∀ z, distAt ((h * Z.exp z * ℓ p) • D₀.div p) (A₀ (z * u)) (A₀ z) ≤ ε) → ∀ z, distAt ((h * Z.exp z * ℓ p) • D.div p) (A (z * u)) (A z) ≤ ε :=
  h.imp fun D hD p u ε h h0 H z => hD _ _ _ _ _ (mul_pos (mul_pos h0 (Z.exp_pos z)) (pos p)) fun ξ => by
    convert H (z * Z.real ξ) using 3
    · simp; ring
    · simp only [mul_assoc, Z.real_comm]

theorem InheritsDistanceBounds.exists_code {π : Primes Z} {c : Code L₀ π} {A : Z → L.Sub Unit} (h : c.InheritsDistanceBounds c.A A) {b : Shape Z} {C : ℝ} (f : b.Fits C c.A)
    (f' : b.Fits C A) : ∃ c' : Code L π, c'.A = A ∧ (c.Lipschitz → c'.Lipschitz) ∧ (c.Faithful → c'.Faithful) := by
  obtain ⟨D, key⟩ := h.congruent π.pos_pos
  have eq z z' : A z = A z' ↔ c.A z = c.A z' := by rw [← dist_eq_zero, f'.dist_eq, ← f.dist_eq, dist_eq_zero]
  exact ⟨⟨D, A, f'.bdl, f'.uniformContinuous, ⟨C, f'.ht_le⟩, fun ε e => (c.congruent ε e).imp fun h H => ⟨H.1, H.2.mono fun p => key H.1⟩,
    by simpa only [ne_eq, eq] using c.exists_ne⟩, rfl, fun ⟨C, H⟩ => ⟨C, fun h h0 => (H h h0).mono fun p H z j l => key h0 (H · j l) z⟩,
    fun H u p e => H u p fun z => (eq ..).1 (e z)⟩

end GaussianFoundations.PrimeDivisors
