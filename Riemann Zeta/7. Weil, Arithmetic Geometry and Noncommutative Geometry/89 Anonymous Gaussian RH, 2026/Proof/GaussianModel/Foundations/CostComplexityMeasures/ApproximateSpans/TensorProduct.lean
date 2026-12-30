import GaussianModel.Foundations.CostComplexityMeasures.Ladders.Defs
import GaussianModel.Foundations.CostComplexityMeasures.ApproximateSpans.BohrTransference

namespace GaussianFoundations.Cost
open Matrix Kronecker

theorem Dual.near_iff_hull {α β ι R : Type} [Fintype α] [Fintype β] [Fintype ι] [CommRing R]
    (e : ι ≃ α × β) {H : ℝ} {F : Finset (Matrix α β ℤ)} {T : Matrix α β R} :
    Near H F T ↔ Dual.Hull H (F.image fun f i => f (e i).1 (e i).2) fun i => T (e i).1 (e i).2 := by
  have h {R : Type} [CommRing R] (ℓ : Matrix α β ℤ) (T : Matrix α β R) :
      pair ℓ T = ∑ i, (ℓ (e i).1 (e i).2 : R) * T (e i).1 (e i).2 := by
    rw [pair, ← Fintype.sum_prod_type', ← e.sum_comp]
  simp only [Near, Dual.Hull, Finset.forall_mem_image, h]
  exact ⟨fun h ℓ hℓ => by simpa using h (.of fun a b => ℓ (e.symm (a, b))) fun _ _ => hℓ _,
    fun h ℓ hℓ => h _ fun _ => hℓ _ _⟩

theorem near_kronecker : ∃ C : ℕ, ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
    {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)} {T : Matrix α β K}
    {T' : Matrix α' β' K}, 2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
    F.card ≤ m → F'.card ≤ m → (∀ f ∈ F, Bdd m f) → (∀ f ∈ F', Bdd m f) →
    (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) → Near (m ^ C) F T → Near (m ^ C) F' T' →
    Near m G (T ⊗ₖ T') := by
  refine ⟨70, ?_⟩
  intro α β α' β' K _ _ _ _ _ _ m F F' G T T' hm h1 h2 hF hF' bF bF' hG hT hT'
  have m1 : 1 ≤ m := by linarith
  have hC : (3 * m ^ 8) ^ 7 ≤ m ^ 70 :=
    calc _ ≤ (m ^ 2 * m ^ 8) ^ 7 := by gcongr; nlinarith
      _ = _ := by ring
  have m8 : m ≤ m ^ 8 := le_self_pow₀ m1 (by simp)
  have a := (((Dual.near_iff_hull (.refl _)).1 hT).mono hC).mem_nearSpan (m1.trans m8) (h1.trans m8)
  have b := (((Dual.near_iff_hull (.refl _)).1 hT').mono hC).mem_nearSpan (m1.trans m8) (h2.trans m8)
  refine (Dual.near_iff_hull (Equiv.prodProdProdComm α β α' β')).2 (Dual.hull_of_mem_nearSpan
    (Seed.nearSpan_tensor (m := m) (m' := m) (by positivity) (by positivity) ?_ ?_ ?_ a b) ?_)
  · exact Finset.forall_mem_image.2 fun f hf _ => bF f hf _ _
  · exact Finset.forall_mem_image.2 fun f hf _ => bF' f hf _ _
  · exact Finset.forall_mem_image.2 fun f hf => Finset.forall_mem_image.2 fun f' hf' =>
      Finset.mem_image.2 ⟨_, hG f hf f' hf', rfl⟩
  have h3 : (m ^ 8)⁻¹ ≤ m * m := (inv_le_one_of_one_le₀ (m1.trans m8)).trans (by nlinarith)
  rw [Fintype.card_prod, Nat.cast_mul]
  calc _ ≤ m * m * (m * ((m ^ 8)⁻¹ * (m * m) + (m ^ 8)⁻¹ * (m * m) + 3 * (m ^ 8)⁻¹ * (m * m))) := by
        gcongr <;> exact (Nat.cast_le.2 Finset.card_image_le).trans ‹_›
    _ = 5 / m ^ 3 := by field_simp; ring
    _ ≤ 5 / 2 ^ 3 := by gcongr
    _ < 1 := by norm_num

end GaussianFoundations.Cost
