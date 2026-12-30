import GaussianModel.Foundations.CategoriesAndStructures.Constants
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.Code
import GaussianModel.Foundations.Limit.Main
import GaussianModel.Foundations.Sheaves.Main
import GaussianModel.Foundations.Sheaves.Reduction.Primes

namespace GaussianFoundations.Bridge
open CategoryTheory Statement Filter Topology

theorem categoriesGiveWeil [CodesGiveWeil] : CategoriesGiveWeil := by
  intro C _ _ _ _ _ _ Z _ π τ W A lie ind h l f
  obtain ⟨L, _, c, -, -, -, l', f'⟩ := exists_code h
  exact CodesGiveWeil.out c lie ind (l' l) (f' f)

theorem hasCode_iff {Z : Flow} {π : Primes Z} : HasCode π ↔ ∃ (L : Lin) (_ : World L) (c : Code L π), c.Lipschitz ∧ c.Faithful := by
  constructor
  · rintro ⟨C, _, _, _, _, _, _, τ, W, A, h, l, f⟩
    obtain ⟨L, _, c, -, -, -, l', f'⟩ := exists_code h
    exact ⟨L, _, c, l' l, f' f⟩
  · rintro ⟨L, _, c, l, f⟩
    obtain ⟨τ, W, A, h, l', f'⟩ := Converse.exists_code c
    exact ⟨Converse.Obj L, _, _, _, inferInstance, _, inferInstance, τ, W, A, h, l' l, f' f⟩

variable {C P : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] {U : C} {Y Y' : Subobject U}

theorem exists_embeds_of_isConstant (τ : Twists C P) (h : IsConstant U) :
    ∃ (L : Lin) (_ : World L) (δ : PrimeDivisors L P) (n : ℕ) (φ : Subobject U → L.Sub (Fin n)), Embeds τ δ φ :=
  let ⟨L, _, δ, _, k⟩ := exists_structure_realizing_tensor_products τ; ⟨L, _, δ, exists_embeds (fun s => ⟨_, (k (0 : ℝ) s).1⟩) h⟩

theorem height_le_of_tendsto (h : IsConstant U) {X : ℕ → Subobject U} {r : ℝ} (b : IsSubbundle Y) (k : ∀ n, IsSubbundle (X n) ∧ height (X n) ≤ r)
    (t : Tendsto (fun n => distance (X n) Y) atTop (𝓝 0)) : height Y ≤ r := by
  obtain ⟨L, _, δ, n, φ, e⟩ := exists_embeds_of_isConstant (P := Empty) ⟨nofun, nofun, nofun, nofun⟩ h
  simp only [← e.dist_eq, ← tendsto_iff_dist_tendsto_zero] at t
  exact e.ht_eq b ▸ ((Degrees.closed r).mem_of_tendsto t (.of_forall fun n => ⟨e.bdl _, (e.ht_eq (k n).1).trans_le (k n).2⟩)).2

theorem liouville (τ : Twists C P) (h : IsConstant U) (b : IsSubbundle Y) (b' : IsSubbundle Y') {s : Finset P} {Δ : P → ℝ} (pos : ∀ p ∈ s, 0 < Δ p) :
    ∑ p ∈ s, Δ p * (distance Y Y' - τ.distance p (Δ p) Y Y') ≤ 2 * height Y + 2 * height Y' := by
  obtain ⟨L, _, δ, n, φ, e⟩ := exists_embeds_of_isConstant τ h
  rw [← e.ht_eq b, ← e.ht_eq b']
  refine (Finset.sum_congr rfl fun p m => ?_).trans_le (_root_.GaussianFoundations.Reduction.liouville δ (fun p m => (pos p m).le) (e.bdl Y) (e.bdl Y'))
  rw [e.dist_eq, e.distAt_eq p b b' (pos p m)]

end GaussianFoundations.Bridge
