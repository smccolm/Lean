-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.GeneralCode
import GaussianModel.Foundations.MovingDivisors.Defs
import GaussianModel.Foundations.RiemannRoch.Statement
import GaussianModel.Foundations.Classes.PartialEmbeddings
import GaussianModel.Foundations.Graphs.Boxes.Profile

namespace GaussianFoundations.Statement
open Lin.Sub Sheaf RiemannRochFamily Topology
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] {C : Constants L} {A : Z → L.Sub Unit}

/-- Conditions for curves with fields `tens`, `generation`, `exact`. See `Sections.rest`. -/
structure RiemannRochSectionProperties (σ : Sections C A) : Prop where
  tens {ι κ : Type} [Finite ι] [Finite κ] (k) {F : L.Sheaf ι} {X : L.Sub κ} : σ.Dom F → C X → On σ.sitesᶜ X →
    σ.Γ k (F.tens (sheaf X)) = ((σ.Γ k F).tens X).reindex (.prodAssoc ..)
  generation {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {k : ℕ} {w w' : ℝ} {F : L.Sheaf ι} : σ.Dom F → 0 ≤ w → w ≤ w' → w' ≤ k →
    exc ((σ.Γ k F ⊓ (σ.T k w').left ι).map (f.right (Fin k))) ((σ.T k w).left κ) ≤ (w' - w) * rk ((sat F).map f)
  exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {k : ℕ} {w : ℝ} {F : L.Sheaf ι} : σ.Dom F → 0 ≤ w → w ≤ k →
    exc (σ.Γ k (F.map f) ⊓ (σ.T k w).left κ) ((σ.Γ k F ⊓ (σ.T k w).left ι).map (f.right (Fin k))) ≤ H1 ⊥ (F ⊓ ker f) w

/-- Predicate for curves used in `Join.theoremA`, `Main.first_theorem_on_codes`. -/
def RiemannRochForLimitCode : Prop := ∀ (Z : Flow) (π : AnyPrimes Z) (L : Lin) [World L] (c : AnyCode L π),
  ∃ (G : Family.Solution ⟨L, c.A⟩) (c' : AnyCode G.L π) (_ : Sheaves G.L) (σ : Sections G.Λ.constants G.A), c'.A = G.A ∧ RiemannRochSectionProperties σ

/-- Conditions for curves with fields including `algebraic`, `comap_widen`, `rk_eq`, `sup`. See `Statement.TheoremB`. -/
structure HasGraphs (π : Primes Z) (σ : Sections C A) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) : Prop where
  algebraic {ψ} (k) : IsProfile ψ → C.algebraic A (K k ψ) ∧ On σ.sites (K k ψ)
  comap_widen {ψ j k} (h : j ≤ k) : IsProfile ψ → (K k ψ).comap (.widen h) = K j ψ
  rk_eq {ψ} {k : ℕ} {w : ℝ} : IsProfile ψ → 0 ≤ w → w ≤ k → rk (K k ψ ⊓ σ.T k w) = max (w - ∫ z, ψ z) 0
  sup {ψ ψ'} (k) : IsProfile ψ → IsProfile ψ' → K k (ψ ⊔ ψ') = K k ψ ⊓ K k ψ'
  translate (u : Z) : ∃ tr : PartialRankEmbedding (C.algebraic A) L, (∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → tr X = X) ∧
    (∀ g z, tr (perm g (A z)) = perm g (A (z * u))) ∧ ∀ k ψ, IsProfile ψ → tr (K k ψ) = K k fun z => ψ (z * u⁻¹)
  bumps : ∀ V ∈ 𝓝 (1 : Z), ∃ ψ, IsProfile ψ ∧ Continuous ψ ∧ tsupport ψ ⊆ V ∧ 0 < ∫ z, ψ z ∧ ∫ z, Z.exp z * ψ z = ∫ z, ψ z ∧
    (∃ c, ∀ h > 0, ∀ (u : Z) (k : ℕ), ∀ w ∈ Set.Icc (0 : ℝ) k, let Y := K k (fun z => h * ψ (z * u⁻¹)) ⊓ σ.T k w
      Bdl Y ∧ ht Y ≤ h * Z.exp u * ((∫ z, ψ z) * w + c * h)) ∧ π.Weil ψ

open MeasureTheory Places Filter

/-- Conditions for curves with fields including `generic`, `unit_nonneg`, `normal`, `orders`. See `Curve.areGraphs`. -/
structure AreGraphs [Places L] (X : Curve L Z) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) (unit : X.Point → L.Place → ℝ) : Prop where
  generic : X.generic.NeBot
  unit_nonneg (y v) : 0 ≤ unit y v
  normal : ∀ᶠ y in X.generic, (∀ᵐ v, 0 < unit y v ↔ ∃ σ, y.Pure v σ) ∧
    MeasurePreserving y.offset (volume.withDensity fun v => .ofReal (unit y v)) volume
  orders : ∀ᶠ y in X.generic, ∀ v v' u, 0 < unit y v → 0 < unit y v' → y.offset v = u * y.offset v' →
    ∀ (ι : Type) [Finite ι] (f : Mat ι Unit) (Y : L.Sub ι), X.Expr Y → ∀ a,
      tail ((sheaf (X.tr u Y)).map f) v' (unit y v' * (Z.exp u * a)) = tail ((sheaf Y).map f) v (unit y v * a)
  sections {ψ} : IsProfile ψ → ∃ I : ℕ → X.Point → L.Sheaf Unit, (∀ n, X.Moving (I n)) ∧ ∀ᶠ y in X.generic,
    (∀ n, X.σ.Dom (I n y)) ∧ TendsTo (I · y) (fun v => unit y v * ψ (y.offset v)) ∧
      ∀ k, y.Dom (K k ψ) ∧ Tendsto (fun n => X.σ.Γ k (I n y)) atTop (𝓝 ((y (K k ψ)).left Unit))

/-- Structure for curves with fields including `continuous`, `pos`, `symm`, `ht_le`. See `Statement.GoodBump.toIsProfile`. -/
structure GoodBump (π : Primes Z) (σ : Sections C A) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) (C₀ : ℝ) (ψ : Z → ℝ) : Prop extends IsProfile ψ where
  continuous : Continuous ψ
  pos : 0 < ψ 1
  symm (z) : ψ z⁻¹ = Z.exp z * ψ z
  ht_le : ∀ h > 0, ∀ (u : Z) (k : ℕ), ∀ w ∈ Set.Icc (0 : ℝ) k, let Y := K k (fun z => h * ψ (z * u⁻¹)) ⊓ σ.T k w
    Bdl Y ∧ ht Y ≤ h * Z.exp u * ((∫ z, ψ z) * w + 450 * C₀ ^ 2 * h)
  weil : π.Weil ψ

/-- Predicate for curves used in `Statement.TheoremB`. -/
def HasBumps [Places L] (π : Primes Z) (X : Curve L Z) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) (unit : X.Point → L.Place → ℝ) : Prop :=
  ∃ (B : L.Sub Unit) (C₀ t₁ : ℝ) (s : Z → ℝ → ℝ), X.Expr B ∧ (∀ z, ht (X.tr z B) ≤ C₀ * Z.exp z) ∧
    (∀ᶠ y : X.Point in X.generic, ∀ v, 0 < unit y v → ∀ h, tail (sheaf B ⊔ sheaf (y B)) v (unit y v * h) = s (y.offset v) h) ∧
    let bump (t : ℝ) (σ : Z) := ∫ h in Set.Ioi 0, max (s σ h - t) 0
    (∀ t ∈ Set.Ioo t₁ (1 - rk B), GoodBump π X.σ K C₀ (bump t)) ∧ ∀ V ∈ 𝓝 1, ∃ t ∈ Set.Ioo t₁ (1 - rk B), tsupport (bump t) ⊆ V

/-- Predicate for curves used in `Join.theoremB`, `Main.second_theorem_on_codes`. -/
def TheoremB : Prop := ∀ (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (L : Lin) [World L] (c : Code L π),
  Z.Lie → π.Independent → c.Lipschitz → c.Faithful →
    ∃ (G : Family.Solution ⟨L, c.A⟩) (c' : Code G.L π) (_ : Sheaves G.L) (_ : Places G.L) (X : Curve G.L Z),
      c'.A = G.A ∧ c'.Lipschitz ∧ c'.Faithful ∧ X.A = G.A ∧ X.C = G.Λ.constants ∧ RiemannRochSectionProperties X.σ ∧
        ∃ K unit, HasGraphs π X.σ K ∧ AreGraphs X K unit ∧ HasBumps π X K unit

end GaussianFoundations.Statement
