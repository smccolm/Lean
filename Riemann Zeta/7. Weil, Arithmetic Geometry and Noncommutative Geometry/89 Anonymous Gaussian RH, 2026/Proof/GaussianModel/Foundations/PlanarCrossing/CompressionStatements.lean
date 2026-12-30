-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.PlaneGraphs

open Classical Filter

noncomputable section

namespace GaussianFoundations.Seed

variable {L E E' : Type}

/-- `ys.length = ℓ ∧ ∀ y ∈ ys, y < m`, as used in `Seed.Below.one`, `Seed.Below.two`. -/
def Below (m ℓ : ℕ) (ys : List ℕ) : Prop := ys.length = ℓ ∧ ∀ y ∈ ys, y < m

/-- Plane in the construction of compression statements. See `Seed.plane_one`. -/
inductive Plane (m : ℕ) : ℕ → ℕ → (List ℕ → ℕ) → Prop
  | cap {k : ℕ} {F : List ℕ → ℕ} : (∀ a < m, F [a] ≤ 1) → Plane m (k + 1) 1 F
  | merge {k i j : ℕ} {F G : List ℕ → ℕ} (t : ℕ → ℕ → ℕ → Bool) : Plane m k (i + j + 1) G →
      (∀ u v, Below m i u → Below m j v → ∀ a < m, ∀ b < m,
        F (u ++ a :: b :: v) = ∑ c ∈ Finset.range m, if t a b c then G (u ++ c :: v) else 0) →
      Plane m (k + 1) (i + j + 2) F
  | split {k i j : ℕ} {F G : List ℕ → ℕ} (t : ℕ → ℕ → ℕ → Bool) : Plane m k (i + j + 2) G →
      (∀ u v, Below m i u → Below m j v → ∀ a < m, F (u ++ a :: v) =
        ∑ b ∈ Finset.range m, ∑ c ∈ Finset.range m, if t a b c then G (u ++ b :: c :: v) else 0) →
      Plane m (k + 1) (i + j + 1) F

/-- Construction for compression statements used in `Seed.IsPatch`, `Seed.GridClaim`. -/
def assign {ℓ q m : ℕ} (ys : List ℕ) (z : Fin q → Fin m) : Fin ℓ ⊕ Fin q → ℕ :=
  Sum.elim (fun i => ys.getD i 0) fun i => z i

/-- Predicate for compression statements used in `Seed.gridClaim`, `Seed.Trees.IsConstraintNetwork.grid`. -/
def GridClaim : Prop :=
  ∀ (m ℓ q s a : ℕ) (test : Fin s → (Fin ℓ ⊕ Fin q → ℕ) → Prop), 1 ≤ m → 1 ≤ ℓ →
    (∀ c, ∃ S : Finset (Fin ℓ ⊕ Fin q), S.card ≤ a ∧ DependsOn (test c) S) →
    ∃ F, Plane (m ^ (a + 1)) (4 * (ℓ + q + 1) * (s + 1)) ℓ F ∧
      ∀ ys, Below m ℓ ys → F ys = Nat.card {z : Fin q → Fin m // ∀ c, test c (assign ys z)}

/-- Predicate for compression statements used in `Seed.Cut.isPatch_count`, `Seed.Round.exists_digits`. -/
def IsPatch (m Q ℓ : ℕ) (F : List ℕ → ℕ) : Prop :=
  ∃ (q : ℕ) (nb : Fin ℓ ⊕ Fin q → Finset (Fin ℓ ⊕ Fin q)) (ok : Fin ℓ ⊕ Fin q → Fin ℓ ⊕ Fin q → ℕ → ℕ → Prop),
    ℓ + q ≤ Q ∧ (∀ p, (nb p).card ≤ 4) ∧ (∀ p p', p' ∈ nb p → p ∈ nb p') ∧ ∀ ys, Below m ℓ ys →
      F ys = Nat.card {z : Fin q → Fin m // ∀ p, ∀ p' ∈ nb p, ok p p' (assign ys z p) (assign ys z p')}

/-- Structure for compression statements with fields including `j`, `ν`, `neg`, `error`. See `Seed.Round.agree_prod`. -/
structure Term where
  /-- Field of `Term` used by `Seed.Round.exists_digits`, `Seed.TreesClaim`. -/
  j : ℕ
  /-- Field of `Term` used by `Seed.Round.exists_digits`, `Seed.Term.value`. -/
  ν : ℤ
  /-- Field of `Term` used by `Seed.Term.value`, `Seed.Round.tagCount`. -/
  neg : Bool
  /-- Field of `Term` used by `Seed.Round.exists_digits`, `Seed.TreesClaim`. -/
  error : Bool
  /-- Field of `Term` used by `Seed.Round.exists_digits`, `Seed.TreesClaim`. -/
  k : ℕ
  /-- Field of `Term` used by `Seed.Round.agree_prod`, `Seed.Round.agree_frame`. -/
  N : List ℕ → ℕ

/-- `(-1) ^ τ.neg.toNat * 2 ^ τ.ν * τ.N ys`, as used in `Seed.TreesClaim`. -/
def Term.value (τ : Term) (ys : List ℕ) : ℝ := (-1) ^ τ.neg.toNat * 2 ^ τ.ν * τ.N ys

/-- Predicate for compression statements used in `Seed.Round.core`, `Seed.treesClaim`. -/
def TreesClaim : Prop :=
  CrossingBuilt → ∃ C : ℕ, 1 ≤ C ∧ ∀ Q : ℕ, ∃ K : ℕ, ∀ B : ℕ, ∃ K' : ℕ, ∀ᶠ n : ℕ in atTop, ∀ ℓ F, 1 ≤ ℓ → IsPatch (2 ^ n) Q ℓ F →
    ∃ (s : ℕ) (τ : Fin s → Term), s ≤ 2 ^ (C * n) ∧
      (∀ i, Plane (2 ^ (C * n)) (τ i).k ℓ (τ i).N ∧ (τ i).j ≤ K' * n ∧ -(K' * n : ℤ) ≤ (τ i).ν ∧
        if (τ i).error then (τ i).k ≤ K ∧ (τ i).ν ≤ -(B * n : ℤ) else (τ i).k ≤ C * ℓ ∧ (τ i).ν ≤ K * n) ∧
      ∀ ys, Below (2 ^ n) ℓ ys → (F ys : ℝ) = ∑ i, 2 ^ (τ i).j * (τ i).value ys ∧
        ∀ j, ∃ z : ℤ, ∑ i with (τ i).j = j, (τ i).value ys = z

/-- Construction for compression statements used in `Seed.Cut.rename_eq`, `Seed.Cut.rename_id`. -/
def rename (f : E → E') (v : List (Port (L ⊕ E))) : List (Port (L ⊕ E')) := v.map fun d => (d.1.map id f, d.2)

/-- Predicate for compression statements used in `Seed.Cut.cutClaim`, `Seed.Cut.exists_planeGluingFamily`. -/
def LabelledPlaneGraphStatement : Prop :=
  ∃ C : ℕ, ∀ b M : ℕ, 1 ≤ b → ∃ (Λ : Type) (N : Finset (List (Port (ℕ ⊕ Λ)))), N.card ≤ (M + b + 1) ^ C ∧
    (∀ v ∈ N, v.length ≤ 3 ∧ ∀ l, (.inl l, false) ∉ v) ∧
    (∀ G : Net (ℕ ⊕ Λ), (∀ v ∈ G, v ∈ N) → Paired (outerVertex (List.range b) ::ₘ G) →
      G.card ≤ C * M ∧ IsDisc (List.range b) G) ∧
    (∀ (ls : List ℕ) (G : Net (ℕ ⊕ Λ)), (∀ v ∈ G, v ∈ N) → Paired (outerVertex ls ::ₘ G) → ls.count 0 = 1 →
      ls.Perm (List.range b)) ∧
    ∀ (E : Type) (G : Net (ℕ ⊕ E)), IsDisc (List.range b) G → G.card ≤ M → (∀ v ∈ G, v.length ≤ 3) →
      ∃ f : E → Λ, (∀ v ∈ G, rename f v ∈ N) ∧
        ∀ f' : E → Λ, (∀ v ∈ G, rename f' v ∈ N) → ∀ v ∈ G, rename f' v = rename f v

/-- Predicate for compression statements used in `Seed.Cut.cutClaim`, `Seed.Division.divisionClaim`. -/
def DivisionClaim : Prop :=
  ∀ g : ℕ, ∃ Q : ℕ, ∀ (E : Type) (N : Finset (List (Port (ℕ ⊕ E)))), (∀ v ∈ N, v.length ≤ 3) →
    ∃ (Λ : Type) (Ps : Finset (Net (ℕ ⊕ E × Λ))), Ps.card ≤ (N.card + 2) ^ Q ∧
      (∀ p ∈ Ps, p ≠ 0 ∧ p.card ≤ Q ∧ Linked p ∧ ∀ v ∈ p, rename Prod.fst v ∈ N) ∧
      ∀ (ls : List ℕ) (G : Net (ℕ ⊕ E)), IsDisc ls G → (∀ v ∈ G, v ∈ N) →
        ∃ H₀ : Multiset (Net (ℕ ⊕ E × Λ)), g * (H₀.map fun p => (loose p).card).sum ≤ G.card + g * ls.length ∧
          ∀ H, ((∀ p ∈ H, p ∈ Ps) ∧ H.join.map (rename Prod.fst) = G ∧ Paired (outerVertex ls ::ₘ H.join)) ↔ H = H₀

/-- Predicate for compression statements used in `Seed.Cut.cutClaim`, `Seed.Draw.contract`. -/
def ContractClaim : Prop :=
  ∀ (E : Type) (p : Net (ℕ ⊕ E)), ∃ v : List (Port (ℕ ⊕ E)), (v : Multiset _) = loose p ∧
    ∀ (ls : List ℕ) (G : Net (ℕ ⊕ E)), ls ≠ [] → p ≠ 0 → Linked p → IsDisc ls (p + G) → IsDisc ls (v ::ₘ G)

/-- Predicate for compression statements used in `Seed.Round.core`, `Seed.Cut.cutClaim`. -/
def CutClaim : Prop :=
  ∀ g : ℕ, ∃ Q : ℕ, ∀ (P : CountedTileSet) (b M m : ℕ) (Z : Finset Counter), 1 ≤ b → (∀ x, P.Good (legWords b x) M) →
    (∀ t, (P.ports t).length ≤ 3) → (∀ t, P.count t ∈ Z) → 3 * Fintype.card P.Tile + 2 ≤ m →
    ∃ (S : Box ℕ) (parts : S.Tile → Multiset Counter) (F : S.Tile → List ℕ → ℕ),
      S.Good (List.range b) (Q * M) ∧ S.Tight id b ∧ Fintype.card S.Tile ≤ (M + b + Z.card + 1) ^ Q ∧
      (∀ s, parts s ≠ 0 ∧ (parts s).card ≤ Q ∧ (∀ c ∈ parts s, c ∈ Z) ∧ 1 ≤ (S.ports s).length ∧
        IsPatch m Q (S.ports s).length (F s)) ∧
      (∀ G ∈ S.diagrams (List.range b),
        g * (G.map fun s => (S.ports s).length).sum ≤ (G.map fun s => (parts s).card).sum + g * b) ∧
      ∀ x, P.total (legWords b x) (fun t => mono (P.count t)) =
        S.contraction m (fun s ys => F s ys • mono (parts s).sum) b x

/-- Predicate for compression statements used in `Seed.Draw.draw`, `Seed.Round.core`. -/
def DrawClaim : Prop :=
  ∀ (S : Box ℕ) (b M m m' K : ℕ) (Tag : Type) [Fintype Tag] (shape : Tag → S.Tile) (count : Tag → Counter)
    (k : Tag → ℕ) (N : Tag → List ℕ → ℕ), 1 ≤ b → 2 ≤ m → m ≤ m' → S.Good (List.range b) M → S.Tight id b →
    (∀ τ, k τ ≤ K ∧ Plane m' (k τ) (S.ports (shape τ)).length (N τ)) →
    ∃ (P : Box (ℕ × ℕ)) (c : P.Tile → Counter), (∀ x, P.Good (legWords b x) (K * M)) ∧ P.Tight Prod.fst b ∧
      Fintype.card P.Tile ≤ Fintype.card Tag * K * m' ^ 3 ∧
      (∀ t, (P.ports t).length ≤ 3 ∧ (c t = 0 ∨ ∃ τ, c t = count τ)) ∧
      (∀ x, ∀ R ∈ P.diagrams (legWords b x), ∃ G : Multiset Tag, G.map shape ∈ S.diagrams (List.range b) ∧
        (R.map c).sum = (G.map count).sum ∧ R.card ≤ (G.map k).sum) ∧
      ∀ x, P.total (legWords b x) (fun t => mono (c t)) =
        S.contraction m (fun s ys => ∑ τ, if shape τ = s then N τ ys • mono (count τ) else 0) b x

/-- Predicate for compression statements used in `Seed.Round.compress`, `Seed.Round.claim_of`. -/
def RoundClaim : Prop :=
  ∃ C : ℕ, ∀ g : ℕ, ∃ K : ℕ, ∀ (h w r n V : ℕ) (P : CountedTileSet), 1 ≤ h → K ≤ r → r ^ 3 ≤ n → n ≤ 2 ^ r →
    C * numLegs h w ≤ V → K ≤ V → V ≤ 2 ^ r → P.Fits (numLegs h w) r n → P.Size h w (g * V) →
    ∃ P' : CountedTileSet, P'.Fits (numLegs h w) (r + K) (C * n) ∧ P'.Size h w V ∧
      ∀ x, Agree (2⁻¹ ^ n) (P'.value h w x) (P.value h w x)

end GaussianFoundations.Seed
