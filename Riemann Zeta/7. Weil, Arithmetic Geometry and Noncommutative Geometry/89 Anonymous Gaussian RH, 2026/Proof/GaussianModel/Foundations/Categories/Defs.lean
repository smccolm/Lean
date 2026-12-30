-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Statement.MainTheorems
import GaussianModel.Foundations.CategoriesAndStructures.Codes
import GaussianModel.Foundations.RiemannRoch.Stage.RobustPositions
import GaussianModel.Foundations.Classes.PartialEmbeddings
import GaussianModel.Foundations.Sheaves.Main

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Filter Topology Statement Bridge
open scoped NNReal
variable {Z : Flow}

section
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]

variable (C L) in
/-- Structure for categories with fields including `perm_φ`, `bdl`, `ht_eq`, `near_iff`. See `Cat.Solved.kernels`. -/
structure Completion extends Bridge.Cocone (factor C) L where
  perm_φ {κ : Type} [Finite κ] (g : Equiv.Perm Site) (l h) (X : SumSubobject _ κ) : perm g (φ l h X) = φ (l.map (Prod.map g id))
    (h.map (g.injective.prodMap Function.injective_id)) (push (eqToHom (word_map (U := factor C) (g := Prod.map g id) (fun _ => rfl) l)) X)
  bdl {κ : Type} [Finite κ] (l h) (X : SumSubobject _ κ) : Bdl (φ l h X)
  ht_eq {κ : Type} [Finite κ] (l h) {X : SumSubobject _ κ} : Sat X ⊤ → ht (φ l h X) = -dgr X
  near_iff {κ : Type} [Finite κ] (l h) {X' X : SumSubobject _ κ} {Q : C} (a m) : Sat X' ⊤ → Sat X ⊤ → IsQuot X' X Q →
    (SlopesNear (fun _ => 0) (φ l h X') (φ l h X) a m ↔ Bridge.Near Q a m)
  dense {κ : Type} [Finite κ] {Y : L.Sub κ} : Bdl Y → ∀ ε > 0, ∃ l X, toCocone.Has l X ∧ dist X Y < ε ∧ ht X < ht Y + ε

/-- Construction for categories used in `Cat.Completion.on_chart`, `Cat.Completion.ht_chart`. -/
def Completion.chart (K : Completion C L) (s : Site) {W : C} (h : Spectator W) : Chart L W := (K.φ [(s, ⟨W, h⟩)] (by simp)).pull (ρ_ W).inv

/-- Predicate for categories used in `Cat.Completion.exists_thin`, `Cat.Completion.exists_thin_sec`. -/
def Completion.Saturated (K : Completion C L) : Prop :=
  ∀ ⦃κ : Type⦄ [Finite κ] ⦃Y : L.Sub κ⦄, Neutral Y → ∀ ε > 0, ∃ l X, K.Has l X ∧ Neutral X ∧ dist X Y < ε

/-- Construction for categories used in `Cat.Family.Low.exists_limit`, `Cat.LimitsAreLinear`. -/
abbrev Completion.family {F : Family Z} (K : Completion F.C L) (s : Site) (h : Spectator F.W) : RiemannRochFamily.Family Z :=
  ⟨L, fun z => K.chart s h (auxiliaryTransform (F.A z))⟩

/-- Structure for categories with fields including `spec`, `site`, `ξ`, `L'`. See `Cat.Solved.kernels`. -/
structure Solved (F : Family Z) (K : Completion F.C L) where
  spec : Spectator F.W
  /-- Field of `Solved` used by `Cat.Solved.kernels`. -/
  site : Site
  /-- Field of `Solved` used by `Cat.Solved.kernels`, `Cat.Solved.exists_sums`. -/
  ξ : ℕ → ℝ
  /-- Field of `Solved` used by `Cat.Solved.kernels`, `Cat.Solved.exists_sums`. -/
  L' : Lin
  [world : World L']
  /-- Field of `Solved` used by `Cat.Solved.kernels`, `Cat.Solved.exists_sums`. -/
  Λ : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L'
  /-- Field of `Solved` used by `Cat.Solved.kernels`, `Cat.Solved.exists_sums`. -/
  A : Z → L'.Sub Unit
  to_A (z) : Λ.To (fun n => K.chart site spec (auxiliaryTransform (F.A (z * Z.real (ξ n))))) (A z)
  /-- Field of `Solved` used by `Cat.Solved.kernels`, `Cat.Solved.exists_sums`. -/
  σ : Sections Λ.constants A
  off : site ∉ σ.sites
  thin : ∃ t : ℕ → List (Site × {W : F.C // Spectator W}), ∀ {κ : Type} [Finite κ] (k) {G : L'.Sheaf κ}, σ.Dom G →
    ∃ X, Λ.To X (σ.Γ k G) ∧ ∀ n, Neutral (X n) ∧ ∃ l, K.Has l (X n) ∧ ∀ a ∈ l, a.1 ∈ σ.sites → a ∈ t n

attribute [instance] Solved.world

/-- Structure for categories with fields `continuous`, `mass_pos`, `balanced`, `ht_le`. See `Cat.IsModelBumpKernel.toIsProfile`. -/
structure IsModelBumpKernel {C : Constants L} {A : Z → L.Sub Unit} (σ : Sections C A) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) (ψ : Z → ℝ) : Prop
    extends IsProfile ψ where
  continuous : Continuous ψ
  mass_pos : 0 < ∫ z, ψ z
  balanced : ∫ z, Z.exp z * ψ z = ∫ z, ψ z
  ht_le : ∃ c, ∀ h > 0, ∀ (u : Z) (k : ℕ), ∀ w ∈ Set.Icc (0 : ℝ) k, let Y := K k (fun z => h * ψ (z * u⁻¹)) ⊓ σ.T k w
    Bdl Y ∧ ht Y ≤ h * Z.exp u * ((∫ z, ψ z) * w + c * h)

/-- Structure for categories with fields including `K`, `algebraic`, `comap_widen`, `rk_eq`. See `Cat.Solved.kernels`. -/
structure ModelKernelFamily (π : Primes Z) {C : Constants L} {A : Z → L.Sub Unit} (σ : Sections C A) where
  /-- Field of `ModelKernelFamily` used by `Cat.Frames.separable_kernels`, `Cat.Frames.HasKernels.exists_tendsto`. -/
  K (k : ℕ) (ψ : Z → ℝ) : L.Sub (Fin k)
  algebraic {ψ} (k) : IsProfile ψ → C.algebraic A (K k ψ) ∧ On σ.sites (K k ψ)
  comap_widen {ψ j k} (h : j ≤ k) : IsProfile ψ → (K k ψ).comap (.widen h) = K j ψ
  rk_eq {ψ} {k : ℕ} {w : ℝ} : IsProfile ψ → 0 ≤ w → w ≤ k → rk (K k ψ ⊓ σ.T k w) = max (w - ∫ z, ψ z) 0
  sup {ψ ψ'} (k) : IsProfile ψ → IsProfile ψ' → K k (ψ ⊔ ψ') = K k ψ ⊓ K k ψ'
  translate (u : Z) : ∃ tr : PartialRankEmbedding (C.algebraic A) L, (∀ {κ : Type} [Finite κ] (X : L.Sub κ), C X → tr X = X) ∧
    (∀ g z, tr (perm g (A z)) = perm g (A (z * u))) ∧ ∀ k ψ, IsProfile ψ → tr (K k ψ) = K k fun z => ψ (z * u⁻¹)
  exists_bump : ∀ V ∈ 𝓝 (1 : Z), ∃ ψ, IsModelBumpKernel σ K ψ ∧ tsupport ψ ⊆ V
  weil {ψ} : IsModelBumpKernel σ K ψ → π.Weil ψ

end

section
variable {S D : Type} [SmallCategory S] [MonoidalCategory S] [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D]
  [Statement.Rules D] (ι : S ⥤ D) [ι.Monoidal] {U V V' W : S} {κ ν : Type} [Finite κ] [Finite ν]

/-- `push (Functor.LaxMonoidal.μ ι V V') (Bridge.tensor X Y)`, as used in `Cat.Frames.subobjectTensor_sim`, `Cat.Frames.ten_sim_sim`. -/
def subobjectTensor (X : SumSubobject (ι.obj V) κ) (Y : SumSubobject (ι.obj V') ν) : SumSubobject (ι.obj (V ⊗ V')) (κ × ν) := push (Functor.LaxMonoidal.μ ι V V') (Bridge.tensor X Y)

/-- Construction for categories used in `Cat.Sorts.sim_id`, `Cat.Frames.sim_fibre`. -/
def sim (m : κ → (U ⟶ V)) : SumSubobject (ι.obj V) κ := im fun i => ι.map (m i)

/-- Structure for categories with fields including `T`, `increasing`, `rank_T`, `Reg`. See `Cat.Regular.regAt`. -/
structure OnSums (A : Z → Subobject (ι.obj W)) where
  /-- Field of `OnSums` used by `Cat.Sorts.Good.out`, `Cat.Sorts.Good.iso`. -/
  T : ℝ≥0 ⥤ S
  increasing {w w'} (h : w ⟶ w') : Mono (ι.map (T.map h))
  rank_T (w) : rank (ι.obj (T.obj w)) = w
  /-- Field of `OnSums` used by `Cat.Sorts.RegAt.out`, `Cat.Sorts.RegAt.preimg`. -/
  Reg (V : S) : Class (lin (ι.obj V))
  spec : Spectator (ι.obj W)
  reg_code (z) : Reg W (auxiliaryTransform (A z))
  reg_sim {κ : Type} [Finite κ] {U V} (m : κ → (U ⟶ V)) : Spectator (ι.obj V) → Reg V (sim ι m)
  reg_closed {κ : Type} [Finite κ] {V} {X : SumSubobject (ι.obj V) κ} : Spectator (ι.obj V) →
    (∀ ε > 0, ∃ (Q : S) (Y : SumSubobject _ (κ × Unit)), Spectator (ι.obj Q) ∧ Reg (V ⊗ Q) Y ∧ rnk (Y ⊔ subobjectTensor ι X ⊤) - rnk (Y ⊓ subobjectTensor ι X ⊤) < ε) → Reg V X
  reg_step {κ : Type} [Finite κ] {V E E' a} {Y' X Y : SumSubobject (ι.obj V) κ} : Spectator (ι.obj V) → Reg V Y' → Reg V Y → Sat Y' ⊤ → Sat X ⊤ → Sat Y ⊤ →
    IsQuot Y' X E → IsQuot X Y E' → (∀ᵐ s ∂Statement.slopes E, a ≤ s) → (∀ᵐ s ∂Statement.slopes E', s < a) → Reg V X
  regular_tensor {κ ν : Type} [Finite κ] [Finite ν] {U V V'} {X : SumSubobject (ι.obj V) κ} (m : ν → (U ⟶ V')) : Spectator (ι.obj V) → Spectator (ι.obj V') →
    (Reg (V ⊗ V') (subobjectTensor ι X (sim ι m)) ↔ Reg V X ∨ rnk (sim ι m) = 0)
  reg_iso {κ : Type} [Finite κ] {V V'} {X : SumSubobject (ι.obj V) κ} (e : V ≅ V') : Spectator (ι.obj V) → Reg V X → Reg V' (push (ι.map e.hom) X)
  /-- Field of `OnSums` used by `Cat.Sorts.Holds`. -/
  Γ (w : ℝ≥0) {V : S} {κ : Type} [Finite κ] (F : SumSubobject (ι.obj V) κ) (X : SumSubobject (ι.obj (T.obj w ⊗ V)) κ) : Prop
  exists_Γ {κ ν : Type} [Finite κ] [Finite ν] {V} {Y : SumSubobject (ι.obj V) κ} (f : Mat κ ν) : Spectator (ι.obj V) → Reg V Y → Sat Y ⊤ →
    ∃ Q, Spectator (ι.obj Q) ∧ ∀ w, ∃ X, Γ w (subobjectTensor ι (Y.map f) (⊤ : SumSubobject (ι.obj Q) Unit)) X
  strict {κ : Type} [Finite κ] {w V X} {F : SumSubobject (ι.obj V) κ} : Γ w F X → ∃ (U : S) (m : κ → (U ⟶ _)), sim ι m = X
  mono {κ : Type} [Finite κ] {w V X Y} {F G : SumSubobject (ι.obj V) κ} : Γ w F X → Γ w G Y → F ≤ G → X ≤ Y
  inf {κ : Type} [Finite κ] {w V X Y} {F G : SumSubobject (ι.obj V) κ} : Γ w F X → Γ w G Y → Γ w (F ⊓ G) (X ⊓ Y)
  comap {κ ν : Type} [Finite κ] [Finite ν] {w V X} {F : SumSubobject (ι.obj V) κ} (f : Mat ν κ) : Γ w F X → Γ w (F.comap f) (X.comap f)
  map {κ ν : Type} [Finite κ] [Finite ν] {w V X} {F : SumSubobject (ι.obj V) κ} (f : Mat κ ν) : Γ w F X → F ⊓ .ker f = ⊥ → Γ w (F.map f) (X.map f)
  product {κ ν : Type} [Finite κ] [Finite ν] {w U V V' X} {F : SumSubobject (ι.obj V) κ} (m : ν → (U ⟶ V')) : Spectator (ι.obj V') → Γ w F X →
    Γ w (subobjectTensor ι F (sim ι m)) (push (ι.map (α_ _ V V').hom) (subobjectTensor ι X (sim ι m)))
  iso {κ : Type} [Finite κ] {w V V' X} {F : SumSubobject (ι.obj V) κ} (e : V ≅ V') : Γ w F X → Γ w (push (ι.map e.hom) F) (push (ι.map (_ ◁ e.hom)) X)
  constant : ∀ {κ : Type} [Finite κ] {U V} (w) (m : κ → (U ⟶ V)), Spectator (ι.obj V) → Γ w (sim ι m) (sim ι fun i => T.obj w ◁ m i)
  width {κ : Type} [Finite κ] {w w' V X} {F : SumSubobject (ι.obj V) κ} (h : w ⟶ w') : Γ w' F X →
    ∃ Y, Γ w F Y ∧ push (ι.map (T.map h ▷ V)) Y = X ⊓ push (ι.map (T.map h ▷ V)) ⊤
  riemann_roch {κ : Type} [Finite κ] {w V X E} {F : SumSubobject (ι.obj V) κ} : Γ w F X → IsQuot ⊥ F E → rnk X = h₀ E w
  generation {κ ν : Type} [Finite κ] [Finite ν] {w w' V X E} {F : SumSubobject (ι.obj V) κ} (f : Mat κ ν) (h : w ⟶ w') : Γ w' F X → IsQuot ⊥ F E →
    ((w' : ℝ) - w) * rnk (F.map f) - (rnk (X.map f) - rnk (X.map f ⊓ push (ι.map (T.map h ▷ V)) ⊤)) ∈ Set.Icc 0 (h₁ E w)
  exactness {κ ν : Type} [Finite κ] [Finite ν] {w V X Y E} {F : SumSubobject (ι.obj V) κ} {f : Mat κ ν} : Γ w F X → Γ w (F.map f) Y →
    IsQuot ⊥ (F ⊓ .ker f) E → rnk Y - rnk (Y ⊓ X.map f) ≤ h₁ E w

end

/-- Predicate for categories used in `Cat.familiesHaveLimits`. -/
def FamiliesHaveLimits : Prop := ∀ (Z : Flow) (F : Family Z) (ξ) (Λ : LimitCategory (fun _ => F.C) ξ), (∀ z, IsSubbundle (F.A z)) →
  (∃ c, ∀ z, Statement.height (F.A z) ≤ c * Z.exp z) →
    ∀ z, ∃ A : Subobject (Λ.strict.obj F.copies), IsSubbundle A ∧ Λ.HasSubobjectLimit (fun n => F.A (z * Z.real (ξ n))) A

/-- Predicate for categories used in `Cat.limitsAreSaturated`. -/
def LimitsAreSaturated : Prop := ∀ (Z : Flow) (F : Family Z) (G : F.RescaledLimit) (L : Lin) [World L] (K : Completion G.family.C L), K.Saturated

/-- Predicate for categories used in `Cat.rescaledLimitExists_of_limitsExist`. -/
def RescaledLimitExists : Prop := ∀ (Z : Flow) (π : AnyPrimes Z) (F : Family Z) (τ : Twists F.C π.P), F.IsAnyCode π τ →
  ∃ G : F.RescaledLimit, ∀ (L : Lin) [World L] (K : Completion G.family.C L) (s h), (K.family s h).HasRobustPositions

/-- Predicate for categories used in `Cat.limitsAreCodes`, `Cat.limitsAreLinear`. -/
def CompletionsExist : Prop := ∀ (C P : Type) [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C]
  (τ : Twists C P), ∃ (L : Lin) (_ : World L) (K : Completion C L) (δ : PrimeDivisors L P), ∀ l h, Realizes τ δ (K.φ l h)

/-- Predicate for categories used in `Cat.completionsAreSolved`. -/
def CompletionsAreSolved : Prop := ∀ (Z : Flow) (F : Family Z) (L : Lin) [World L] (K : Completion F.C L) (s h), K.Saturated →
  (K.family s h).Linear → (K.family s h).HasRobustPositions → Nonempty (Solved F K)

/-- Predicate for categories used in `Cat.codesAreAny`. -/
def CodesAreAny : Prop := ∀ (Z : Flow) (π : Primes Z) (F : Family Z) (τ : Twists F.C π.P), IsCode π τ F.A → ∃ π' τ', F.IsAnyCode π' τ'

/-- Predicate for categories used in `Cat.limitsAreLinear`. -/
def LimitsAreLinear : Prop := ∀ (Z : Flow) (π : AnyPrimes Z) (F : Family Z) (τ : Twists F.C π.P) (G : F.RescaledLimit), F.IsAnyCode π τ →
  ∃ (L : Lin) (_ : World L) (K : Completion G.family.C L) (s : Site) (h : _), (K.family s h).Linear

/-- Predicate for categories used in `Cat.limitsHaveTestObjects_holds`. -/
def LimitsHaveTestObjects : Prop := ∀ (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (F : Family Z) (τ : Twists F.C π.P) (G : F.RescaledLimit),
  Z.Lie → π.Independent → IsCode π τ F.A → IsLipschitz π τ F.A → IsFaithful F.A →
    ∃ (L : Lin) (_ : World L) (K : Completion G.family.C L) (s : Site) (h : _),
      (K.family s h).Linear ∧ ∀ R : Solved G.family K, Nonempty (ModelKernelFamily π R.σ)

/-- Predicate for categories used in `Cat.solvedGivesSums`. -/
def SolvedGivesSums : Prop := ∀ (Z : Flow) (F : Family Z) (L : Lin) [World L] (K : Completion F.C L) (R : Solved F K) (H : F.RescaledLimit),
  K.Saturated → H.ξ = R.ξ → Nonempty (OnSums H.Λ.strict H.A)

/-- Predicate for categories used in `Cat.solvedGivesKernels`. -/
def SolvedGivesKernels : Prop := ∀ (Z : Flow) (π : Primes Z) (F : Family Z) (L : Lin) [World L] (K : Completion F.C L) (R : Solved F K)
  (H : F.RescaledLimit), K.Saturated → H.ξ = R.ξ → ModelKernelFamily π R.σ → ∃ (σ : OnSums H.Λ.strict H.A) (κ : Kernels H.Λ.strict H.A σ.T),
    (∀ V ∈ 𝓝 (1 : Z), ∃ ψ, κ.IsBump ψ ∧ tsupport ψ ⊆ V) ∧ ∀ ψ, κ.IsBump ψ → π.Weil ψ

end GaussianFoundations.Cat
