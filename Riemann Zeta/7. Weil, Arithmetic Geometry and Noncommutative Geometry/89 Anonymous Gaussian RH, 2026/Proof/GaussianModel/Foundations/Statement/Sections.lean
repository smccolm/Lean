-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Statement.LimitCategory
import GaussianModel.Foundations.Graphs.Boxes.Profile
import GaussianModel.Foundations.Defs.Code

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Filter Topology Statement
open scoped NNReal
variable {S D : Type} [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] [SmallCategory D] [Abelian D] [MonoidalCategory D]
  [Numbers D] (ι : S ⥤ D) [ι.Monoidal] {W : S} {Z : Flow} (A : Z → Subobject (ι.obj W))

section
variable {U V : S}

/-- `∃ (G : S) (g : G ⟶ U), subobjectImage (ι.map g) ⊤ = Y`, as used in `Cat.Sorts.strict_img`, `Cat.Sorts.strict_inf`. -/
def IsStrict (Y : Subobject (ι.obj U)) : Prop := ∃ (G : S) (g : G ⟶ U), subobjectImage (ι.map g) ⊤ = Y

/-- Predicate for sections used in `Cat.Sorts.RegAt.img`, `Cat.Sorts.strictMap`. -/
def IsStrictMap (f : ι.obj U ⟶ ι.obj V) : Prop := ∃ (G : S) (p : G ⟶ U) (q : G ⟶ V), Epi (ι.map p) ∧ ι.map p ≫ f = ι.map q

/-- `imageSubobject (Y.arrow ▷ ι.obj V ≫ μ ι U V)`, as used in `Cat.tensorSubobject_top`, `Cat.tensorSubobject_bot`. -/
def tensorSubobject (Y : Subobject (ι.obj U)) (V : S) : Subobject (ι.obj (U ⊗ V)) := imageSubobject (Y.arrow ▷ ι.obj V ≫ μ ι U V)

/-- `δ ι T U ≫ ι.obj T ◁ f ≫ μ ι T V`, as used in `Cat.whisker_map`, `Cat.Sorts.whisker_comp`. -/
def whisker (T : S) (f : ι.obj U ⟶ ι.obj V) : ι.obj (T ⊗ U) ⟶ ι.obj (T ⊗ V) := δ ι T U ≫ ι.obj T ◁ f ≫ μ ι T V

end

/-- Conditions for sections with fields `subbundles`, `between`, `above`, `below`. -/
structure IsStep {E : D} (Y' Y : Subobject E) (a : ℝ) (X : Subobject E) : Prop where
  subbundles : IsSubbundle Y' ∧ IsSubbundle X ∧ IsSubbundle Y
  between : Y' ≤ X ∧ X ≤ Y
  above : ∀ᵐ s ∂Statement.slopes (modulo X Y'), a ≤ s
  below : ∀ᵐ s ∂Statement.slopes (modulo Y X), s < a

/-- Regular in the construction of sections. See `Cat.Regular.regAt`. -/
inductive Regular : ∀ {U : S}, Subobject (ι.obj U) → Prop
  | code (z) : Regular (A z)
  | strict {U} {Y : Subobject (ι.obj U)} : IsStrict ι Y → Regular Y
  | inf {U} {X Y : Subobject (ι.obj U)} : Regular X → Regular Y → Regular (X ⊓ Y)
  | cyl {U} {Y : Subobject (ι.obj U)} (V) : Regular Y → Regular (tensorSubobject ι Y V)
  | img {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Regular Y → Regular (subobjectImage f Y)
  | preimg {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Regular Y → Regular (preimg f Y)
  | limit {U} {Y : Subobject (ι.obj U)} (Q : ℕ → S) (X : ∀ n, Subobject (ι.obj (U ⊗ Q n))) : (∀ n, rank (ι.obj (Q n)) = 1) →
    (∀ n, Regular (X n)) → Tendsto (fun n => distance (X n) (tensorSubobject ι Y (Q n))) atTop (𝓝 0) → Regular Y
  | step {U a} {Y' Y X : Subobject (ι.obj U)} : Regular Y' → Regular Y → IsStep Y' Y a X → Regular X

/-- Predicate for sections in terms of `Statement.Numbers`, `Flow`. -/
def IsSheaf {V : S} (F : Subobject (ι.obj V)) : Prop :=
  ∃ (U : S) (f : ι.obj U ⟶ ι.obj V) (Y : _), IsStrictMap ι f ∧ Regular ι A Y ∧ IsSubbundle Y ∧ subobjectImage f Y = F

/-- Structure for sections with fields including `T`, `increasing`, `rank_T`, `Γ`. See `Cat.TheoremB`. -/
structure SectionSpaces where
  /-- Field of `SectionSpaces` used by `Cat.TheoremB`. -/
  T : ℝ≥0 ⥤ S
  increasing {w w'} (h : w ⟶ w') : Mono (ι.map (T.map h))
  rank_T (w) : rank (ι.obj (T.obj w)) = w
  /-- Field of `SectionSpaces` with values in `Prop`. -/
  Γ (w : ℝ≥0) {U : S} (F : Subobject (ι.obj U)) (X : Subobject (ι.obj (T.obj w ⊗ U))) : Prop
  exists_Γ {U} {F : Subobject (ι.obj U)} : IsSheaf ι A F → ∃ Q, rank (ι.obj Q) = 1 ∧ ∀ w, ∃ X, Γ w (tensorSubobject ι F Q) X ∧
    let X₁ := subobjectImage (ι.map (α_ _ _ Q).hom) (tensorSubobject ι X Q)
    subobjectImage (ι.map (T.obj w ◁ ((α_ U Q Q).hom ≫ U ◁ (β_ Q Q).hom ≫ (α_ U Q Q).inv))) X₁ = X₁
  strict {w U F X} : Γ w (U := U) F X → IsStrict ι X
  mono {w U F G X Y} : Γ w (U := U) F X → Γ w G Y → F ≤ G → X ≤ Y
  inf {w U F G X Y} : Γ w (U := U) F X → Γ w G Y → Γ w (F ⊓ G) (X ⊓ Y)
  preimage {w U V F X} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Γ w F X → Γ w (preimg f F) (preimg (whisker ι _ f) X)
  product {w U F X} (V) : Γ w (U := U) F X → Γ w (tensorSubobject ι F V) (subobjectImage (ι.map (α_ _ U V).hom) (tensorSubobject ι X V))
  constant : ∀ {U} {Y : Subobject (ι.obj U)} (w), IsStrict ι Y → Γ w Y (subobjectImage (ι.map (β_ U _).hom) (tensorSubobject ι Y (T.obj w)))
  width {w w' U F X} (h : w ⟶ w') : Γ w' F X → Γ w F (preimg (ι.map (T.map h ▷ U)) X)
  riemann_roch {w U F X} : Γ w (U := U) F X → rank (X : D) = h₀ (F : D) w
  generation {w w' U V F X} {f : ι.obj U ⟶ ι.obj V} (h : w ⟶ w') : IsStrictMap ι f → Γ w' F X →
    ((w' : ℝ) - w) * rank (subobjectImage f F : D) - rank (modulo (subobjectImage (whisker ι _ f) X) (subobjectImage (ι.map (T.map h ▷ V)) ⊤)) ∈ Set.Icc 0 (h₁ (F : D) w)
  exactness {w U V F X Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Γ w F X → Γ w (subobjectImage f F) Y →
    rank (modulo Y (subobjectImage (whisker ι _ f) X)) ≤ h₁ ((F ⊓ preimg f ⊥ : Subobject _) : D) w

/-- Expression in the construction of sections. See `Cat.Frames.IsExpr.back`. -/
inductive Expression : ∀ {U : S}, (Z → Subobject (ι.obj U)) → Prop
  | code (z) : Expression fun u => A (z * u)
  | strict {U} {Y : Subobject (ι.obj U)} : IsStrict ι Y → Expression fun _ => Y
  | inf {U} {X Y : Z → Subobject (ι.obj U)} : Expression X → Expression Y → Expression fun u => X u ⊓ Y u
  | cyl {U} {Y : Z → Subobject (ι.obj U)} (V) : Expression Y → Expression fun u => tensorSubobject ι (Y u) V
  | img {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Expression Y → Expression fun u => subobjectImage f (Y u)
  | preimg {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Expression Y → Expression fun u => preimg f (Y u)

/-- Structure for sections with fields including `K`, `cauchy`, `algebraic`, `rank_K`. See `Cat.Kernels.IsBump.toIsProfile`. -/
structure Kernels (T : ℝ≥0 ⥤ S) where
  /-- Field of `Kernels` used by `Cat.Frames.HasKernels.exists_tendsto`. -/
  K (ψ : Z → ℝ) (w : ℝ≥0) (n : ℕ) : Subobject (ι.obj (T.obj w))
  cauchy {ψ} (w) : IsProfile ψ → Tendsto (fun n : ℕ × ℕ => distance (K ψ w n.1) (K ψ w n.2)) atTop (𝓝 0)
  algebraic {ψ} (w) : IsProfile ψ → ∀ ε > 0, ∃ Q X, rank (ι.obj Q) = 1 ∧ Expression ι A X ∧
    ∀ u, ∀ᶠ n in atTop, distance (X u) (tensorSubobject ι (K (fun z => ψ (z * u⁻¹)) w n) Q) < ε
  rank_K {ψ} (w) : IsProfile ψ → Tendsto (fun n => rank (K ψ w n : D)) atTop (𝓝 (max (w - ∫ z, ψ z) 0))
  sup {ψ φ} (w) : IsProfile ψ → IsProfile φ → Tendsto (fun n => distance (K (ψ ⊔ φ) w n) (K ψ w n ⊓ K φ w n)) atTop (𝓝 0)
  width {ψ w w'} (h : w ⟶ w') : IsProfile ψ → Tendsto (fun n => distance (K ψ w n) (preimg (ι.map (T.map h)) (K ψ w' n))) atTop (𝓝 0)

variable {ι A} in
/-- Structure for sections with fields `continuous`, `mass_pos`, `balanced`, `height_le`. See `Cat.Kernels.IsBump.toIsProfile`. -/
structure Kernels.IsBump {T} (κ : Kernels ι A T) (ψ : Z → ℝ) : Prop extends IsProfile ψ where
  continuous : Continuous ψ
  mass_pos : 0 < ∫ z, ψ z
  balanced : ∫ z, Z.exp z * ψ z = ∫ z, ψ z
  height_le : ∃ c, ∀ h > 0, ∀ u w, ∃ Y, IsSubbundle Y ∧ Tendsto (fun n => distance (κ.K (fun z => h * ψ (z * u⁻¹)) w n) Y) atTop (𝓝 0) ∧
    Statement.height Y ≤ h * Z.exp u * ((∫ z, ψ z) * w + c * h)

end GaussianFoundations.Cat
