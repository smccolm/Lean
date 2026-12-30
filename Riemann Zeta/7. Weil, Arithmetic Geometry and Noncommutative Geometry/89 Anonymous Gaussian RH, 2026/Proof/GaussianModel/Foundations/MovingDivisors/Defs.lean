-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Curve.GenericPointExistence

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι α : Type} [Finite ι]

/-- Conditions for moving divisors with fields including `integrable`, `nonneg`, `cork`, `lenMod`. See `Sheaf.TendsTo.mul`. -/
structure Sheaf.TendsTo (I : ℕ → L.Sheaf Unit) (J : L.Place → ℝ) : Prop where
  integrable : Integrable J
  nonneg : 0 ≤ᵐ[volume] J
  cork : Tendsto (fun n => sheafCorank (I n)) atTop (𝓝 0)
  lenMod : Tendsto (fun n => lenMod J (I n)) atTop (𝓝 0)
  height : Tendsto (fun n => height (I n)) atTop (𝓝 (∫ v, J v))

/-- `∃ I, (∀ n, C.sheaves A (I n)) ∧ TendsTo I J`, as used in `Constants.Regular.nonneg`, `Constants.Regular.integrable`. -/
def Constants.Regular (C : Constants L) (A : α → L.Sub Unit) (J : L.Place → ℝ) : Prop := ∃ I, (∀ n, C.sheaves A (I n)) ∧ TendsTo I J

open Classical in
/-- Construction for moving divisors used in `Sections.van_zero`, `Sections.van_anti`. -/
def Sections.van {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) (k : ℕ) (J : L.Place → ℝ) : L.Sub (Fin k) :=
  if h : ∃ I, (∀ n, σ.Dom (I n)) ∧ TendsTo I J then limUnder atTop fun n => (σ.Γ k (h.choose n)).reindex (.prodPUnit _) else ⊤

/-- Conditions for moving divisors with fields including `zero`, `add`, `sup`, `inf`. See `Constants.regularLaws`. -/
structure Constants.RegularLaws (C : Constants L) (A : α → L.Sub Unit) : Prop where
  zero : C.Regular A 0
  add {J J'} : C.Regular A J → C.Regular A J' → C.Regular A (J + J')
  sup {J J'} : C.Regular A J → C.Regular A J' → C.Regular A (J ⊔ J')
  inf {J J'} : C.Regular A J → C.Regular A J' → C.Regular A (J ⊓ J')
  congr {J J'} : C.Regular A J → J =ᵐ[volume] J' → C.Regular A J'
  closed {J} : Integrable J → (∀ ε > 0, ∃ J', C.Regular A J' ∧ ∫ v, |J v - J' v| < ε) → C.Regular A J
  quantile {ι : Type} [Finite ι] {F : L.Sheaf ι} {t} : C.sheaves A F → sheafCorank F < t → C.Regular A (quantile F t)

/-- Conditions for moving divisors with fields including `tendsto`, `const`, `on`, `congr`. See `Sections.vanLaws`. -/
structure Sections.VanLaws {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) : Prop where
  tendsto {I J} : (∀ n, σ.Dom (I n)) → TendsTo I J → ∀ k, Tendsto (fun n => σ.Γ k (I n)) atTop (𝓝 ((σ.van k J).left Unit))
  const (k J) : C (σ.van k J)
  on (k J) : On σ.sites (σ.van k J)
  congr {J J'} : J =ᵐ[volume] J' → ∀ k, σ.van k J = σ.van k J'
  comap_widen {j k : ℕ} (h : j ≤ k) (J) : (σ.van k J).comap (.widen h) = σ.van j J
  rk_eq {J} : C.Regular A J → ∀ k : ℕ, rk (σ.van k J) = max (k - ∫ v, J v) 0
  rk_inf_T {J} {k : ℕ} {w : ℝ} : C.Regular A J → w ≤ k → rk (σ.van k J ⊓ σ.T k w) = max (w - ∫ v, J v) 0
  sup {J J'} : C.Regular A J → C.Regular A J' → ∀ k, σ.van k (J ⊔ J') = σ.van k J ⊓ σ.van k J'
  exc_le {J J'} : C.Regular A J → C.Regular A J' → ∀ k, exc (σ.van k J) (σ.van k J') ≤ ∫ v, max (J' v - J v) 0
  excess_le_lenMod {ι : Type} [Finite ι] {F : L.Sheaf ι} {J} : σ.Dom F → C.Regular A J → ∀ k, exc (σ.Γ k F) ((σ.van k J).left ι) ≤ lenMod J F
  lenMod_le {ι : Type} [Finite ι] {F : L.Sheaf ι} {J} : σ.Dom F → C.Regular A J →
    ∀ k : ℕ, lenMod J F ≤ exc (σ.Γ k F) ((σ.van k J).left ι) + H1 ⊥ F (k - ∫ v, J v)
  lenMod_le_T {ι : Type} [Finite ι] {F : L.Sheaf ι} {J} {k : ℕ} {w : ℝ} : σ.Dom F → C.Regular A J → 0 ≤ w → w ≤ k →
    lenMod J F ≤ exc (σ.Γ k F ⊓ (σ.T k w).left ι) ((σ.van k J).left ι) + H1 ⊥ F (w - ∫ v, J v)
  layer {ι : Type} [Finite ι] {B X : L.Sub ι} {J' J} : σ.Dom (sheaf B) → C X → On σ.sitesᶜ X → C.Regular A J' → C.Regular A J →
    J' ≤ᵐ[volume] J → ∀ k, exc (σ.Γ k (sheaf B) ⊓ (σ.van k J').left ι) ((σ.van k J).left ι ⊔ X.right (Fin k)) ≤
      lenMod (J - J') (sheaf B ⊔ sheaf X) - rk X * ∫ v, (J - J') v

/-- Conditions for moving divisors with fields including `mul`, `sup`, `inf`, `sorted`. See `Sections.vanLaws`. -/
class RegularDivisors (L : Lin) [World L] [Sheaves L] [Places L] : Prop where
  mul {I I' : ℕ → L.Sheaf Unit} {J J'} : TendsTo I J → TendsTo I' J' → (∀ n, Sheaf.Apart (I n) (I' n)) → TendsTo (fun n => I n * I' n) (J + J')
  sup {I I' : ℕ → L.Sheaf Unit} {J J'} : TendsTo I J → TendsTo I' J' → TendsTo (fun n => I n ⊔ I' n) (J ⊓ J')
  inf {I I' : ℕ → L.Sheaf Unit} {J J'} : TendsTo I J → TendsTo I' J' → TendsTo (fun n => I n ⊓ I' n) (J ⊔ J')
  sorted (t : ℝ) : ∃ k : ℕ → ℕ, ∀ (I : L.Sheaf Unit) (g : ℕ → Equiv.Perm Site), sheafCorank I < t → (∀ m, Separate (fun i => move (g i) I) m) →
    TendsTo (fun m => sorted (fun i => move (g i) I) m (k m)) (quantile I t)
  regularLaws {α : Type} (C : Constants L) {A : α → L.Sub Unit} : C.RegularLaws A
  vanLaws {α : Type} {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) : σ.VanLaws

alias Sheaf.TendsTo.mul := RegularDivisors.mul
alias Sheaf.TendsTo.sup := RegularDivisors.sup
alias Sheaf.TendsTo.inf := RegularDivisors.inf
alias Constants.regularLaws := RegularDivisors.regularLaws
alias Sections.vanLaws := RegularDivisors.vanLaws

namespace Curve
variable (c : Curve L Z)

/-- `c.C.Regular c.A J`, as used in `Curve.Div.good_of`, `Curve.Build.regular`. -/
abbrev Regular (J : L.Place → ℝ) : Prop := c.C.Regular c.A J

/-- Conditions for moving divisors with fields `copious`, `const`, `alg`. See `Curve.MovingIn.quantile`. -/
class IsSubfield (P : Class L) : Prop where
  copious : P.IsCopyClosedClass
  const : c.C.toClass ≤ P
  alg : P ≤ c.Alg

instance : c.IsSubfield c.Alg := ⟨⟨c.closed_alg, fun _ _ => c.alg_perm.2⟩, fun _ _ _ => c.alg_of_const, le_rfl⟩

/-- Predicate for moving divisors used in `Curve.MovingIn.quantile`, `Curve.MovingIn.exists_rk`. -/
def MovingIn (P : Class L) (F : c.Point → L.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (Y B : L.Sub κ), c.Reg Y ∧ Bdl Y ∧ P B ∧ ∀ᶠ y in c.generic, F y = (sheaf (Y ⊓ y B)).map f

/-- Predicate for moving divisors used in `Curve.MovingIn.quantile`, `Curve.MovingDivIn.coe_of`. -/
def MovingDivIn (P : Class L) (J : c.Point → L.Place → ℝ) : Prop :=
  ∃ I : ℕ → c.Point → L.Sheaf Unit, (∀ n, c.MovingIn P (I n)) ∧ ∀ᶠ y in c.generic, TendsTo (I · y) (J y)

/-- `c.MovingIn c.Alg F`, as used in `Graphs.Isolated.moving_meet`. -/
abbrev Moving (F : c.Point → L.Sheaf ι) : Prop := c.MovingIn c.Alg F
/-- `c.MovingDivIn c.Alg J`, as used in `Curve.Div.coe_of`, `Graphs.Isolated.movingDiv_graph`. -/
abbrev MovingDiv (J : c.Point → L.Place → ℝ) : Prop := c.MovingDivIn c.Alg J

/-- Structure for moving divisors with fields `Div`, `order`, `K`, `tr`. See `Curve.Point.Fine.toNormal`. -/
class Divisors where
  /-- Field of `Divisors` used by `Curve.Div`. -/
  Div : Type
  /-- Field of `Divisors` with values in `Lattice Div`. -/
  [lattice : Lattice Div]
  /-- Field of `Divisors` with values in `AddCommMonoid Div`. -/
  [monoid : AddCommMonoid Div]
  /-- Field of `Divisors` with values in `MetricSpace Div`. -/
  [metric : MetricSpace Div]
  [complete : CompleteSpace Div]
  /-- Field of `Divisors` used by `Curve.Div.order`. -/
  order : Div → c.Point → L.Place → ℝ
  /-- Field of `Divisors` used by `Curve.Div.K`. -/
  K : Div → ∀ k, L.Sub (Fin k)
  /-- Field of `Divisors` used by `Curve.Div.tr`. -/
  tr : Div → Z → Div

/-- `Divisors.Div c`, as used in `Curve.MovingIn.exists_lenMod`, `Curve.N_tr`. -/
def Div [c.Divisors] : Type := Divisors.Div c

namespace Div
variable {c} [c.Divisors]

instance : Lattice c.Div := Divisors.lattice
instance instAddCommMonoid : AddCommMonoid c.Div := Divisors.monoid
instance instMetricSpace : MetricSpace c.Div := Divisors.metric
instance instCompleteSpace : CompleteSpace c.Div := Divisors.complete

/-- `Divisors.order D`, as used in `Curve.MovingDivIn.coe_of`, `Curve.MovingIn.exists_lenMod`. -/
@[coe] def order (D : c.Div) : c.Point → L.Place → ℝ := Divisors.order D
instance : CoeFun c.Div fun _ => c.Point → L.Place → ℝ := ⟨order⟩

/-- `Divisors.K D k`, as used in `Curve.Div.rk_K`, `Curve.Div.on_K`. -/
def K (D : c.Div) (k : ℕ) : L.Sub (Fin k) := Divisors.K D k

/-- `Divisors.tr D u`, as used in `Curve.Div.tr_tr`, `Curve.Div.tr_one`. -/
def tr (D : c.Div) (u : Z) : c.Div := Divisors.tr D u

/-- `dist D 0`, as used in `Curve.Div.mass_eq`, `Curve.Div.mass_tr`. -/
def mass (D : c.Div) : ℝ := dist D 0

/-- Conditions for moving divisors with fields `dom`, `apply_K`. See `Curve.Div.good_tr`. -/
structure Good (D : c.Div) (y : c.Point) : Prop where
  dom (k) : y.Dom (D.K k)
  apply_K (k) : y (D.K k) = c.σ.van k (D y)

open Classical in
/-- Construction for moving divisors used in `Curve.MovingDivIn.coe_of`, `Curve.Div.of_eq`. -/
def of (J : c.Point → L.Place → ℝ) : c.Div := if h : ∃ D : c.Div, ∀ᶠ y in c.generic, D y =ᵐ[volume] J y then h.choose else 0

/-- Construction for moving divisors used in `Curve.Div.part_eq`, `Curve.Div.part_le`. -/
def part (D : c.Div) (S : Set Z) : c.Div := of fun y => (y.Ω S).indicator (D y)

/-- `∀ᶠ y in c.generic, ∀ᵐ v, v ∉ y.Ω S → D y v = D' y v`, as used in `Curve.Div.EqOff.tr`, `Curve.Div.EqOff.rfl`. -/
def EqOff (D D' : c.Div) (S : Set Z) : Prop := ∀ᶠ y in c.generic, ∀ᵐ v, v ∉ y.Ω S → D y v = D' y v

/-- `D.EqOff 0 S`, as used in `Curve.Div.pureOn_part`, `Fibres.width`. -/
abbrev PureOn (D : c.Div) (S : Set Z) : Prop := D.EqOff 0 S

/-- Construction for moving divisors used in `Curve.Div.layer_nonneg`, `Curve.Div.layer_le_add`. -/
def layer (D' D : c.Div) (B X : L.Sub ι) (k : ℕ) : ℝ := exc (c.σ.Γ k (sheaf B) ⊓ (D'.K k).left ι) ((D.K k).left ι ⊔ X.right (Fin k))

end Div

/-- Construction for moving divisors used in `Curve.N_tr`, `Curve.coe_N`. -/
def N [c.Divisors] (r : ℝ) (z z' : Z) : c.Div := .of fun y => quantile (sheaf (c.A z) ⊔ sheaf (y (c.A z'))) (1 - rk (c.A 1) - r / 2)

end Curve

/-- Structure for moving divisors with fields including `exists_kernel`, `exists_rk`, `exists_height`, `exists_lenMod`. See `Curve.MovingIn.quantile`. -/
class MovingDivisors (c : Curve L Z) extends c.Divisors where
  exists_kernel {ι : Type} [Finite ι] {P : Class L} [c.IsSubfield P] {F : c.Point → L.Sheaf ι} : c.MovingIn P F → ∀ σ : Sections c.C c.A,
    (∀ᶠ y in c.generic, Lies σ.sitesᶜ (F y)) → ∀ k, ∃ K, P K ∧ ∀ᶠ y : c.Point in c.generic, y K = σ.Γ k (F y)
  exists_rk {ι : Type} [Finite ι] {F : c.Point → L.Sheaf ι} : c.MovingIn c.Alg F → ∃ r, ∀ᶠ y in c.generic, rk (sat (F y)) = r
  exists_height {ι : Type} [Finite ι] {F : c.Point → L.Sheaf ι} : c.MovingIn c.Alg F → ∃ r, ∀ᶠ y in c.generic, height (F y) = r
  exists_lenMod {ι : Type} [Finite ι] {F : c.Point → L.Sheaf ι} : c.MovingIn c.Alg F → ∀ D : c.Div, ∃ r, ∀ᶠ y in c.generic, lenMod (D y) (F y) = r
  quantile {ι : Type} [Finite ι] {P : Class L} [c.IsSubfield P] {F : c.Point → L.Sheaf ι} {t} : c.MovingIn P F →
    (∀ᶠ y in c.generic, sheafCorank (F y) < t) → c.MovingDivIn P fun y => quantile (F y) t
  coe_of {P : Class L} [c.IsSubfield P] {J} : c.MovingDivIn P J → ∀ᶠ y in c.generic, Curve.Div.of J y =ᵐ[volume] J y
  moving (D : c.Div) : c.MovingDiv D
  nonneg (D : c.Div) (y v) : 0 ≤ D y v
  measurable (D : c.Div) (y) : Measurable (D y)
  regular (D : c.Div) (y) : c.Regular (D y)
  alg_K (D : c.Div) (k) : c.Alg (D.K k)
  good (D : c.Div) : ∀ᶠ y in c.generic, D.Good y
  coe_eq (D : c.Div) {y : c.Point} {J} : c.Regular J → (∀ k, y (D.K k) = c.σ.van k J) → D y =ᵐ[volume] J
  coe_add (D D' : c.Div) : ∀ᶠ y in c.generic, (D + D') y =ᵐ[volume] D y + D' y
  coe_sup (D D' : c.Div) : ∀ᶠ y in c.generic, (D ⊔ D') y =ᵐ[volume] D y ⊔ D' y
  coe_inf (D D' : c.Div) : ∀ᶠ y in c.generic, (D ⊓ D') y =ᵐ[volume] D y ⊓ D' y
  dist_eq (D D' : c.Div) : ∀ᶠ y in c.generic, dist D D' = ∫ v, |D y v - D' y v|
  coe_tr (D : c.Div) (u : Z) (y) : D.tr u y = D (u • y)
  K_tr (D : c.Div) (u k) : (D.tr u).K k = c.tr u (D.K k)

namespace Curve
alias MovingIn.exists_kernel := MovingDivisors.exists_kernel
alias MovingIn.exists_rk := MovingDivisors.exists_rk
alias MovingIn.exists_height := MovingDivisors.exists_height
alias MovingIn.exists_lenMod := MovingDivisors.exists_lenMod
alias MovingIn.quantile := MovingDivisors.quantile
alias MovingDivIn.coe_of := MovingDivisors.coe_of
namespace Div
export MovingDivisors (moving nonneg measurable regular alg_K good coe_eq coe_add coe_sup coe_inf dist_eq coe_tr K_tr)
attribute [simp] nonneg alg_K coe_tr K_tr
attribute [fun_prop] measurable
end Div
end Curve

/-- Conditions for moving divisors with fields including `share_near`, `regular_near`, `exact_near`, `close_near`. See `Fibres.stage`. -/
class PurePlaces (c : Curve L Z) [MovingDivisors c] : Prop where
  share_near {ι : Type} [Finite ι] {F : L.Sheaf ι} : c.CurveSheaves F → ∀ᶠ y in c.generic, ∀ v, y.Near v → share F v = sheafCorank F
  regular_near {J} : c.Regular J → ∀ᶠ y in c.generic, ∀ᵐ v, y.Near v → J v = 0
  exact_near {P : Class L} : P ≤ c.Reg → P.IsCountable → ∀ᶠ y in c.generic, ∀ v, y.Near v →
    ∃ φ : PartialRankEmbedding P.closure (Fib v), ∀ {ι : Type} [Finite ι] (X : L.Sub ι), φ X = val v X
  close_near {ι : Type} [Finite ι] {X : L.Sub ι} {ε} : c.Alg X → 0 < ε → ∃ (s : Finset Z) (δ : ℝ), 0 < δ ∧ ∀ᶠ y : c.Point in c.generic, ∀ v z z',
    (∀ u ∈ s, dist (val v (c.A (u * z))) (val v (y (c.A (u * z')))) ≤ δ) → dist (val v (c.tr z X)) (val v (y (c.tr z' X))) ≤ ε
  coe_part (D : c.Div) {S : Set Z} : MeasurableSet S → ∀ᶠ y in c.generic, D.part S y =ᵐ[volume] (y.Ω S).indicator (D y)
  mass_part (D : c.Div) : ∀ᶠ y in c.generic, ∀ S, MeasurableSet S → (D.part S).mass = ∫ v in y.Ω S, D y v
  exists_pure {U : Set Z} {z} : U ∈ 𝓝 z → ∃ (D : c.Div) (S : Set Z), 0 < D.mass ∧ IsCompact S ∧ S ⊆ U ∧ D.PureOn S
  exists_chain {D' D : c.Div} {S : Set Z} : D' ≤ D → IsCompact S → D.EqOff D' S → ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧
    ∀ {ι : Type} [Finite ι] {B : L.Sub ι} {ε}, c.Alg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε →
      ∃ (n : ℕ) (E : ℕ → c.Div) (s : ℕ → Z), Monotone E ∧ E 0 = D' ∧ E n = D ∧ (∀ a, E a ∈ 𝒟) ∧ (∀ a < n, s a ∈ S) ∧
        ∀ k, ∑ a ∈ Finset.range n, (E a).layer (E (a + 1)) B (c.tr (s a) B) k ≤ ε
  exists_layer : ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧ ∀ {ι : Type} [Finite ι] {B : L.Sub ι} {ε}, c.Alg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε →
    ∃ D' ∈ 𝒟, ∃ D ∈ 𝒟, D' ≤ D ∧ D'.mass < D.mass ∧ ∀ k, D'.layer D B B k ≤ ε * (D.mass - D'.mass)

namespace Curve
export PurePlaces (share_near regular_near exact_near close_near exists_pure exists_chain exists_layer)
namespace Div
export PurePlaces (coe_part mass_part)
end Div
end Curve
end GaussianFoundations
