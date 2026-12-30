-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.FactorExchange
import GaussianModel.Foundations.Slopes.Height

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {I ι : Type} [Finite ι]

/-- Predicate for limit used in `Tame.perm`, `Tame.of_near`. -/
def Tame {L : I → Lin} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] (𝒰 : Ultrafilter I) (c : I → ℝ) (X : ∀ n, (L n).Sub ι) : Prop :=
  ∀ ε > 0, ∃ C, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z / c n ≤ C

/-- Structure for limit with fields including `pos`, `To`, `to_top`, `to_inf`. See `Limit.To.pi`. -/
structure Limit (𝒰 : Ultrafilter I) (L : I → Lin) (c : I → ℝ) (L' : Lin)
    [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L'] where
  pos (n) : 0 < c n
  /-- Field of `Limit` used by `Limit.To.pi`, `Limit.To.le`. -/
  To {ι : Type} [Finite ι] (X : ∀ n, (L n).Sub ι) (Y : L'.Sub ι) : Prop
  to_top {ι : Type} [Finite ι] : To (ι := ι) (fun _ => ⊤) ⊤
  to_inf {ι : Type} [Finite ι] {X X' Y Y'} : To (ι := ι) X Y → To X' Y' → To (fun n => X n ⊓ X' n) (Y ⊓ Y')
  to_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y} : To X Y → To (fun n => (X n).map f) (Y.map f)
  to_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y} : To X Y → To (fun n => (X n).comap f) (Y.comap f)
  to_congr {ι : Type} [Finite ι] {X X' Y} : To (ι := ι) X Y → Tendsto (fun n => dist (X' n) (X n)) 𝒰 (𝓝 0) → To X' Y
  exists_to {ι : Type} [Finite ι] (Y : L'.Sub ι) : ∃ X, To X Y
  tendsto_rk {ι : Type} [Finite ι] {X Y} : To (ι := ι) X Y → Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y))
  ht_le_iff {ι : Type} [Finite ι] {X Y} {C : ℝ} : To (ι := ι) X Y →
    (Bdl Y ∧ ht Y ≤ C ↔ ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z / c n ≤ C + ε)
  /-- Field of `Limit` used by `Limit.term_inf`, `Limit.term_abs`. -/
  term (n) : L'.Div →ₗ[ℝ] (L n).Div
  term_sup (n D E) : term n (D ⊔ E) = term n D ⊔ term n E
  div_ext {D E} : (∀ n, term n D = term n E) → D = E
  exists_div (D : ∀ n, (L n).Div) {C : ℝ} : (∀ᶠ n in 𝒰, ddeg |D n| / c n ≤ C) → ∃ D', ∀ n, term n D' = D n
  tendsto_divisorDegree (D) : Tendsto (fun n => ddeg (term n D) / c n) 𝒰 (𝓝 (ddeg D))
  tendsto_vol {ι : Type} [Finite ι] (D : ι → L'.Div) {X Y} : To X Y →
    Tendsto (fun n => vol (fun i => term n (D i)) (X n) / c n) 𝒰 (𝓝 (vol D Y))

/-- Conditions for limit with fields `lim`, `bdl`, `tendsto_ht`. See `Limit.To.best`. -/
structure Limit.Best {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)]
    [Ranked L'] [Degrees L'] (Λ : Limit 𝒰 L c L') (X : ∀ n, (L n).Sub ι) (Y : L'.Sub ι) : Prop where
  lim : Λ.To X Y
  bdl (n) : Bdl (X n)
  tendsto_ht : Tendsto (fun n => ht (X n) / c n) 𝒰 (𝓝 (ht Y))

/-- Structure for limit with fields `to_perm`, `exists_to_on`, `exists_lim_of_on`. See `EquivariantLimit.exists`. -/
structure EquivariantLimit (𝒰 : Ultrafilter I) (L : I → Lin) (c : I → ℝ) (L' : Lin)
    [∀ n, Sited (L n)] [∀ n, Degrees (L n)] [Sited L'] [Degrees L'] extends Limit 𝒰 L c L' where
  to_perm {ι : Type} [Finite ι] (g) {X Y} : To (ι := ι) X Y → To (fun n => perm g (X n)) (perm g Y)
  exists_to_on {ι : Type} [Finite ι] (Y : L'.Sub ι) : ∃ X, ∃ S : Set Site, To X Y ∧ S.Countable ∧ ∀ n, On S (X n)
  exists_lim_of_on {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι} {S : Set Site} : S.Countable → (∀ n, On S (X n)) → Tame 𝒰 c X → ∃ Y, To X Y

/-- Structure for limit with fields `le_atTop`. See `AnyCode.linear`. -/
structure ModelUltralimit (𝒰 : Ultrafilter ℕ) (L : ℕ → Lin) (c : ℕ → ℝ) (L' : Lin) [∀ n, World (L n)] [World L']
    extends EquivariantLimit 𝒰 L c L' where
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop

/-- Structure for limit with fields including `bdl_iff`, `ht_eq`, `div`, `div_sup`. See `Ext.on_iff`. -/
structure Ext (L L' : Lin) [Sited L] [Degrees L] [Sited L'] [Degrees L'] extends Emb L L' where
  bdl_iff {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl (toFun X) ↔ Bdl X
  ht_eq {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → ht (toFun X) = ht X
  /-- Field of `Ext` used by `Ext.id_div`, `Ext.div_inf`. -/
  div : L.Div →ₗ[ℝ] L'.Div
  div_sup (D E) : div (D ⊔ E) = div D ⊔ div E
  divisorDegree_div (D) : ddeg (div D) = ddeg D
  vol_eq {ι : Type} [Finite ι] (D : ι → L.Div) (X : L.Sub ι) : vol (fun i => div (D i)) (toFun X) = vol D X
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

instance {L L' : Lin} [Sited L] [Degrees L] [Sited L'] [Degrees L'] :
    CoeFun (Ext L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

/-- Predicate for limit used in `Limit.Bound.near`, `Limit.Bound.layer`. -/
def Limit.Bound {L : Lin} [Ranked L] [Degrees L] (D : ι → L.Div) (w a : ℝ) (R' R : L.Sub ι) (m : ℝ) : Prop :=
  ∀ X, Bdl X → deg D X + w * rk X ≤ m + a * (exc X R + exc R' X)

section
variable {L L' : Lin} [Sited L] [Degrees L] [Sited L'] [Degrees L']

/-- Predicate for limit used in `Ext.Keeps.comp`, `Ext.Keeps.conservative`. -/
def Ext.Keeps (φ : Ext L L') : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃D w a m⦄ ⦃R' R : L.Sub ι⦄, 0 ≤ a →
  Limit.Bound D w a R' R m → Limit.Bound (fun i => φ.div (D i)) w a (φ R') (φ R) m

/-- Conditions for limit with fields `map_perm`, `neutral`. See `Ext.Natural`. -/
structure Emb.IsConstant (ψ : Emb L L') : Prop where
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : ψ (perm g X) = perm g (ψ X)
  neutral {ι : Type} [Finite ι] (X : L.Sub ι) : Bdl (ψ X) ∧ ht (ψ X) = 0

/-- Predicate for limit used in `Ext.Natural.comp`, `Ext.Keeps.conservative`. -/
def Ext.Natural (φ : Ext L L') : Prop := ∀ (K : Lin) [World K] (ψ : Emb L K), ψ.IsConstant →
  ∃ (K' : Lin) (_ : World K') (χ : Ext K K') (ψ' : Emb L' K'), χ.Keeps ∧ ((Neutral : Class K).HasSwaps → (Neutral : Class K').HasSwaps) ∧
    ψ'.IsConstant ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ψ' (φ X) = χ (ψ X)

/-- Conditions for limit with fields `slopes`, `hull`, `keeps`, `natural`. See `Ext.Conservative.comp`. -/
structure Ext.Conservative (φ : Ext L L') : Prop where
  slopes {ι : Type} [Finite ι] {D : ι → L.Div} {Y' Y : L.Sub ι} {w m : ℝ} : Bdl Y' → Bdl Y → Y' ≤ Y →
    (∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X + w * rk X ≤ m) →
      ∀ X, Bdl X → φ Y' ≤ X → X ≤ φ Y → deg (fun i => φ.div (D i)) X + w * rk X ≤ m
  hull {ι : Type} [Finite ι] {R : L.Sub ι} {a m : ℝ} : 0 ≤ a → (∀ X, Bdl X ∧ ht X = 0 → rk X - a * exc X R ≤ m) →
    ∀ X, Bdl X ∧ ht X = 0 → rk X - a * exc X (φ R) ≤ m
  keeps : φ.Keeps
  natural : φ.Natural

end

/-- Structure for limit with fields including `down`, `down_induced`, `down_inf`, `down_sup`. See `exists_factor`. -/
structure Factor {L : Lin} [Sited L] [Degrees L] (S : Set Site) (E' E : L.Sub Unit) where
  /-- Field of `Factor` with values in `Lax L L`. -/
  down : Lax L L
  down_induced {ι : Type} [Finite ι] (X : L.Sub ι) : down (X ⊓ E.pow ι ⊔ E'.pow ι) = down X
  down_inf {ι : Type} [Finite ι] {X : L.Sub ι} (Y) : E'.pow ι ≤ X → down (X ⊓ Y) = down X ⊓ down Y
  down_sup {ι : Type} [Finite ι] {X : L.Sub ι} (Y) : X ≤ E.pow ι → down (X ⊔ Y) = down X ⊔ down Y
  down_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : X ≤ E.pow ι → down (X.map f) = (down X).map f
  down_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : E'.pow κ ≤ X → down (X.comap f) = (down X).comap f
  rk_down {ι : Type} [Finite ι] (X : L.Sub ι) : rk (down X) = exc (X ⊓ E.pow ι) (E'.pow ι) / (rk E - rk E')
  ht_down {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (down X) ∧ ht (down X) ≤ ht X / (rk E - rk E')
  le_ht_down {ι : Type} [Finite ι] {X : L.Sub ι} : E'.pow ι ≤ X → X ≤ E.pow ι → Bdl (down X) →
    Bdl X ∧ ht X / (rk E - rk E') ≤ ht (down X)
  down_off {ι : Type} [Finite ι] {Y : L.Sub ι} : On Sᶜ Y → down Y = Y
  down_perm {ι : Type} [Finite ι] {g : Equiv.Perm Site} (X : L.Sub ι) : (∀ s ∈ S, g s = s) → down (perm g X) = perm g (down X)

/-- Conditions for limit with fields `out`. See `Main.limits`. -/
class HasLimits : Prop where
  out (𝒰 : Ultrafilter ℕ) (L : ℕ → Lin) [∀ n, World (L n)] (c : ℕ → ℝ) : (𝒰 : Filter ℕ) ≤ atTop → (∀ n, 0 < c n) →
    ∃ (L' : Lin) (_ : World L'), Nonempty (ModelUltralimit 𝒰 L c L')

/-- Conditions for limit with fields `out`. -/
class HasFactors : Prop where
  out {L : Lin} [World L] {E' E : L.Sub Unit} : E' < E → Bdl E' ∧ ht E' = 0 → Bdl E ∧ ht E = 0 →
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (S : Set Site),
      φ.Conservative ∧ S.Countable ∧ On S (φ E') ∧ On S (φ E) ∧ Nonempty (Factor S (φ E') (φ E))

end GaussianFoundations
