-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.LinearAlgebra.Homomorphisms

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

/-- `ℝ`, as used in `Families.hasSites_inf`, `On.inl`. -/
def Site : Type := ℝ

instance : Uncountable Site := inferInstanceAs (Uncountable ℝ)
instance : DecidableEq Site := Classical.decEq _

/-- Structure for tensor subobject axioms with fields `perm`, `perm_one`, `perm_mul`, `exists_fixed`. See `On.inl`. -/
class Sited (L : Lin) extends Ranked L where
  perm : Equiv.Perm Site → Emb L L
  perm_one {ι : Type} [Finite ι] (X : L.Sub ι) : perm 1 X = X
  perm_mul {ι : Type} [Finite ι] (g h) (X : L.Sub ι) : perm (g * h) X = perm g (perm h X)
  exists_fixed {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ S : Set Site, S.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → perm g X = X

export Sited (perm perm_one perm_mul)
/-- Action on subspaces induced by a permutation of sites, exported from `Sited.perm`. -/
add_decl_doc perm
attribute [simp] perm_one

/-- Construction for tensor subobject axioms used in `On.redOn`, `Theta.Marks.meanOn_q`. -/
def On [Sited L] (S : Set Site) : Class L where
  Mem X := ∃ T ⊆ S, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) → perm g X = X
  top := ⟨∅, by simp⟩
  inf := fun ⟨T, h, c, e⟩ ⟨T', h', c', e'⟩ => ⟨T ∪ T', Set.union_subset h h', c.union c', fun g hg => by
    rw [Hom.map_inf, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩
  map := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_map, e g hg]⟩
  comap := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_comap, e g hg]⟩

/-- Structure for tensor subobject axioms with fields `rk_tens`. See `rk_tens`. -/
class Tensor (L : Lin) extends Sited L where
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} : On S X → On Sᶜ Y → rk (X.tens Y) = rk X * rk Y

/-- Structure for tensor subobject axioms with fields including `P`, `group`, `sup_mem`, `degree`. See `Cube.integral_zero`. -/
structure Divisors where
  /-- Field of `Divisors` used by `Adds.le`, `Adds.ge`. -/
  P : Type
  /-- Field of `Divisors` used by `Adds.le`, `Adds.ge`. -/
  group : Submodule ℝ (P → ℝ)
  sup_mem {D E : P → ℝ} : D ∈ group → E ∈ group → D ⊔ E ∈ group
  /-- Field of `Divisors` used by `Cube.degree_divisor`, `TestsBoundedBy.degree_top_eq_sum`. -/
  degree : group →ₗ[ℝ] ℝ
  degree_nonneg (D : group) : 0 ≤ D → 0 ≤ degree D

instance (𝒟 : Divisors) : Lattice 𝒟.group :=
  Subtype.lattice (fun _ _ => 𝒟.sup_mem) fun D E h h' => by simpa [neg_sup] using neg_mem (𝒟.sup_mem (neg_mem h) (neg_mem h'))

/-- `∀ k (x : ι → ℤ), (∀ i, D i ≤ E k → x i = 0) → f.app x k = 0`, as used in `Mat.Integral.one`, `Mat.Integral.fst`. -/
def Mat.Integral {T : Type} [LE T] (f : Mat ι κ) (D : ι → T) (E : κ → T) : Prop :=
  ∀ k (x : ι → ℤ), (∀ i, D i ≤ E k → x i = 0) → f.app x k = 0

/-- Structure for tensor subobject axioms with fields including `divisors`, `Bdl`, `ht`, `vol`. See `le_h0`. -/
class Degrees (L : Lin) [Ranked L] where
  /-- Field of `Degrees` used by `Limit.exists_divisors`, `AnyCode.exists_divisors`. -/
  divisors : Divisors
  Bdl : Class L
  ht {ι : Type} [Finite ι] : L.Sub ι → ℝ
  vol {ι : Type} [Finite ι] (D : ι → divisors.group) (X : L.Sub ι) : ℝ
  dense {ι : Type} [Finite ι] : Dense {X : L.Sub ι | Bdl X}
  closed {ι : Type} [Finite ι] (c : ℝ) : IsClosed {X : L.Sub ι | Bdl X ∧ ht X ≤ c}
  ht_nonneg {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → 0 ≤ ht X
  ht_top {ι : Type} [Finite ι] : ht (⊤ : L.Sub ι) = 0
  ht_prod {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ} : Bdl X → Bdl Y → ht (X.prod Y) = ht X + ht Y
  continuous_vol {ι : Type} [Finite ι] (D : ι → divisors.group) : Continuous (vol D)
  vol_zero {ι : Type} [Finite ι] (X : L.Sub ι) : vol (fun _ => 0) X = 0
  vol_bot {ι : Type} [Finite ι] (D : ι → divisors.group) : vol D (⊥ : L.Sub ι) = 0
  vol_add {ι : Type} [Finite ι] (D E) (X : L.Sub ι) : vol (fun i => D i + E) X = vol D X + rk X * divisors.degree E
  vol_prod {ι κ : Type} [Finite ι] [Finite κ] (D E) (X : L.Sub ι) (Y : L.Sub κ) : vol (Sum.elim D E) (X.prod Y) = vol D X + vol E Y
  vol_diagonal (D E : divisors.group) :
    vol (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = divisors.degree (D ⊓ E)
  exact {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {D E} {X : L.Sub ι} : f.Integral D E → Bdl X →
    vol D X - ht X ≤ (vol D (X ⊓ ker f) - ht (X ⊓ ker f)) + (vol E (X.map f) - ht (X.map f))

export Degrees (Bdl ht vol)
/-- Class of bundle subspaces, exported from `Degrees.Bdl`. -/
add_decl_doc Bdl
/-- Height of a subspace, exported from `Degrees.ht`. -/
add_decl_doc ht
/-- Volume with a divisor assigned to each coordinate, exported from `Degrees.vol`. -/
add_decl_doc vol

section
variable [Ranked L] [Degrees L]

/-- `(Degrees.divisors L).group`, as used in `Lin.Div.le_def`, `Lin.Map.Mor.pi`. -/
abbrev Lin.Div (L : Lin) [Ranked L] [Degrees L] : Type := (Degrees.divisors L).group

/-- `(Degrees.divisors L).degree`, as used in `vol_pow`, `vol_top`. -/
def ddeg : L.Div →ₗ[ℝ] ℝ := (Degrees.divisors L).degree

/-- `vol D X - ht X`, as used in `deg_pi`, `deg_bot`. -/
def deg (D : ι → L.Div) (X : L.Sub ι) : ℝ := vol D X - ht X

/-- Predicate for tensor subobject axioms used in `hn_le`, `Adds.le`. -/
def SlopesLe (D : ι → L.Div) (Y' Y : L.Sub ι) (a : ℝ) : Prop :=
  ∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X - deg D Y' ≤ a * (rk X - rk Y')

/-- Construction for tensor subobject axioms used in `lenAt_le`, `lenAt_add`. -/
def lenAt (V : L.Div) (f : Mat ι κ) (X : L.Sub ι) : ℝ := -vol (Sum.elim (fun _ => 0) fun _ => -V) (X.map (.pair (1 : Mat ι ι) f))

/-- `2 * lenAt V (.fst + .snd) (X.prod Y) / ddeg V - rk X - rk Y`, as used in `distAt_eq`, `distAt_pi`. -/
def distAt (V : L.Div) (X Y : L.Sub ι) : ℝ := 2 * lenAt V (.fst + .snd) (X.prod Y) / ddeg V - rk X - rk Y

end

/-- Conditions for tensor subobject axioms with fields `source`, `target`, `functional`, `injective`. See `IsPacking.hom`. -/
structure IsPacking (Φ : L.Sub (ι ⊕ Unit)) : Prop where
  source : ∃ Q : L.Sub Unit, Φ.map .fst = Q.pow ι
  target : Φ.map .snd = ⊤
  functional : Φ ⊓ ker .fst = ⊥
  injective : Φ ⊓ ker .snd = ⊥

/-- Conditions for tensor subobject axioms with fields `bdl_perm`, `ht_perm`, `vol_perm`. See `World.toInvariant`. -/
class Invariant (L : Lin) [Sited L] [Degrees L] : Prop where
  bdl_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bdl X → Bdl (perm g X)
  ht_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bdl X → ht (perm g X) = ht X
  vol_perm {ι : Type} [Finite ι] (g D) (X : L.Sub ι) : vol D (perm g X) = vol D X

/-- Structure for tensor subobject axioms with fields `exists_packing`, `deg_tens`, `slopes_tens`. See `World.toComplete`. -/
class World (L : Lin) extends Tensor L, Complete L, Degrees L, Invariant L where
  exists_packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0
  deg_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} :
    On S X → On Sᶜ Y → Bdl X → Bdl Y → deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y
  slopes_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} :
    On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → Bdl X' → Bdl X → Bdl Y' → Bdl Y → X' ≤ X → Y' ≤ Y →
      let F (p : ι × κ) := D p.1 + E p.2
      deg F (X'.tens Y ⊔ X.tens Y') = deg F (X'.tens Y) + deg F (X.tens Y') - deg F (X'.tens Y') ∧
        ∀ a b, SlopesLe D X' X a → SlopesLe E Y' Y b → SlopesLe F (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b)

end GaussianFoundations
