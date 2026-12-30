-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Curve.Translation

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Equiv Filter Topology TopologicalSpace MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι]

/-- Structure for generic point with fields including `Dom`, `emb`, `closed`, `dom_code`. See `Curve.Point.on`. -/
structure Point (c : Curve L Z) where
  /-- Field of `Point` used by `Curve.Point.on`, `Curve.Point.alg`. -/
  Dom : Class L
  /-- Field of `Point` used by `Curve.Point.on`, `Curve.Point.neutral`. -/
  emb : PartialRankEmbedding Dom L
  closed : Dom.Closed
  dom_code (z) : Dom (c.A z)
  dom_tr {ι : Type} [Finite ι] (u) {X : L.Sub ι} : Dom X → Dom (c.tr u X)
  dom_le {P : Class L} : P.Closed → Dom ⊓ c.C.toClass ≤ P → (∀ g z, Dom (perm g (c.A z)) → P (perm g (c.A z))) → Dom ≤ P
  const {ι : Type} [Finite ι] (X : L.Sub ι) : c.C (emb X)
  map_const {ι : Type} [Finite ι] {X : L.Sub ι} : c.C X → emb X = X
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : emb (perm g X) = perm g (emb X)

namespace Point
variable {c : Curve L Z} (y : c.Point) {X : L.Sub ι} {u : Z}

instance : CoeFun c.Point fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι := ⟨fun y => @PHom.toFun _ _ _ y.emb.toPHom⟩
attribute [simp] dom_code const map_const map_perm

theorem alg (h : y.Dom X) : c.Alg X := y.dom_le c.closed_alg (fun _ _ _ h => c.alg_of_const h.2) (by simp [alg_code]) h
@[simp] theorem dom_tr_iff : y.Dom (c.tr u X) ↔ y.Dom X := ⟨fun h => by simpa using y.dom_tr u⁻¹ h, y.dom_tr u⟩
@[simp] theorem neutral (X : L.Sub ι) : Neutral (y X) := c.C.neutral (y.const X)
@[simp] theorem isBundle_point_apply (X : L.Sub ι) : Bdl (y X) := c.finiteHeight_of_const (y.const X)
theorem on {S} : On S X → On S (y X) := fun ⟨T, s, n, e⟩ => ⟨T, s, n, fun g h => by rw [← map_perm, e g h]⟩

theorem uniformContinuous_tr (h : y.Dom X) : UniformContinuous fun u => y (c.tr u X) :=
  y.emb.uniformContinuous (y.dom_tr · h) (c.uniformContinuous_tr X)
theorem continuous_tr (h : y.Dom X) : Continuous fun u => y (c.tr u X) := (y.uniformContinuous_tr h).continuous
@[fun_prop] theorem continuous_code : Continuous fun z => y (c.A z) := y.emb.continuous y.dom_code c.continuous

instance instSMulCarrier : SMul Z c.Point where
  smul u y := { y with
    emb := y.emb.comp ((c.tr u).restrict fun _ _ _ => y.alg) fun _ _ _ => y.dom_tr u
    const _ := y.const _
    map_const h := show y (c.tr u _) = _ by simp [h]
    map_perm g X := show y (c.tr u _) = perm g (y (c.tr u X)) by simp }

@[simp high] theorem smul_apply (u : Z) (X : L.Sub ι) : (u • y) X = y (c.tr u X) := rfl
@[simp] theorem smul_dom : (u • y).Dom X ↔ y.Dom X := .rfl

theorem ext {y y' : c.Point} (d : y.Dom = y'.Dom) (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), y X = y' X) : y = y' := by
  obtain ⟨_, ⟨⟨f⟩⟩⟩ := y; obtain ⟨_, ⟨⟨f'⟩⟩⟩ := y'; subst d
  obtain rfl : @f = @f' := by ext ι _ X : 3; exact h ι X
  rfl

instance instMulActionCarrier : MulAction Z c.Point where
  one_smul _ := ext rfl (by simp)
  mul_smul _ _ _ := ext rfl (by simp)

/-- `∀ z, val v (c.A z) = val v (y (c.A (z * s)))`, as used in `Curve.Point.Pure.near`, `Curve.Point.pure_smul`. -/
def Pure (v : L.Place) (s : Z) : Prop := ∀ z, val v (c.A z) = val v (y (c.A (z * s)))

/-- `{v | ∃ s ∈ S, y.Pure v s}`, as used in `Curve.Point.Ω_eq`, `Curve.Point.Ω_smul`. -/
def Ω (S : Set Z) : Set L.Place := {v | ∃ s ∈ S, y.Pure v s}

open Classical in
/-- `if h : ∃ s, y.Pure v s then h.choose else 1`, as used in `Curve.Point.offset_mem`, `Curve.Point.pure_offset`. -/
def offset (v : L.Place) : Z := if h : ∃ s, y.Pure v s then h.choose else 1

/-- `∃ z z', dist (val v (c.A z)) (val v (y (c.A z'))) < c.gap / 2`, as used in `Curve.Point.Pure.near`, `Curve.Point.near_smul`. -/
def Near (v : L.Place) : Prop := ∃ z z', dist (val v (c.A z)) (val v (y (c.A z'))) < c.gap / 2

end Point

variable (c : Curve L Z) {X : L.Sub ι} {p : c.Point → Prop} {P : Class L}

/-- Construction for generic point used in `Curve.tendsto_smul`, `Curve.eventually_iff`. -/
def generic : Filter c.Point := .ofCountableInter {s | ∃ P ≤ c.Alg, P.IsCountable ∧ ∀ y : c.Point, P ≤ y.Dom → y ∈ s}
  (fun S n h => by
    have := n.to_subtype
    choose P a n h using fun s : S => h s.2
    exact ⟨⨆ s, P s, iSup_le a, Class.isCountable_iSup n, fun y l s m => h ⟨s, m⟩ y (iSup_le_iff.1 l _)⟩)
  fun _ _ ⟨P, a, n, h⟩ l => ⟨P, a, n, fun y m => l (h y m)⟩

instance : CountableInterFilter c.generic := countableInter_ofCountableInter ..

theorem eventually_iff : (∀ᶠ y in c.generic, p y) ↔ ∃ P ≤ c.Alg, P.IsCountable ∧ ∀ y : c.Point, P ≤ y.Dom → p y := .rfl

theorem eventually_dom (h : c.Alg X) : ∀ᶠ y in c.generic, y.Dom X :=
  ⟨.gen fun _ : Unit => X, Class.gen_le.2 fun _ => h, Class.isCountable_gen _, fun _ l => Class.gen_le.1 l ()⟩

theorem eventually_smul : (∀ᶠ y in c.generic, p y) → ∀ᶠ y in c.generic, ∀ u : Z, p (u • y) :=
  fun ⟨P, a, n, h⟩ => ⟨P, a, n, fun y l u => h (u • y) l⟩

theorem tendsto_smul (u : Z) : Tendsto (u • ·) c.generic c.generic := fun _ h => (c.eventually_smul h).mono fun _ h => h u

theorem _root_.GaussianFoundations.eventually_separable {α β : Type*} [PseudoMetricSpace β] {l : Filter α} [CountableInterFilter l] {p : α → β → Prop}
    {S : Set β} (s : IsSeparable S) (closed : ∀ᶠ y in l, IsClosed {b | p y b}) (h : ∀ b ∈ S, ∀ᶠ y in l, p y b) :
    ∀ᶠ y in l, ∀ b ∈ S, p y b := by
  obtain ⟨T, m, n, d⟩ := s.exists_countable_dense_subset
  filter_upwards [closed, (eventually_countable_ball n).2 fun b hb => h b (m hb)] with y closed h b hb
  exact closure_minimal h closed (d hb)

theorem _root_.GaussianFoundations.eventually_closed {α β : Type*} [PseudoMetricSpace β] [SeparableSpace β] {l : Filter α} [CountableInterFilter l]
    {p : α → β → Prop} (closed : ∀ᶠ y in l, IsClosed {b | p y b}) (h : ∀ b, ∀ᶠ y in l, p y b) : ∀ᶠ y in l, ∀ b, p y b := by
  simpa using eventually_separable (.of_separableSpace .univ) closed fun b _ => h b

theorem eventually_dom_separable {S : Set (L.Sub ι)} (s : IsSeparable S) (h : ∀ X ∈ S, c.Alg X) : ∀ᶠ y in c.generic, ∀ X ∈ S, y.Dom X :=
  eventually_separable s (.of_forall fun y => y.closed ι) fun X m => c.eventually_dom (h X m)

/-- Predicate for generic point used in `Probe.lipschitzAt`, `Curve.Lipschitz`. -/
def LipschitzAt (Y : Z → L.Sub Unit) : Prop :=
  ∃ J : L.Place → ℝ, 0 ≤ J ∧ Measurable J ∧ Integrable J ∧ 0 < ∫ v, J v ∧
    (∀ᵐ v, J v ≠ 0 → ∃ s, ∀ z, val v (c.A z) = val v (Y (z * s))) ∧ ∃ C, ∀ h > 0, ∃ s : SimpleFunc L.Place Z,
      ∫ v, (lenTo (sheaf (c.A 1) ⊔ sheaf (Y (s v))) v (h * J v) - rk (c.A 1) * (h * J v)) ≤ C * h ^ 2

/-- Predicate for generic point used in `Curve.boxes`, `Curve.bezout`. -/
def Lipschitz : Prop := ∃ᶠ y : c.Point in c.generic, c.LipschitzAt fun z => y (c.A z)

end GaussianFoundations.Curve
