-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.TemplateAPI
public import OAI.Geometry.Langlands.EF.Obar
public import OAI.Geometry.Langlands.EF.Word

/-!
# Amplification interface

From a geometric comparison pattern obtain large parallel-expansion
templates at controlled trivalent volume, with endpoint fees.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template

/-- Two offset rails, for positive and negative shifts respectively. -/
abbrev Shift (d : ℕ) := BitVec d × BitVec d

/-- In pattern, `offset` denotes `(s.1.toNat, s.2.toNat)`. See `EF.Currency.Year.substitute`, `EF.Currency.Pattern.Batch.Rig.charge`. -/
def offset {d : ℕ} (s : Shift d) : Obar.Pair := (s.1.toNat, s.2.toNat)

/-- Level of an offset weight. -/
def level (x : Obar.Pair) : ℕ := x.1 + x.2

/-- Two-bar substitution identity before checking heights. -/
def Soft {ι : Type} (w : ι → Obar.Pair) (x : ℤ) (s : ι → ℤ) : Prop :=
  ∃ h, Obar.Two h w x s

/-- Demand wires to be replaced by currency wires (on prescribed links)
and filler (complete graph, with fees). -/
structure Pattern (V D J : Type) where
  /-- Field of `Pattern` with type `D → Bool → V`. See `EF.Currency.Pattern.Batch.tv`, `EF.Currency.Pattern.lengthTest`. -/
  demand : D → Bool → V
  /-- Field of `Pattern` with type `D → ℕ`. See `EF.Currency.Pattern.Batch.fast`, `EF.Currency.Pattern.lengthTest`. -/
  want : D → ℕ
  /-- Field of `Pattern` with type `J → Bool → V`. See `EF.Currency.Pattern.tip`, `EF.Currency.Pattern.supply`. -/
  coin : J → Bool → V
  /-- Field of `Pattern` with type `V × V → ℝ`. See `EF.Currency.Pattern.budget_covered`, `EF.Currency.Pattern.Test`. -/
  fee : V × V → ℝ
  /-- Field of `Pattern` with type `ℕ`. See `EF.Currency.Pattern.offer_coins`, `EF.Currency.Pattern.cap`. -/
  cash : ℕ
  /-- Field of `Pattern` with type `ℝ`. See `EF.Currency.Pattern.offer_charge`, `EF.Currency.Pattern.budget_covered`. -/
  budget : ℝ
  pos (i) : 0 < fee i
  nonneg : 0 ≤ budget

variable {V D J : Type}

/-- Construction for pattern used in `EF.Currency.Pattern.supply`. -/
def ends (i : V × V) : Bool → V
  | false => i.1
  | true => i.2

/-- In pattern, `Links` denotes `J ⊕ (V × V)`. See `EF.Currency.Year.fees`, `EF.Currency.Year.small`. -/
abbrev Links (V J : Type) := J ⊕ (V × V)

/-- Widths at expansion scale n. -/
def scale {E : Type} (n : ℕ) (x : E → ℕ) (e : E) : ℕ := n * x e

namespace Pattern

variable (p : Pattern V D J)

/-- In pattern, `supply` denotes `Sum.elim p.coin ends`. See `EF.Currency.Pattern.Batch.tv`, `EF.Currency.Pattern.lengthTest`. -/
def supply : Links V J → Bool → V := Sum.elim p.coin ends

/-- Construction for pattern used in `EF.Currency.Pattern.budget_covered`, `EF.Currency.Pattern.Test`. -/
def tip (d : V → V → ℝ) : Option J → ℝ
  | none => 0
  | some j => p.cash * d (p.coin j false) (p.coin j true)

/-- Geometric test in the normalization corresponding to `fee`. -/
def Test (Has : (V → V → ℝ) → Prop) : Prop :=
  ∀ d, Has d → (∀ x y, d x y ≤ p.fee (x, y)) →
  ∃ j, length p.demand p.want d ≤ p.budget + p.tip d j

/-- Filler charge. -/
def charge (z : Links V J → ℕ) : ℝ :=
  ∑ᶠ i, z (.inr i) * p.fee i

/-- In pattern, `cap` denotes `p.cash + 2 * Nat.card J`. See `EF.Currency.Plan.second_test`, `EF.Currency.Plan.allowance`. -/
def cap : ℕ := p.cash + 2 * Nat.card J

/-- Filler budget after overhead. -/
def fund : ℝ := p.budget + 4 * ∑ᶠ i, p.fee i

/-- Finite bins for supply widths, per unit scale. -/
structure Bin (U : ℕ) where
  /-- Field of `Bin` with type `Links V J → ℕ`. See `EF.Currency.Year.fees`, `EF.Currency.Event.combined`. -/
  widths : Links V J → ℕ
  positive (i) : 1 ≤ widths i
  le (i) : widths i ≤ U+2
  coin_cap : (∑ᶠ j, widths (.inl j)) ≤ p.cap

lemma Bin.ext {p : Pattern V D J} {U : ℕ} {a b : p.Bin U} (h : a.widths = b.widths) :
    a = b := by
  cases a; cases b; cases h; rfl

instance [Finite V] [Finite J] (U : ℕ) : Finite (p.Bin U) :=
  Finite.of_injective
    (fun (a : p.Bin U) i => (⟨a.widths i, Nat.lt_succ_of_le (a.le i)⟩ : Fin (U+2+1)))
    fun _ _ h => Bin.ext (funext fun i => congrArg Fin.val (congrFun h i))

variable [Finite V] [Finite D] [Finite J]

/-- Data for pattern with fields `gates`, `identity`. See `EF.Currency.Pattern.Ready`. -/
structure Expansion (U : ℕ) (ε : ℝ) (n d vol : ℕ) (x : D → ℕ) where
  /-- Field of `Expansion` with type `p.Bin U) (s : Shift d) :`. See `EF.Currency.Year.substitute`, `EF.Currency.Year.gates`. -/
  gates (b : p.Bin U) (s : Shift d) :
    Gates p.demand p.supply x (scale n b.widths)
  identity (a) :
    Soft (fun t : p.Bin U × Shift d => offset t.2)
      (wireId a) (fun t => (gates t.1 t.2).value a)
  tv (b v) :
    TV vol (fun (s,a,z) => (gates b s).table v a z)
  charge (b s) {v a z} :
    (gates b s).table v a z ≠ 0 →
    p.charge (scale n b.widths) ≤ n * p.fund + ε * level (offset s)

/-- Predicate for pattern used in `EF.Currency.Pattern.Batch.ready`, `EF.Currency.Pattern.Amplifies`. -/
def Ready (U : ℕ) (ε : ℝ) (m C : ℕ) : Prop :=
  ∀ n d, 0 < n → m ∣ n → C*n < 2^d →
    ∀ x, (∀ i, x i ≤ n * p.want i) →
      Nonempty (p.Expansion U ε n d (C * (n*d)) x)

/-- Target from test and template principle. -/
def Amplifies : Prop :=
  ∃ U, ∀ ε : ℝ, 0 < ε → ∃ m C, 0 < m ∧ 0 < C ∧ p.Ready U ε m C

end Pattern

end OAI.Geometry.Langlands.EF.Currency
