-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Sort
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Badge
public import OAI.NumberTheory.Langlands.Ctx.Iso.IsoTrivial

/-!
# Rules and templates

An interface is itself a machine m; a rule at m is evaluated on
any state (machine receiving an embedding from m), producing a cut
with fixed outside coefficient.

There are two structural layers:

* Positive formulas `PPE` at an interface of anchors only, closed
  under low/high sorting over a passive morphism, and tensoring with
  passive cut. Primitive formulas: add pins, and optionally mark
  one anchor;
* Templates at any interface: every *opening* (putting the pins into
  the coefficient instead of interface) must be such a formula.

This arrangement embodies transport along anchor and pin additions.
It simplifies the diagram templates/covariance of BSDRank Ch.9 by
having fixed output type relative to a single base-like section.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N]
variable {P : Palette N}
variable {m n d : Machine P} {A : Shape}
variable {E F G : N}

/-- In rule, `add` denotes `⟨i.a, (Ctx.Iso.relabelPair _ _ _).symm.emb.trans (i.p.pair (.refl _))⟩`. See `FundamentalCurve.Var.Machine.Emb.split`, `FundamentalCurve.Var.Machine.Emb.fill_trans`. -/
abbrev Machine.Emb.add (i : m.Emb n) (c : Loom P m.A) :
    (m.take c).Emb (n.take (shiftL i.a c)) :=
  ⟨i.a, (Ctx.Iso.relabelPair _ _ _).symm.emb.trans (i.p.pair (.refl _))⟩

/-- Shut pin cables, turning a rule for n+c into a rule for n:
the payouts become part of the coefficient. -/
def hatch (n : Machine P) (c : Loom P n.A) (E : N) :
    IsoA ((n.take c).amb ⊗ₒ E) (n.amb ⊗ₒ cash c ⊗ₒ E) :=
  ((n.onTake c).symm.tensor (.refl E)).trans (tAssoc ..)

/-- A rule (dependent family of cuts). -/
abbrev Rule (m : Machine P) (E : N) :=
  (n : Machine P) → m.Emb n → Sb (n.amb ⊗ₒ E)

namespace Rule

/-- In rule, `Natural` denotes `∀ {n d} (i : m.Emb n) (u : n.Iso d), (u.coh.hom ▷ₐ E).push (T n i) = T d (i.trans u.emb)`. See `FundamentalCurve.Var.Rule.find`, `FundamentalCurve.Var.Rule.compatible`. -/
def Natural (T : Rule m E) : Prop :=
  ∀ {n d} (i : m.Emb n) (u : n.Iso d),
    (u.coh.hom ▷ₐ E).push (T n i) = T d (i.trans u.emb)

/-- In rule, `extend` denotes `fun d i => T d (e.trans i)`. See `FundamentalCurve.Var.Rule.Template.extend`, `FundamentalCurve.Var.Arc.detach`. -/
def extend (T : Rule m E) (e : m.Emb n) : Rule n E :=
  fun d i => T d (e.trans i)

/-- In rule, `sortLo` denotes `fun n i => low (n.amb ◁ₐ f) (T n i) (U n i)`. See `FundamentalCurve.Var.Rule.weight_sort`, `FundamentalCurve.Var.Rule.Natural.sortLo`. -/
def sortLo (f : Mor E F) (T : Rule m E) (U : Rule m F) : Rule m E :=
  fun n i => low (n.amb ◁ₐ f) (T n i) (U n i)

/-- In rule, `sortHi` denotes `fun n i => high (n.amb ◁ₐ f) (T n i) (U n i)`. See `FundamentalCurve.Var.Rule.push_eq`, `FundamentalCurve.Var.Rule.weight_sort`. -/
def sortHi (f : Mor E F) (T : Rule m E) (U : Rule m F) : Rule m F :=
  fun n i => high (n.amb ◁ₐ f) (T n i) (U n i)

/-- In rule, `push` denotes `fun n i => (n.amb ◁ₐ f).push (T n i)`. See `FundamentalCurve.Var.Rule.unpush`, `FundamentalCurve.Var.Rule.push_eq`. -/
def push (f : Mor E F) (T : Rule m E) : Rule m F :=
  fun n i => (n.amb ◁ₐ f).push (T n i)

/-- In rule, `amplify` denotes `fun n i => wing (T n i) V`. See `FundamentalCurve.Var.Rule.weight_amplify`, `FundamentalCurve.Var.Rule.Natural.amplify`. -/
def amplify (T : Rule m E) (V : Sb F) : Rule m (E ⊗ₒ F) :=
  fun n i => wing (T n i) V

/-- In rule, `curry` denotes `fun n i => (hatch n (shiftL i.a c) E).hom.push (T _ (i.add c))`. See `FundamentalCurve.Var.Rule.curry_full`, `FundamentalCurve.Var.Rule.curry_pair`. -/
def curry (c : Loom P m.A) (T : Rule (m.take c) E) : Rule m (cash c ⊗ₒ E) :=
  fun n i =>
    (hatch n (shiftL i.a c) E).hom.push (T _ (i.add c))

/-- In rule, `full` denotes `fun n _ => (S.rel n).tensor ⊤`. See `FundamentalCurve.Var.Rule.curry_full`, `FundamentalCurve.Var.Rule.weight_full`. -/
def full (S : Scene P) (m : Machine P) (E : N) : Rule m E :=
  fun n _ => (S.rel n).tensor ⊤

/-- In rule, `mark` denotes `fun n i => B.solo n (i.a a)`. See `FundamentalCurve.Var.Rule.Template.mark`, `FundamentalCurve.Var.Rule.Structural.mark`. -/
def mark (B : Badge P) (m : Machine P) (a : m.A.pos) : Rule m B.coin :=
  fun n i => B.solo n (i.a a)

end Rule

/-- In rule, `Panel` denotes `Machine.empty P A`. See `FundamentalCurve.Var.Arc.pad`, `FundamentalCurve.Var.Arc.raise`. -/
abbrev Panel (P : Palette N) (A : Shape) := Machine.empty P A

/-- In rule, `flash` denotes `⟨.refl _, .inr ..⟩`. See `FundamentalCurve.Var.Machine.Emb.fill`, `FundamentalCurve.Var.Rule.exposeAt`. -/
abbrev Machine.Emb.flash (m : Machine P) : m.Emb ((Panel P m.A).take m.pins) :=
  ⟨.refl _, .inr ..⟩

namespace Rule

/-- Open any state interface d. -/
def exposeAt (T : Rule m E) (e : m.Emb d) : Rule (Panel P d.A) (cash d.pins ⊗ₒ E) :=
  curry (m := Panel P d.A) d.pins (extend T (e.trans (.flash d)))

variable (S : Scene P) (B : Badge P)

/-- Predicate defining transferable anchor formulas. -/
inductive PPE : {E : N} → Rule (Panel P A) E → Prop
  | full (c : Loom P A) (E : N) : PPE (curry c (full S _ E))
  | mark (c : Loom P A) (i : A.pos) : PPE (curry c (mark B _ i))
  | bot (E : N) : PPE (⊥ : Rule (Panel P A) E)
  | sortLo {E F : N} {T U} (f : Mor E F) :
    PPE T → PPE U → PPE (sortLo f T U)
  | sortHi {E F : N} {T U} (f : Mor E F) :
    PPE T → PPE U → PPE (sortHi f T U)
  | amplify {E F : N} {T : Rule _ E} (V : Sb F) :
    PPE T → PPE (amplify T V)

/-- Conditions for rule with fields `natural`, `le`. See `FundamentalCurve.Var.Rule.Template.bot`, `FundamentalCurve.Var.Rule.Template.inf`. -/
structure Template (T : Rule m E) : Prop where
  natural : Natural T
  le : T ≤ full S m E
  expose {d : Machine P} (e : m.Emb d) : PPE S B (exposeAt T e)

end Rule
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
