-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.StripAPI

/-!
# K terminal rules and budget splitting

Definitions and result API, measurements:K:splitbudget (Paper 1).

A *shadow* expresses a particularly strong form of spectral propagation:
see `Bundle.Shadow`. Rules are arbitrary predicates on individual members
of a qualifying group of terminals, required to persist under
symbol-preserving shadows. This includes making joint demands on all
the types and tags (also of functions of the symbol) to which the
propagation theory applies.

Files/stocks treated in presentations; see `Law.Feasible` and
`BudgetPrinciple.behavior`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk
open scoped Classical

set_option autoImplicit false


variable {lens : Unit} [Observer lens]

variable [VerticalSystem] {V : Venue}

/-- Pointing a file (the corresponding raw stock is `p.bundle`). -/
structure File.Point (F : File V) where
  /-- Field of `Point` with type `Rod V F.A.C F.L`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Warrant.page`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Gift.earn`. -/
  rod : Rod V F.A.C F.L
  mem : rod ∈ F.q
  axial : rod.x = 0

/-- In budget, `bundle` denotes `⟨F, p.rod, p.mem, p.axial⟩`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Petals.q`, `ArithmeticIntersections.Measurements.Entropy.Literal.Warrant.page`. -/
abbrev File.Point.bundle {F : File V} (p : F.Point) : Bundle V :=
  ⟨F, p.rod, p.mem, p.axial⟩

namespace Bundle

/-- In budget, `point` denotes `⟨a.port, a.mem, a.axial⟩`. -/
def point (a : Bundle V) : a.file.Point := ⟨a.port, a.mem, a.axial⟩

/-- Ready desk, in orientation `o` with entropy `e`. -/
structure Ready (a : Bundle V) (rigid : Bool) (o : Pole) (e : ℝ) : Prop where
  resp : a.file.Response a.port o e
  back : a.file.Back rigid (a.file.q - {a.port}) a.port o

/-- Port-centered local data for every assignment of scales. -/
def centered (a : Bundle V) (σ : a.file.A.C → ℝ) : Pad V a.file.L :=
  (a.file.q.board σ).vert (-a.port.y σ)

/-- Transport certificate (stronger than transporting spectral data):

* Old scales can be assigned to new scales (respecting order; thus each
  new realization respects some old realization).
* The old port symbol is determined by the new port symbol.
* The old local data persist after slot assignment, label pullback,
  and a common translation using only scales **after** all the old ones.

Together with surjectivity of `f`, this will certify retention
of the full range. With exact port code, too, the new symbol carries
exactly the same information.
-/
def Shadow (a b : Bundle V) (f : b.file.L → a.file.L) : Prop :=
  a.port.code.pull f ≤ b.port.code ∧
  ∃ (g : a.file.A.C → b.file.A.C) (d : Dial b.file.A.C),
    (∀ i j, a.file.A.lt i j → b.file.A.lt (g i) (g j)) ∧
    (∀ σ τ, (∀ j, (∀ i, b.file.A.lt (g i) j) → σ j = τ j) → d σ = d τ) ∧
    (∀ σ, ((a.centered (σ ∘ g)).pull f).vert (d σ) ≤ b.centered σ)

/-- Especially strong correspondence used to handle renamings:
equal centered data on a (possibly synchronized) order-respecting
assignment. No condition on attached costs. -/
def Reproduced (a b : Bundle V) : Prop :=
  ∃ (f : b.file.L ≃ a.file.L) (g : a.file.A.C → b.file.A.C),
    (∀ i j, a.file.A.lt i j → b.file.A.lt (g i) (g j)) ∧
    a.port.code.pull f = b.port.code ∧
    ∀ σ, (a.centered (σ ∘ g)).pull f = b.centered σ

end Bundle

/-- One terminal rule: individual requirements and a signed reward
(slice entropy-dependent rewards into rules). -/
structure Rule (V : Venue) where
  /-- Field of `Rule` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Literal.to_block`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Gift.q`. -/
  J : Type
  [finite : Finite J]
  /-- Field of `Rule` with type `J → Pole`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Gift.earn`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Gift.ahead_mid`. -/
  pole : J → Pole
  /-- Field of `Rule` with type `J → ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Gift.earn`, `ArithmeticIntersections.Measurements.Entropy.Literal.Offer.actor`. -/
  entropy : J → ℝ
  /-- Field of `Rule` with type `J → Bundle V → Prop`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Gift.accepts`. -/
  accepts : J → Bundle V → Prop
  stable : ∀ {j a b}, accepts j a →
    ∀ f : b.file.L → a.file.L, Function.Surjective f → a.Shadow b f →
      a.port.code.pull f = b.port.code → accepts j b
  /-- Field of `Rule` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Literal.to_block`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Gift.earn`. -/
  reward : ℝ

attribute [instance] Rule.finite

/-- A schedule of terminal rules, in either interpretation of behind-witness.
Files admitted via `Generated special`. -/
structure Law (special : File V → Prop) where
  /-- Field of `Law` with type `Bool`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Graft.split`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Graft.balance`. -/
  rigid : Bool
  /-- Field of `Law` with type `Set (Rule V)`. See `ArithmeticIntersections.Measurements.Entropy.Literal.to_block`. -/
  rules : Set (Rule V)

/-- Collect a family's multiset of records. -/
def File.rods {F : File V} {J : Type} (pts : J → F.Point) : Quiver V F.A.C F.L :=
  ∑ᶠ j, ({(pts j).rod} : Quiver V _ _)

/-- Offered group satisfying the individual specifications, with
a common axial site. Behind-witnesses and disjointness imposed
separately on the whole collection. -/
structure Offer (F : File V) (r : Rule V) where
  /-- Field of `Offer` with type `Dial F.A.C`. -/
  atSite : Dial F.A.C
  /-- Field of `Offer` with type `r.J → F.Point`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.rod_mem`, `ArithmeticIntersections.Measurements.Entropy.Literal.Offer.actor`. -/
  pts : r.J → F.Point
  placed j : (pts j).rod.y = atSite
  accepts j : r.accepts j (pts j).bundle
  response j : F.Response (pts j).rod (r.pole j) (r.entropy j)

namespace Step

variable {I : Type} [Finite I] {u : I → Bundle V}

/-- Released records plus carried ports, the stock of records in consideration
for designation or further splitting. -/
abbrev stage (s : Step u) : Quiver V s.file.A.C s.file.L := s.outputs + s.ports

/-- In budget, `expense` denotes `s.file.phi - ∑ᶠ i, (u i).file.phi`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Step.expense_eq`, `ArithmeticIntersections.Measurements.Entropy.Literal.Step.expense_zero`. -/
def expense (s : Step u) : ℝ := s.file.phi - ∑ᶠ i, (u i).file.phi

end Step

variable {special : File V → Prop}

namespace Law

/-- Any finite collection of offers. -/
structure Batch (l : Law special) (F : File V) where
  /-- Field of `Batch` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.rod_mem`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.rods`. -/
  G : Type
  [finite : Finite G]
  /-- Field of `Batch` with type `G → Rule V`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.rod_mem`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.rods`. -/
  rule : G → Rule V
  mem i : rule i ∈ l.rules
  /-- Field of `Batch` with type `(i : G) → Offer F (rule i)`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.rod_mem`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.rods`. -/
  offer : (i : G) → Offer F (rule i)

attribute [instance] Batch.finite

variable {l : Law special} {F : File V}

/-- In budget, `rods` denotes `∑ᶠ i, File.rods (b.offer i).pts`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.copy`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.rod_mem`. -/
def Batch.rods (b : l.Batch F) : Quiver V F.A.C F.L :=
  ∑ᶠ i, File.rods (b.offer i).pts

/-- In budget, `reward` denotes `∑ᶠ i, (b.rule i).reward`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.copy`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.replay`. -/
def Batch.reward (b : l.Batch F) : ℝ := ∑ᶠ i, (b.rule i).reward

/-- In budget, `Behind` denotes `∀ i j, F.Back l.rigid w ((b.offer i).pts j).rod ((b.rule i).pole j)`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Batch.copy`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Claim`. -/
def Batch.Behind (b : l.Batch F) (w : Quiver V F.A.C F.L) : Prop :=
  ∀ i j, F.Back l.rigid w ((b.offer i).pts j).rod ((b.rule i).pole j)

/-- Validity of the reward schedule: `measurements:K:terminal`. -/
def Valid (l : Law special) : Prop :=
  ∀ F, Generated special F → ∀ b : l.Batch F,
    b.rods ≤ F.q → b.Behind (F.q - b.rods) → b.reward ≤ F.phi

variable {I : Type} [Finite I] {u : I → Bundle V}

/-- Designation: disjoint terminal groups in recipe, using *new*
records as terminals; simultaneous witnesses behind, using
nonterminal new records or input ports. -/
structure Designates (s : Step u) (b : l.Batch s.file) : Prop where
  used : b.rods ≤ s.outputs
  behind : b.Behind (s.stage - b.rods)

/-- A recipe with admissible inputs and any designation. -/
structure Ticket (l : Law special) where
  /-- Field of `Ticket` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Ticket.reads`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Ticket.loc_eq`. -/
  I : Type
  [finite : Finite I]
  /-- Field of `Ticket` with type `I → Bundle V`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Ticket.reads`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Ticket.loc_eq`. -/
  u : I → Bundle V
  generated i : Generated special (u i).file
  /-- Field of `Ticket` with type `Step u`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Ticket.reads`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Ticket.loc_eq`. -/
  step : Step u
  /-- Field of `Ticket` with type `l.Batch step.file`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Ticket.leftover`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.Ticket.claim_safe`. -/
  batch : l.Batch step.file
  allowed : Designates step batch

attribute [instance] Ticket.finite

/-- `H`. -/
def Ticket.budget (t : l.Ticket) (h : Bundle V → ℝ) : ℝ :=
  (∑ᶠ i, h (t.u i)) + t.step.expense - t.batch.reward

/-- The nonterminal outputs, including retained ports. -/
def Ticket.pool (t : l.Ticket) : Quiver V t.step.file.A.C t.step.file.L :=
  t.step.stage - t.batch.rods

/-- Height inequalities, including `0 ≤ h ≤ Φ`. Stocks are bundles
with admissible file; height extended by zero on inadmissible files.
No constraint for renaming; this does **not** mean we weaken minimality
to include such a constraint or pick unintended minimal systems on presentations:
see `BudgetPrinciple.behavior`. -/
structure Feasible (l : Law special) (h : Bundle V → ℝ) : Prop where
  zero a : ¬Generated special a.file → h a = 0
  nonneg a : 0 ≤ h a
  le_phi a : Generated special a.file → h a ≤ a.file.phi
  budget_nonneg (t : l.Ticket) : 0 ≤ t.budget h

/-- In budget, `MinimalHeight` denotes `Minimal l.Feasible h`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Law.descend`, `ArithmeticIntersections.Measurements.Entropy.Literal.Law.extract`. -/
abbrev MinimalHeight (l : Law special) (h : Bundle V → ℝ) : Prop :=
  Minimal l.Feasible h

end Law

/-- A descendant desk with `n` replicas:
the old labels are jointly independent (full product range),
we have shadow certificates for each replica, exact joint
symbol, entropy multiplied by `n`; moreover per replica we preserve cold
entropy upper bounds (`File.Sends`) for each function of the port.
-/
def Replica (special : File V → Prop) (rigid : Bool) (a b : Bundle V)
    (o : Pole) (e : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ Generated special b.file ∧ b.Ready rigid o (n * e) ∧
  ∃ p : b.file.L → Fin n → a.file.L,
    Function.Surjective p ∧
    (∀ i, a.Shadow b (fun x => p x i)) ∧
    b.port.code = (⨆ i, a.port.code.pull (fun x => p x i)) ∧
    ∀ i X e', X ≤ a.port.code → a.file.Sends a.port.y X o e' →
      b.file.Sends b.port.y (X.pull (fun x => p x i)) o e'

/--
K splitting theorem, also including its minimality/renaming content.
No validity condition needed once heights assumed minimal.
-/
class BudgetPrinciple (special : File V → Prop) : Prop where
  /-- Existence for any valid reward schedule. -/
  existence (l : Law special) (ok : l.Valid) : ∃ h, l.MinimalHeight h
  /-- In fact one can descend from any feasible height. Thus if one did
  also impose an invariance under renamings (as covered by `behavior`),
  that would give exactly the same pointwise-minimal heights. -/
  descend (l : Law special) {h} (ok : l.Feasible h) : ∃ h', h' ≤ h ∧ l.MinimalHeight h'
  /-- Height invariance for mutually reproducing presentations.
  In fact: height monotonicity even under resolution restriction. -/
  behavior (l : Law special) {h} (hh : l.MinimalHeight h)
    (a b) (ha : Generated special a.file) (hb : Generated special b.file)
    (rep : a.Reproduced b) : h a ≤ h b
  /-- Any individual output is covered by budget. -/
  single (l : Law special) {h} (hh : l.MinimalHeight h)
    (t : l.Ticket) (p : t.step.file.Point) (hp : p.rod ∈ t.pool) :
    h p.bundle ≤ t.budget h
  /-- Joint splitting with replication. No joint witnesses required beyond
  those for the designation itself. -/
  split (l : Law special) {h} (hh : l.MinimalHeight h) (t : l.Ticket)
    {J : Type} [Finite J] (p : J → t.step.file.Point)
    (hp : File.rods p ≤ t.pool) (o : J → Pole) (e : J → ℝ)
    (r : ∀ j, (p j).bundle.Ready l.rigid (o j) (e j)) (keep : Option J)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : J → ℕ) (b : J → Bundle V),
      (∀ j, Replica special l.rigid (p j).bundle (b j) (o j) (e j) (n j)) ∧
      (∀ j, keep = some j → b j = (p j).bundle ∧ n j = 1) ∧
      (∑ᶠ j, h (b j) / n j) ≤ t.budget h + ε
  /-- Reward guarantee by heights of independently qualifying packets. -/
  covers (l : Law special) {h} (ok : l.Feasible h)
    {r : Rule V} (hr : r ∈ l.rules) (a : r.J → Bundle V)
    (ha : ∀ j, Generated special (a j).file)
    (ready : ∀ j, (a j).Ready l.rigid (r.pole j) (r.entropy j))
    (qualify : ∀ j, r.accepts j (a j)) :
    r.reward ≤ ∑ᶠ j, h (a j)

namespace Law
variable {F : File V}

/-- No claims. -/
def batchEmpty (l : Law special) (F : File V) : l.Batch F where
  G := Empty
  rule i := i.elim
  mem i := i.elim
  offer i := i.elim

lemma rods_batchEmpty (l : Law special) (F : File V) :
    (l.batchEmpty F).rods = 0 :=
  finsum_of_isEmpty (α := Empty) _

lemma reward_batchEmpty (l : Law special) (F : File V) :
    (l.batchEmpty F).reward = 0 :=
  finsum_of_isEmpty (α := Empty) _

/-- In particular a valid schedule has potential nonnegative. -/
lemma Valid.phi_nonneg {l : Law special} (hl : l.Valid) (hF : Generated special F) :
    0 ≤ F.phi := by
  rw [← reward_batchEmpty l F]
  apply hl _ hF
  · rw [rods_batchEmpty]; exact zero_le
  · intro i; exact Empty.elim i

variable (l : Law special) {I : Type} [Finite I] {u : I → Bundle V}

/-- No designations. -/
abbrev ticketBare (s : Step u) (g : ∀ i, Generated special (u i).file) : l.Ticket where
  I := I
  u := u
  generated := g
  step := s
  batch := l.batchEmpty _
  allowed := {
    used := by rw [rods_batchEmpty]; exact zero_le
    behind := fun i => Empty.elim i
  }

lemma budget_ticketBare (s : Step u) (g : ∀ i, Generated special (u i).file) (h) :
    (l.ticketBare s g).budget h = (∑ᶠ i, h (u i)) + s.expense := by
  unfold Ticket.budget
  rw [reward_batchEmpty, sub_zero]

end Law

/-- Corollary for ready records in one recipe, with result-`Φ` bound. -/
lemma BudgetPrinciple.shares [BudgetPrinciple special] (l : Law special)
    {h} (hh : l.MinimalHeight h)
    {I : Type} [Finite I] {u : I → Bundle V}
    (s : Step u) (g : ∀ i, Generated special (u i).file)
    {J : Type} [Finite J] (p : J → s.file.Point)
    (hp : File.rods p ≤ s.stage) (o : J → Pole) (e : J → ℝ)
    (r : ∀ j, (p j).bundle.Ready l.rigid (o j) (e j))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : J → ℕ) (b : J → Bundle V),
      (∀ j, Replica special l.rigid (p j).bundle (b j) (o j) (e j) (n j)) ∧
      (∑ᶠ j, h (b j) / n j) ≤ s.file.phi + ε := by
  have hpool : File.rods p ≤ (l.ticketBare s g).pool := by
    unfold Law.Ticket.pool
    rw [Law.rods_batchEmpty, tsub_zero]
    exact hp
  obtain ⟨n,b,rep,_,hs⟩ := BudgetPrinciple.split l hh (l.ticketBare s g) p hpool o e r none ε hε
  refine ⟨n,b,rep,hs.trans (add_le_add_left ?_ _)⟩
  rw [l.budget_ticketBare, Step.expense, add_sub_left_comm,
      add_le_iff_nonpos_right, sub_nonpos]
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => hh.1.le_phi _ (g i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
