-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Specialize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.DeskBasic

/-!
# Stock cards

A card stores an offer with instructions to reproduce it at
other placements (the meter for time and labels on the racks
for horizontal positions). It sums to a voucher. We show
here that desk offers can be coded in this way, on any specialization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C]
variable {P Q S H : Type} {K : Label I}
variable {D : Tensor.OnStamp (Tensor.stamp C)} {k : Kit C} {k' : Kit D.cat}

/-- A world with clock and kit fixed. -/
structure Session (t : Timer I) [QLinear C] (k : Kit C) (H : Type) [Zero H] where
  /-- Field of `Session` with type `Gap H`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Session.w`. -/
  g : Gap H
  /-- Field of `Session` with type `Deck I C H`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Neutral.extract`, `ArithmeticIntersections.Measurements.Directed.Pricing.Session.w`. -/
  b : Deck I C H
  law : b.Law t k
  wire : b.WireLaw t k g.d

/-- In cards, `w` denotes `⟨t,k,σ.g,σ.b,σ.law,σ.wire⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Handle.extract`, `ArithmeticIntersections.Measurements.Directed.Pricing.JobCard.extract`. -/
abbrev Session.w [QLinear C] [Zero H] {t : Timer I} (σ : Session t k H) : World I C H :=
  ⟨t,k,σ.g,σ.b,σ.law,σ.wire⟩

/-- Data for cards with fields `offer`, `meter`. See `ArithmeticIntersections.Measurements.Directed.Pricing.DeskCard.pair`, `ArithmeticIntersections.Measurements.Directed.Pricing.Card.Firm.pair`. -/
structure Card (C : Ac.{0}) [Tensor C] (P Q S : Type) (K : Label I) where
  /-- Field of `Card` with type `Offer C (Option S) K`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Neutral.of_cards`, `ArithmeticIntersections.Measurements.Directed.Pricing.Card.Firm`. -/
  offer : Offer C (Option S) K
  /-- Field of `Card` with type `Schedule P Q S →ₗ[ℝ] ℝ`. See `ArithmeticIntersections.Measurements.Directed.Pricing.JobCard.shift_make`, `ArithmeticIntersections.Measurements.Directed.Pricing.Card.pair`. -/
  meter : Schedule P Q S →ₗ[ℝ] ℝ

namespace Card

/-- In cards, `pair` denotes `⟨x.offer.pair y.offer,x.meter+y.meter⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Card.Firm.pair`, `ArithmeticIntersections.Measurements.Directed.Pricing.Card.shift_pair`. -/
abbrev pair (x y : Card C P Q S K) : Card C P Q S K :=
  ⟨x.offer.pair y.offer,x.meter+y.meter⟩

/-- In cards, `voucher` denotes `⟨x.offer.src,x.offer.tgt,x.offer.total,x.meter⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Card.voucher_shift`, `ArithmeticIntersections.Measurements.Directed.Pricing.Neutral.of_cards`. -/
abbrev voucher (x : Card C P Q S K) : Voucher C I P Q S :=
  ⟨x.offer.src,x.offer.tgt,x.offer.total,x.meter⟩

/-- In cards, `shift` denotes `⟨x.offer.shift φ,x.meter⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Card.shift_pair`, `ArithmeticIntersections.Measurements.Directed.Pricing.Card.voucher_shift`. -/
abbrev shift (x : Card C P Q S K) (φ : Shift k k') : Card D.cat P Q S K :=
  ⟨x.offer.shift φ,x.meter⟩

lemma voucher_shift (x : Card C P Q S K) (φ : Shift k k') :
    x.voucher.shift φ = (x.shift φ).voucher :=
  congrArg (Voucher.mk _ _ · _) (x.offer.total_shift φ)

lemma shift_pair (x y : Card C P Q S K) (φ : Shift k k') :
    (x.pair y).shift φ = (x.shift φ).pair (y.shift φ) :=
  congrArg (mk · _) (x.offer.shift_pair φ y.offer)

/-- Construction for cards used in `ArithmeticIntersections.Measurements.Directed.Pricing.Card.readout`. -/
abbrev seat [Zero H] (x : Card C P Q S K) (s : Seating P Q S H) : Offer C H K :=
  ⟨{ x.offer.toTray.place s.paint s.across0 with bill := x.meter s.times },x.offer.run⟩

/-- In cards, `readout` denotes `(x.shift φ).seat s`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Card.readout_pair`, `ArithmeticIntersections.Measurements.Directed.Pricing.JobCard.extract`. -/
abbrev readout [Zero H] (x : Card C P Q S K) (φ : Shift k k') (s : Seating P Q S H) :=
  (x.shift φ).seat s

lemma readout_pair [Zero H] (x y : Card C P Q S K) (φ : Shift k k') (s : Seating P Q S H) :
    (x.pair y).readout φ s = (x.readout φ s).pair (y.readout φ s) :=
  congrArg (seat · s) (x.shift_pair y φ)

/-- Legal after specializing, whether there is an actual deck or not. -/
def Firm (t : Timer I) (k : Kit C) (x : Card C P Q S K) : Prop :=
  ∀ ⦃D : Tensor.OnStamp (Tensor.stamp C)⦄ [QLinear D.cat] {k' : Kit D.cat} (φ : Shift k k'),
    (x.shift φ).offer.Legal t k'

lemma Firm.pair {t : Timer I} {x y : Card C P Q S K} (a : x.Firm t k) (b : y.Firm t k) :
    (x.pair y).Firm t k := by
  intro _ _ _ φ
  rw [shift_pair]
  exact (a φ).pair (b φ)

end Card

variable {t : Timer I} [Zero H] {R : Label I}

/-- Clock position of a site; at none (root) use zero. -/
abbrev dial (j : Option S) : Schedule P Q S →ₗ[ℝ] ℝ :=
  j.elim 0 fun i =>
    (LinearMap.proj i).comp ((LinearMap.snd ..).comp (LinearMap.snd ..))

/-- In cards, `location` denotes `(s.across0 j,dial j s.times)`. See `ArithmeticIntersections.Measurements.Directed.Pricing.DeskCard.extract`, `ArithmeticIntersections.Measurements.Directed.Pricing.game`. -/
abbrev location (s : Seating P Q S H) (j : Option S) : H × ℝ :=
  (s.across0 j,dial j s.times)

/-- Card holds a reusable desk offer; also its entries are free and racks bare. -/
structure DeskCard (t : Timer I) (k : Kit C) (E : Desk (Option S) K)
    (x : Card C P Q S (R ×ₗ K)) : Prop where
  firm : x.Firm t k
  bare : x.offer.src.Bare ∧ x.offer.tgt.Bare
  free : ∀ i l, k.Free (x.offer.run i l)
  replay {D : Tensor.OnStamp (Tensor.stamp C)} [QLinear D.cat] {k' : Kit D.cat}
      (φ : Shift k k') {H : Type} [Zero H] (σ : Session t k' H) (s : Seating P Q S H) :
    ((E.place (location s)).play σ.w).permits (x.readout φ s)

namespace DeskCard

lemma pair {E F : Desk (Option S) K} {x y : Card C P Q S (R ×ₗ K)}
    (a : DeskCard t k E x) (b : DeskCard t k F y) :
    DeskCard t k (E.pair F) (x.pair y) where
  firm := a.firm.pair b.firm
  bare := ⟨⟨a.bare.1,b.bare.1⟩,⟨a.bare.2,b.bare.2⟩⟩
  free i l := (a.free i l).tensor (b.free i l)
  replay φ _ _ σ s := by
    rw [Card.readout_pair]
    exact (a.replay φ σ s).mul (b.replay φ σ s)

/-- In cards, `blank` denotes `⟨.one,0⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.DeskCard.one`, `ArithmeticIntersections.Measurements.Directed.Pricing.DeskCard.shift_blank`. -/
abbrev blank : Card C P Q S (R ×ₗ K) :=
  ⟨.one,0⟩

lemma shift_blank (φ : Shift k k') :
    (blank : Card C P Q S (R ×ₗ K)).shift φ = blank :=
  congrArg (Card.mk · _) (Offer.shift_one φ)

lemma one : DeskCard t k .one (blank : Card C P Q S (R ×ₗ K)) where
  firm := by
    intro _ _ _ φ
    rw [shift_blank]
    exact Offer.legal_one
  bare := ⟨trivial,trivial⟩
  free _ _ := k.free_id _
  replay φ _ _ σ s := by rw [Card.readout,shift_blank]; rfl

variable [QLinear C]

/-- In cards, `leafCard` denotes `⟨a.offer C (j,0),(dial j).smulRight a.rate⟩`. See `ArithmeticIntersections.Measurements.Directed.Pricing.DeskCard.leaf`, `ArithmeticIntersections.Measurements.Directed.Pricing.DeskCard.shift_leaf`. -/
abbrev leafCard (a : Gate R K) (j : Option S) : Card C P Q S (R ×ₗ K) :=
  ⟨a.offer C (j,0),(dial j).smulRight a.rate⟩

lemma shift_leaf [QLinear D.cat] (φ : Shift k k') (a : Gate R K) (j : Option S) :
    (leafCard (P := P) (Q := Q) a j).shift φ = leafCard a j :=
  congrArg (Card.mk · _) (shift_gate φ a _)

lemma leaf {a : Gate R K} (j : Option S) {p} (h : a.Valid t) (r : a.Reads p) :
    DeskCard t k (.leaf j p) (leafCard (P := P) (Q := Q) a j) where
  firm := by
    intro _ _ _ φ
    rw [shift_leaf]
    exact h.legal _ _
  bare := ⟨trivial,trivial⟩
  free _ _ := k.free_mat ..
  replay φ _ _ σ s := by
    rw [Card.readout,shift_leaf]
    exact agent_permits (w := σ.w) (x := location s j) h r

/-- Extracting a reusable desk card from one desk offer. -/
lemma extract [QLinear D.cat] (φ : Shift k k') (σ : Session t k' H) (s : Seating P Q S H)
    (E : Desk (Option S) K) {o : Offer D.cat H (R ×ₗ K)}
    (h : ((E.place (location s)).play σ.w).permits o) :
    ∃ x, DeskCard t k E x ∧ x.readout φ s = o := by
  induction E using Desk.induction generalizing o with
  | one =>
    cases h
    exact ⟨_,one,by rw [Card.readout,shift_blank]; rfl⟩
  | leaf =>
    obtain ⟨_,a,b,rfl⟩ := h
    exact ⟨_,leaf _ a b,by rw [Card.readout,shift_leaf]; rfl⟩
  | pair _ _ a b =>
    obtain ⟨_,_,p,q,rfl⟩ := h
    obtain ⟨_,u,rfl⟩ := a p
    obtain ⟨_,v,rfl⟩ := b q
    exact ⟨_,u.pair v,Card.readout_pair ..⟩

end DeskCard

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
