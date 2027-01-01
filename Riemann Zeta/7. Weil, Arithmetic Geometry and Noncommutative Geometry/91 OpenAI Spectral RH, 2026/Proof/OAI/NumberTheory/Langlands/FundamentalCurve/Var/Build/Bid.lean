-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Pulse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.IssueCheck


/-!
# Price request and fresh cell board
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}

/-- Data for bid with fields including `pulse`, `live`. See `FundamentalCurve.Var.Build.Bid.fit`, `FundamentalCurve.Var.Build.Bid.win`. -/
structure Bid (T : System t) (A : Shape) where
  /-- Field of `Bid` with type `Pulse T A`. See `FundamentalCurve.Var.Build.Bid.approx`, `FundamentalCurve.Var.Build.Bid.prices`. -/
  pulse : Pulse T A
  live : pulse.live = true
  /-- Field of `Bid` with type `ℝ`. See `FundamentalCurve.Var.Build.Bid.approx`, `FundamentalCurve.Var.Build.Bid.prices`. -/
  k : ℝ
  /-- Field of `Bid` with type `ℝ`. See `FundamentalCurve.Var.Build.Bid.yield`, `FundamentalCurve.Var.Build.Bid.approx`. -/
  v : ℝ
  low : k ≤ v
  pos : 0 < v

variable {A : Shape}

namespace Bid
variable (b : Bid T A)

/-- In bid, `chip` denotes `mintActive (b.pulse.grows b.live) b.low b.pos`. See `FundamentalCurve.Var.Build.Bid.fit`, `FundamentalCurve.Var.Build.Bid.yield`. -/
@[instance_reducible]
def chip := mintActive (b.pulse.grows b.live) b.low b.pos
/-- In bid, `w` denotes `b.chip.w`. See `FundamentalCurve.Var.Build.Bid.grows`, `FundamentalCurve.Var.Build.Bid.start`. -/
abbrev w := b.chip.w

lemma grows : Tendsto b.w later atTop := mint_grows (b.pulse.grows b.live) _

lemma yield : YieldFull T b.chip.layout b.v := by
  simpa [chip,mintActive] using b.chip.full_single rfl rfl b.grows

/-- In bid, `cell` denotes `(T.d i).cell (b.w i)`. See `FundamentalCurve.Var.Build.Bid.neat`, `FundamentalCurve.Var.Build.Bid.Win.audit`. -/
abbrev cell (i) := (T.d i).cell (b.w i)
/-- In bid, `slat` denotes `cellSlat (T.d i) (b.chip.pos i)`. See `FundamentalCurve.Var.Build.Bid.fit`, `FundamentalCurve.Var.Build.Bid.bill_eq`. -/
abbrev slat (i) := cellSlat (T.d i) (b.chip.pos i)
/-- In bid, `kraw` denotes `(T.d i).ker (b.w i) b.chip.full`. -/
abbrev kraw (i) := (T.d i).ker (b.w i) b.chip.full

lemma neat (i) : (b.cell i).Neutral := (T.deal i).neutral (b.chip.pos i)

lemma bill_eq (i) (r : Tickets) :
    bill (fun _ : Unit ↦ b.slat i) (fun _ ↦ r) = (T.d i).ker (b.w i) (r 0) := by
  simp [bill, slat, cellSlat, Tile.kern, Tile.root]
  exact Ctx.Emb.insertA_refl ..

lemma fit (i) :
    Fits (fun _ : Unit ↦ b.slat i) (fun _ ↦ b.chip.layout i) :=
  (Blank.single (T.deal i).toClear (b.chip.pos i)).fits _

variable [Serre.Available.{0}]

/-- Data for bid with fields including `cash`, `pay`. See `FundamentalCurve.Var.Build.Bid.win`, `FundamentalCurve.Var.Build.Bid.Win.audit`. -/
structure Win where
  /-- Field of `Win` with type `World R clock`. See `FundamentalCurve.Var.Build.Bid.Win.audit`, `FundamentalCurve.Var.Build.Bid.Win.image`. -/
  cash : World R clock
  /-- Field of `Win` with type `Tick) : Mor (b.cell i).space.gen (gen cash i)`. See `FundamentalCurve.Var.Build.Bid.Win.audit`, `FundamentalCurve.Var.Build.Bid.Win.route_eq`. -/
  pay (i : Tick) : Mor (b.cell i).space.gen (gen cash i)
  epi i : (pay i).Epic
  int i : (b.cell i).space.Integral (R.ofN (cash.rep i)) (pay i)
  ker i : (pay i).ker = b.kraw i

lemma win : Nonempty b.Win := by
  choose S h using fun i ↦
    (R.exists_sub_nGen_iff (b.neat i).space.inN (b.kraw i)).mpr
      ((T.deal i).clear (b.chip.pos i) _)
  let f i := R.nGen.map (S i).proj
  have epi i : (f i).Epic := R.exact_nGen.map_epic (S i).proj_epic
  have ker i : (f i).ker = b.kraw i :=
    (R.exact_nGen.sub_eq_ker_proj _).symm.trans (h i)
  refine ⟨⟨(plan R clock).obj _ ?_, f, epi, fun i ↦ ⟨(S i).proj,rfl⟩, ker⟩⟩
  refine ⟨b.v + 1, ?_⟩
  filter_upwards [b.yield.eventually (ge_mem_nhds (lt_add_one _))] with i l
  apply le_trans _ l
  change len R.G (R.nGen (S i).quot) ≤ _
  rw [← codim_epic (epi i),ker]
  simpa [b.bill_eq] using! ((b.fit i).codim_bill (fun _ ↦ (b.chip.layout i).all)).le

namespace Win
variable [Ready t] {b} (w : b.Win)

/-- In bid, `board` denotes `⟨⟨fun i ↦ ⟨_,b.neat i,w.pay i,w.epi i,w.int i⟩⟩,fun i _ ↦ b.slat i⟩`. See `FundamentalCurve.Var.Build.Bid.Win.facing`, `FundamentalCurve.Var.Build.Bid.Win.receipt`. -/
@[instance_reducible]
def board : Board T.d Unit w.cash :=
  ⟨⟨fun i ↦ ⟨_,b.neat i,w.pay i,w.epi i,w.int i⟩⟩,fun i _ ↦ b.slat i⟩

/-- In bid, `slot` denotes `⟨w.cash, w.board, b.fit, fun i ↦ (w.ker i).trans (b.bill_eq i (b.chip.layout i).all).symm⟩`. See `FundamentalCurve.Var.Build.Bid.Win.stamp`. -/
@[instance_reducible]
def slot : Stock T b.chip.layout :=
  ⟨w.cash, w.board, b.fit,
    fun i ↦ (w.ker i).trans (b.bill_eq i (b.chip.layout i).all).symm⟩

/-- In bid, `stamp` denotes `⟨A,⟨b.chip,w.slot⟩,zero_lt_one, fun e ↦ Bool.noConfusion e,fun _ ↦ ⟨rfl,b.grows,_,rfl⟩⟩`. See `FundamentalCurve.Var.Build.Bid.Win.receipt`, `FundamentalCurve.Var.Build.Bid.Win.audit_window`. -/
@[instance_reducible]
def stamp : Stamp T :=
  ⟨A,⟨b.chip,w.slot⟩,zero_lt_one,
    fun e ↦ Bool.noConfusion e,fun _ ↦ ⟨rfl,b.grows,_,rfl⟩⟩

/-- In bid, `pin` denotes `⟨w.stamp,.refl _⟩`. See `FundamentalCurve.Var.Build.Bid.Win.length`, `FundamentalCurve.Var.Build.Bid.Win.recording`. -/
@[instance_reducible]
def pin : Plug (palette T) A := ⟨w.stamp,.refl _⟩

lemma length : len _ w.pin.cash = b.v := w.slot.length b.yield

end Win
end Bid
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
