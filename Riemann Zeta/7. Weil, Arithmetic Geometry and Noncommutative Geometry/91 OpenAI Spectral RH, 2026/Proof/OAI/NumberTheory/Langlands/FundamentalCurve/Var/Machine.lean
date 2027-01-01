-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.TensorCoherence

/-!
# Scene shapes

A **machine** consists of anchors and pins. A pin is instantiated from a
stamp referencing certain anchors. Pins are a tensor *context*; in particular
instances may be repeated.

Both anchors and copies of a stamp need to be treated as distinct vertices
in the tape realizations. Machine embeddings guarantee this convention.
They use anchor embeddings at source shapes of each stamp.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac


/-- The two canonical embeddings into a pair shape. -/
abbrev fstA (A B : Shape) : A.pos ↪ (A.pair B).pos := ⟨Sum.inl, Sum.inl_injective⟩

/-- In machine, `sndA` denotes `⟨Sum.inr, Sum.inr_injective⟩`. See `FundamentalCurve.Var.Arc.detach`, `FundamentalCurve.Var.Arc.detached`. -/
abbrev sndA (A B : Shape) : B.pos ↪ (A.pair B).pos := ⟨Sum.inr, Sum.inr_injective⟩

/-- Data for machine with fields `root`, `Stamp`. See `FundamentalCurve.Var.pay_tote`, `FundamentalCurve.Var.Facet.run`. -/
structure Palette (N : Ac.{0}) where
  /-- Field of `Palette` with type `N`. See `FundamentalCurve.Var.Palette.tray`, `FundamentalCurve.Var.Palette.trayIso`. -/
  root : N
  /-- Field of `Palette` with type `Type`. See `FundamentalCurve.Var.Build.meter`, `FundamentalCurve.Var.Meter.check`. -/
  Stamp : Type
  /-- Field of `Palette` with type `Stamp → Shape`. See `FundamentalCurve.Var.Build.le_bar`, `FundamentalCurve.Var.Build.Coin.meet`. -/
  src : Stamp → Shape
  /-- Field of `Palette` with type `Stamp → N`. See `FundamentalCurve.Var.Desk.receipt`, `FundamentalCurve.Var.Facet.len_batch`. -/
  pay : Stamp → N

/-- Data for machine with fields `stamp`, `hook`. See `FundamentalCurve.Var.Arc.ride`, `FundamentalCurve.Var.Facet.run`. -/
structure Plug {N : Ac.{0}} (P : Palette N) (A : Shape) where
  /-- Field of `Plug` with type `P.Stamp`. See `FundamentalCurve.Var.Facet.run`, `FundamentalCurve.Var.Facet.crop`. -/
  stamp : P.Stamp
  /-- Field of `Plug` with type `(P.src stamp).pos ↪ A.pos`. See `FundamentalCurve.Var.Build.query`, `FundamentalCurve.Var.Build.le_bar`. -/
  hook : (P.src stamp).pos ↪ A.pos

/-- Cables: a context of pins, referencing shared anchors. -/
abbrev Loom {N : Ac.{0}} (P : Palette N) (A : Shape) := Ctx (Plug P A)

variable {N : Ac.{0}} {P : Palette N}
variable {A B : Shape}

/-- In machine, `cash` denotes `P.pay x.stamp`. See `FundamentalCurve.Var.Build.left`, `FundamentalCurve.Var.Build.right`. -/
abbrev Plug.cash (x : Plug P A) := P.pay x.stamp

/-- In machine, `plug` denotes `⟨x.stamp, x.hook.trans f⟩`. See `FundamentalCurve.Var.Arc.test_apply`, `FundamentalCurve.Var.Voice.Sale.fare`. -/
abbrev Plug.plug (f : A.pos ↪ B.pos) (x : Plug P A) : Plug P B :=
  ⟨x.stamp, x.hook.trans f⟩

/-- In machine, `shiftL` denotes `c.relabel (Plug.plug f)`. See `FundamentalCurve.Var.Rule.find`, `FundamentalCurve.Var.Spool.hop`. -/
abbrev shiftL (f : A.pos ↪ B.pos) (c : Loom P A) : Loom P B :=
  c.relabel (Plug.plug f)

/-- In machine, `cash` denotes `c.eval Plug.cash`. See `FundamentalCurve.Var.pay_tote`, `FundamentalCurve.Var.Rule.find`. -/
abbrev cash [Tensor N] (c : Loom P A) : N := c.eval Plug.cash

/-- Data for machine with fields `A`, `pins`. See `FundamentalCurve.Var.swap`, `FundamentalCurve.Var.wheels`. -/
structure Machine (P : Palette N) where
  /-- Field of `Machine` with type `Shape`. See `FundamentalCurve.Var.Machine.Iso.lift`, `FundamentalCurve.Var.Machine.Emb.split`. -/
  A : Shape
  /-- Field of `Machine` with type `Loom P A`. See `FundamentalCurve.Var.Machine.Emb.split`, `FundamentalCurve.Var.Machine.Iso.assoc_coh`. -/
  pins : Loom P A

/-- In machine, `tray` denotes `A.pow P.root`. See `FundamentalCurve.Var.Build.roots_good`, `FundamentalCurve.Var.Badge.along_patch`. -/
abbrev Palette.tray [Tensor N] (P : Palette N) (A : Shape) : N :=
  A.pow P.root

/-- Construction for machine used in `FundamentalCurve.Var.Machine.Iso.coh`. -/
def Palette.trayIso [Tensor N] (P : Palette N) (e : A.pos ≃ B.pos) :
    IsoA (P.tray A) (P.tray B) :=
  Ctx.Iso.coh
    (X := ⟨A, fun _ => ()⟩) (Y := ⟨B, fun _ => ()⟩)
    ⟨e, fun _ => rfl⟩ (fun _ => P.root)

namespace Machine

/-- In machine, `amb` denotes `P.tray m.A ⊗ₒ cash m.pins`. See `FundamentalCurve.Var.Machine.Iso.lift`, `FundamentalCurve.Var.Machine.braid_coh`. -/
abbrev amb [Tensor N] (m : Machine P) : N :=
  P.tray m.A ⊗ₒ cash m.pins

/-- In machine, `empty` denotes `⟨A, .one⟩`. See `FundamentalCurve.Var.Build.bind_unit`, `FundamentalCurve.Var.Build.empty_play`. -/
abbrev empty (P : Palette N) (A : Shape) : Machine P := ⟨A, .one⟩

/-- Add more pins. -/
abbrev take (m : Machine P) (c : Loom P m.A) : Machine P := ⟨m.A, .pair m.pins c⟩

/-- Add more anchors. -/
abbrev grow (m : Machine P) (f : m.A.pos ↪ A.pos) : Machine P :=
  ⟨A, shiftL f m.pins⟩

/-- Side-by-side mounting. -/
abbrev pair (m n : Machine P) : Machine P :=
  ⟨m.A.pair n.A, .pair (shiftL (fstA ..) m.pins) (shiftL (sndA ..) n.pins)⟩

/-- The natural associators. -/
def onTake [Tensor N] (m : Machine P) (c : Loom P m.A) :
    IsoA (m.amb ⊗ₒ cash c) (m.take c).amb :=
  tAssoc ..

/-- In machine, `onPair` denotes `tInterchange ..`. See `FundamentalCurve.Var.Machine.braid_coh`, `FundamentalCurve.Var.Machine.Iso.pair_coh`. -/
def onPair [Tensor N] (m n : Machine P) :
    IsoA (m.amb ⊗ₒ n.amb) (m.pair n).amb :=
  tInterchange ..

/-- Data for machine with fields `a`, `p`. See `FundamentalCurve.Var.Machine.Iso.lift`, `FundamentalCurve.Var.Machine.Emb.split`. -/
structure Emb (m n : Machine P) where
  /-- Field of `Emb` with type `m.A.pos ↪ n.A.pos`. See `FundamentalCurve.Var.Machine.Emb.split`, `FundamentalCurve.Var.Machine.Emb.panel_ext`. -/
  a : m.A.pos ↪ n.A.pos
  /-- Field of `Emb` with type `(shiftL a m.pins).Emb n.pins`. See `FundamentalCurve.Var.Arc.free_iff`, `FundamentalCurve.Var.Arc.restrict`. -/
  p : (shiftL a m.pins).Emb n.pins

/-- Data for machine with fields `a`, `p`. See `FundamentalCurve.Var.Machine.Iso.lift`, `FundamentalCurve.Var.Machine.Emb.grow_eq`. -/
structure Iso (m n : Machine P) where
  /-- Field of `Iso` with type `m.A.pos ≃ n.A.pos`. See `FundamentalCurve.Var.Build.Coin.iso`, `FundamentalCurve.Var.Build.iso_move`. -/
  a : m.A.pos ≃ n.A.pos
  /-- Field of `Iso` with type `(shiftL a.toEmbedding m.pins).Iso n.pins`. See `FundamentalCurve.Var.Build.iso_move`, `FundamentalCurve.Var.Build.iso_play`. -/
  p : (shiftL a.toEmbedding m.pins).Iso n.pins

variable {m n l : Machine P}

/-- In machine, `emb` denotes `⟨e.a.toEmbedding, e.p.emb⟩`. See `FundamentalCurve.Var.Machine.Iso.lift`, `FundamentalCurve.Var.Machine.Iso.add_coh`. -/
def Iso.emb (e : Iso m n) : Emb m n := ⟨e.a.toEmbedding, e.p.emb⟩

/-- In machine, `coh` denotes `(P.trayIso e.a).tensor (e.p.coh Plug.cash)`. See `FundamentalCurve.Var.Machine.Iso.lift`, `FundamentalCurve.Var.Machine.Iso.add_coh`. -/
def Iso.coh [Tensor N] (e : Iso m n) : IsoA m.amb n.amb :=
  (P.trayIso e.a).tensor (e.p.coh Plug.cash)

theorem Emb.ext {e f : Emb m n} (ha : ∀ i, e.a i = f.a i) (hp : ∀ i, e.p i = f.p i) : e = f := by
  cases e; cases f
  cases Function.Embedding.ext (fun i => ha i)
  cases Ctx.Emb.ext hp
  rfl

theorem Iso.ext {e f : Iso m n} (ha : ∀ i, e.a i = f.a i) (hp : ∀ i, e.p i = f.p i) : e = f := by
  cases e; cases f
  cases Equiv.ext ha
  cases Ctx.Iso.ext hp
  rfl

/-- In machine, `refl` denotes `⟨Equiv.refl _, .refl _⟩`. See `FundamentalCurve.Var.Machine.Iso.refl_coh`, `FundamentalCurve.Var.Machine.Iso.symm_trans`. -/
def Iso.refl (m : Machine P) : Iso m m := ⟨Equiv.refl _, .refl _⟩

/-- In machine, `refl` denotes `(Iso.refl m).emb`. See `FundamentalCurve.Var.Arc.mass_eq`, `FundamentalCurve.Var.Arc.weight_eq`. -/
def Emb.refl (m : Machine P) : Emb m m := (Iso.refl m).emb

/-- In machine, `trans` denotes `⟨e.a.trans f.a, (e.p.relabel (Plug.plug f.a)).trans f.p⟩`. See `FundamentalCurve.Var.Machine.Emb.split`, `FundamentalCurve.Var.Machine.Emb.grow_eq`. -/
def Emb.trans (e : Emb m n) (f : Emb n l) : Emb m l :=
  ⟨e.a.trans f.a, (e.p.relabel (Plug.plug f.a)).trans f.p⟩

/-- In machine, `trans` denotes `⟨e.a.trans f.a, (e.p.relabel (Plug.plug f.a.toEmbedding)).trans f.p⟩`. See `FundamentalCurve.Var.Machine.Iso.trans_coh`, `FundamentalCurve.Var.Machine.Iso.symm_trans`. -/
def Iso.trans (e : Iso m n) (f : Iso n l) : Iso m l :=
  ⟨e.a.trans f.a, (e.p.relabel (Plug.plug f.a.toEmbedding)).trans f.p⟩

/-- Construction for machine used in `FundamentalCurve.Var.Machine.Iso.symm_trans`, `FundamentalCurve.Var.Machine.Iso.trans_symm`. -/
def Iso.symm (e : Iso m n) : Iso n m where
  a := e.a.symm
  p := ⟨e.p.equiv.symm, fun i => by
    change _ = Plug.plug _ (n.pins.lab i)
    rw [← e.p.symm.lab i]
    let j := e.p.equiv.symm i
    change _ = Plug.plug (e.a.toEmbedding.trans e.a.symm.toEmbedding) (m.pins.lab j)
    rw [show e.a.toEmbedding.trans e.a.symm.toEmbedding = .refl _ from
      Function.Embedding.ext (fun k => e.a.symm_apply_apply k)]
    rfl⟩

/-- In machine, `take` denotes `⟨.refl _, .inl ..⟩`. See `FundamentalCurve.Var.Arc.detached`, `FundamentalCurve.Var.Arc.scroll_keeps`. -/
def Emb.take (m : Machine P) (c : Loom P m.A) : Emb m (m.take c) :=
  ⟨.refl _, .inl ..⟩

/-- In machine, `left` denotes `⟨fstA .., .inl ..⟩`. See `FundamentalCurve.Var.Machine.Emb.grow_eq`, `FundamentalCurve.Var.Machine.Emb.left_pair`. -/
def Emb.left (m n : Machine P) : Emb m (m.pair n) :=
  ⟨fstA .., .inl ..⟩

/-- In machine, `right` denotes `⟨sndA .., .inr ..⟩`. See `FundamentalCurve.Var.Machine.Emb.right_pair`, `FundamentalCurve.Var.Book.right`. -/
def Emb.right (m n : Machine P) : Emb n (m.pair n) :=
  ⟨sndA .., .inr ..⟩

end Machine
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
