-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.SlotsStage
public import OAI.NumberTheory.Langlands.WireSys.Translate

/-!
# The stage on restricted wires

Given a subsystem (on all neutral wires) `U`, use `W.stage U close` for its
stage on the restricted wires `W`; for `.all` this is just `U.stage close`.
Similarly for `W.translate D`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith WireSys
open scoped Ac

variable {R : Arith} [R.NeutralTensor] (W : WireClass R) (U : R.wires.Sub)

/-- In sub stage, `sys` denotes `R.wireOver W.incl`. See `FundamentalCurve.WireClass.wrap`, `FundamentalCurve.WireClass.horiz`. -/
abbrev sys : WireSys W.N := R.wireOver W.incl

/-- Construction for sub stage used in `FundamentalCurve.WireClass.wrap`, `FundamentalCurve.WireClass.horiz`. -/
def restrict : W.sys.Sub where
  mem {X} p := U.mem (X := W.toN X) p
  top {X} := U.top (X := W.toN X)
  bot {X} := U.bot (X := W.toN X)
  inf h k := U.inf h k
  sup h k := U.sup h k
  map f _ h := U.map (W.toN.map f) h
  pre f _ h := U.pre (W.toN.map f) h
  cyl Y _ _ h := U.cyl (W.toN Y) h

/-- Construction for sub stage used in `FundamentalCurve.WireClass.horiz`, `FundamentalCurve.WireClass.stage`. -/
@[instance_reducible] def arithModel : (W.restrict U).sys.ArithModel where
  R := R
  F := W.incl
  emb := (W.restrict U).incl

/-- In sub stage, `horiz` denotes `(W.arithModel U).res close`. See `FundamentalCurve.WireClass.stage`, `FundamentalCurve.WireClass.translate`. -/
abbrev horiz (close : Bool) : (W.arithModel U).Resolution := (W.arithModel U).res close

/-- Construction for sub stage used in `FundamentalCurve.WireClass.translate`. -/
@[instance_reducible] def stage (close : Bool) : HStage R W where
  H := (W.horiz U close).R
  F := (W.horiz U close).F
  realize := (W.horiz U close).realize

example : all.stage U = U.stage := rfl

variable {U}

/-- In sub stage, `wrap` denotes `⟨p.val,p.property⟩`. See `FundamentalCurve.WireClass.restrictEmb`. -/
def wrap {X} (p : U.sys.pred (W.toN X)) : (W.restrict U).sys.pred X :=
  ⟨p.val,p.property⟩

/-- In sub stage, `unwrap` denotes `⟨p.val,p.property⟩`. See `FundamentalCurve.WireClass.restrictEmb`. -/
def unwrap {X} (p : (W.restrict U).sys.pred X) : U.sys.pred (W.toN X) :=
  ⟨p.val,p.property⟩

/-- Construction for sub stage used in `FundamentalCurve.WireClass.translate`. -/
def restrictEmb {V} (f : U.sys.Emb V.sys) :
    (W.restrict U).sys.Emb (W.restrict V).sys where
  app p := W.wrap (f (W.unwrap p))
  app_top {X} := congrArg (W.wrap (X := X)) f.app_top
  app_bot {X} := congrArg (W.wrap (X := X)) f.app_bot
  app_sup p q := congrArg W.wrap (f.app_sup (W.unwrap p) (W.unwrap q))
  app_inf p q := congrArg W.wrap (f.app_inf (W.unwrap p) (W.unwrap q))
  app_map t p := congrArg W.wrap (f.app_map (W.toN.map t) (W.unwrap p))
  app_pre t p := congrArg W.wrap (f.app_pre (W.toN.map t) (W.unwrap p))
  app_cyl Y {X} p := congrArg (W.wrap (X := X ⊗ₒ Y)) (f.app_cyl (W.toN Y) (W.unwrap p))
  rk_app p := f.rk_app (W.unwrap p)

variable {G : Type} [Monoid G] (D : R.wires.SubRightAct G)

/-- In sub stage, `translate` denotes `(W.horiz D.sub close).liftEnd (W.restrictEmb (D.action.act z))`. -/
abbrev translate (close : Bool) (z : G) :
    BasedTMap (W.stage D.sub close).F (W.stage D.sub close).F :=
  (W.horiz D.sub close).liftEnd (W.restrictEmb (D.action.act z))

example : all.translate D = D.translate := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
