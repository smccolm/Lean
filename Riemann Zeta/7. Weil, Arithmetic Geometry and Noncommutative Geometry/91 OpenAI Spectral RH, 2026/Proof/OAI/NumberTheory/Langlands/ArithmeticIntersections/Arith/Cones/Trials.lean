-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodFiber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deck
import OAI.NumberTheory.Langlands.AF.Resolves.Lift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftBundle

/-!
# Cones of partial families: trials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


namespace Cones

open Filter CategoryTheory.Langlands.Aud

/-- Data for trials with fields including `T`, `full`. See `ArithmeticIntersections.Arith.Cones.split`, `ArithmeticIntersections.Arith.Cones.strip`. -/
structure Trial (U : UFrame I) {R : I → Arith} (a : ∀ i, Deck (R i)) where
  /-- Field of `Trial` with type `Arith`. See `ArithmeticIntersections.Arith.Cones.Trial.ui`, `ArithmeticIntersections.Arith.Cones.Trial.good`. -/
  T : Arith
  full : Full T
  trim : Trimmed T
  /-- Field of `Trial` with type `Deck T`. See `ArithmeticIntersections.Arith.Cones.Jury.pin`, `ArithmeticIntersections.Arith.Cones.ballot_g`. -/
  deck : Deck T
  /-- Field of `Trial` with type `I → Prop`. See `ArithmeticIntersections.Arith.Cones.Trial.good`, `ArithmeticIntersections.Arith.Cones.Trial.patch_eq`. -/
  p : I → Prop
  large : ∀ᶠ i in U.f, p i
  /-- Field of `Trial` with type `∀ i, p i → Map T (R i)`. See `ArithmeticIntersections.Arith.Cones.Trial.good`, `ArithmeticIntersections.Arith.Cones.Trial.patch_eq`. -/
  m : ∀ i, p i → Map T (R i)
  strong i h : (m i h).Strong
  card i h : (m i h).Decked deck (a i)

attribute [instance] Trial.full Trial.trim

namespace Trial

variable {S T : Arith}

/-- Data for trials with fields `bundle`, `arrow`. See `ArithmeticIntersections.Arith.Cones.Trial.patch_eq`, `ArithmeticIntersections.Arith.Cones.Trial.patch`. -/
structure Patch (S T : Arith) where
  /-- Field of `Patch` with type `S.Bundle → T.Bundle`. See `ArithmeticIntersections.Arith.Cones.Trial.bundle`. -/
  bundle : S.Bundle → T.Bundle
  /-- Field of `Patch` with type `S.Bundle) : Mor A.obj B.obj → Mor (bundle A).obj (bundle B).obj`. See `ArithmeticIntersections.Arith.Cones.Jury.mor`, `ArithmeticIntersections.Arith.Cones.Jury.basemap`. -/
  arrow (A B : S.Bundle) : Mor A.obj B.obj → Mor (bundle A).obj (bundle B).obj
  /-- Field of `Patch` with type `S.Bundle) : A.Cut → (bundle A).Cut`. See `ArithmeticIntersections.Arith.Cones.Jury.cut`, `ArithmeticIntersections.Arith.Cones.Jury.cut_range`. -/
  cut (A : S.Bundle) : A.Cut → (bundle A).Cut

/-- In trials, `fromMap` denotes `⟨m.bundle,fun _ _ => m.c.map,fun _ => m.g.sub⟩`. See `ArithmeticIntersections.Arith.Cones.Trial.patch_eq`, `ArithmeticIntersections.Arith.Cones.Trial.patch`. -/
@[instance_reducible]
def Patch.fromMap (m : Map S T) : Patch S T :=
  ⟨m.bundle,fun _ _ => m.c.map,fun _ => m.g.sub⟩

instance : Nonempty (Patch S T) := ⟨⟨fun _ => 0,fun _ _ _ => 0,fun _ _ => ⊥⟩⟩

variable {a : ∀ i, Deck (R i)} (r : Trial U a)

open Classical in
/-- In trials, `patch` denotes `if h : r.p i then .fromMap (r.m i h) else ofNonempty`. See `ArithmeticIntersections.Arith.Cones.Trial.patch_eq`, `ArithmeticIntersections.Arith.Cones.Jury.cut`. -/
def patch (i) : Patch r.T (R i) :=
  if h : r.p i then .fromMap (r.m i h) else ofNonempty

theorem patch_eq i (h : r.p i) : r.patch i = .fromMap (r.m i h) :=
  dite_eq_left h

/-- In trials, `bundle` denotes `(r.patch i).bundle A`. See `ArithmeticIntersections.Arith.Cones.Trial.ui`, `ArithmeticIntersections.Arith.Cones.Jury.cut`. -/
abbrev bundle (A : r.T.Bundle) (i) := (r.patch i).bundle A

theorem ui (A : r.T.Bundle) : UI U (r.bundle A) := by
  refine (UI.const U A).congr (r.large.mono fun i h => ?_)
  unfold bundle
  rw [r.patch_eq i h]
  exact ⟨(r.m i h).rank_eq _,(r.m i h).deg_eq _,funext (r.strong i h A [])⟩

theorem good (X : r.T.C) {x : ∀ i, (R i).C}
    (h : ∀ᶠ i in U.f, ∀ k, x i = (r.m i k).c X) : Good U x := by
  obtain ⟨B,p,hp⟩ := r.T.resolves_obj.cover X
  obtain ⟨A,f,hs⟩ := r.T.resolves_obj.present hp
  refine ⟨_,_, r.ui A,r.ui B, ?_⟩
  filter_upwards [h,r.large] with i e k
  unfold bundle
  rw [e k, r.patch_eq i k]
  exact ⟨_,_, (r.m i k).exactC hs⟩

end Trial

namespace Regular

open CategoryTheory.Langlands

variable {p q : I → Prop} {C : I → Ac}

open Classical in
/-- In trials, `tuple` denotes `epsilon (fun z => ∀ᶠ i in U.f, ∀ h, z i = x i h)`. See `ArithmeticIntersections.Arith.Cones.Regular.tuple_eq`, `ArithmeticIntersections.Arith.Cones.Regular.seat_congr`. -/
def tuple (U : UFrame I) (x : ∀ i, p i → C i) : ∀ i, C i :=
  epsilon (fun z => ∀ᶠ i in U.f, ∀ h, z i = x i h)

theorem tuple_eq (U : UFrame I) (x : ∀ i, p i → C i) :
    ∀ᶠ i in U.f, ∀ h, tuple U x i = x i h := by
  classical
  have ex : ∃ z : ∀ i, C i, ∀ᶠ i in U.f, ∀ h, z i = x i h :=
    ⟨fun i => if h : p i then x i h else 0,.of_forall fun i h => dite_eq_left h⟩
  exact Classical.epsilon_spec ex

theorem tuple_congr {x : ∀ i, p i → C i} {y : ∀ i, q i → C i}
    (e : ∀ᶠ i in U.f, ∃ h k, x i h = y i k) :
    tuple U x = tuple U y := by
  unfold tuple
  refine congrArg _ (funext fun z => propext (eventually_congr ?_))
  filter_upwards [e] with i hi
  obtain ⟨h,k,t⟩ := hi
  exact ⟨fun u _ => (u h).trans t,fun u _ => (u k).trans t.symm⟩

theorem seat_congr [∀ i, Tensor (C i)] {D : Ac} [Tensor D]
    {M : Aud U.f C D}
    {x : ∀ i, p i → C i} {y : ∀ i, q i → C i}
    {hx : M.s.mem (tuple U x)} {hy : M.s.mem (tuple U y)}
    (e : ∀ᶠ i in U.f, ∃ h k, x i h = y i k) :
    M.seat ⟨_,hx⟩ = M.seat ⟨_,hy⟩ :=
  congrArg M.seat (Subtype.ext (tuple_congr e))

end Regular

/-- Data for trials with fields `model`, `q`. See `ArithmeticIntersections.Arith.Cones.strip`, `ArithmeticIntersections.Arith.Cones.obj_eq`. -/
structure Jury [Serre.Available.{0}] {L : Arith} (l : ALim U R (Map.id L)) where
  /-- Field of `Jury` with type `GoodModel l.pass`. See `ArithmeticIntersections.Arith.Cones.Jury.x_eq`, `ArithmeticIntersections.Arith.Cones.Jury.calls`. -/
  model : GoodModel l.pass
  /-- Field of `Jury` with type `model.aud.Square l.aud (fun i => (R i).ηT) L.ηT`. See `ArithmeticIntersections.Arith.Cones.Jury.fiber`, `ArithmeticIntersections.Arith.Cones.Jury.fiber_ex`. -/
  q : model.aud.Square l.aud (fun i => (R i).ηT) L.ηT

namespace Jury

variable [Serre.Available.{0}] {L : Arith} {l : ALim U R (Map.id L)}
  {a : ∀ i, Deck (R i)}
  (j : Jury l) (r s : Trial U a)

/-- Construction for trials used in `ArithmeticIntersections.Arith.Cones.Jury.C`, `ArithmeticIntersections.Arith.Cones.Jury.x`. -/
@[instance_reducible]
def cPencil : Pencil j.model.aud (fun i h => (r.m i h).cT) where
  large := r.large
  seat X := j.model.aud.seat ⟨_, r.good X (Regular.tuple_eq U _)⟩
  calls _ := Regular.tuple_eq U _

/-- Construction for trials used in `ArithmeticIntersections.Arith.Cones.Jury.G`, `ArithmeticIntersections.Arith.Cones.Jury.y`. -/
@[instance_reducible]
def gPencil (_ : Jury l) (r : Trial U a) : Pencil l.aud (fun i h => (r.m i h).gT) where
  large := r.large
  seat X := l.aud.seat ⟨Regular.tuple U (fun i h => (r.m i h).g X),
    r.T.rank X, by
      filter_upwards [Regular.tuple_eq U (fun i h => (r.m i h).g X),r.large] with i k h
      rw [k h]; exact (r.m i h).rank_eq X |>.le⟩
  calls _ := Regular.tuple_eq U _

/-- In trials, `x` denotes `(j.cPencil r).seat`. See `ArithmeticIntersections.Arith.Cones.Jury.pin`, `ArithmeticIntersections.Arith.Cones.Jury.x_eq`. -/
abbrev x := (j.cPencil r).seat

/-- In trials, `y` denotes `(j.gPencil r).seat`. See `ArithmeticIntersections.Arith.Cones.Jury.pin`, `ArithmeticIntersections.Arith.Cones.Jury.y_eq`. -/
abbrev y := (j.gPencil r).seat

theorem x_eq {X : r.T.C} {Y : s.T.C}
    (e : ∀ᶠ i in U.f, ∃ h k, (r.m i h).c X = (s.m i k).c Y) :
    j.x r X = j.x s Y :=
  Regular.seat_congr e

theorem y_eq {X : r.T.G} {Y : s.T.G}
    (e : ∀ᶠ i in U.f, ∃ h k, (r.m i h).g X = (s.m i k).g Y) :
    j.y r X = j.y s Y :=
  Regular.seat_congr e

theorem fiber_ex (X : r.T.C) :
    ∃ e : IsoA (L.η (j.x r X).out) (j.y r (r.T.η X)).out,
       (j.q.carry (j.x r X)).Holds (j.y r (r.T.η X)) r.p
         (fun i h => ((r.m i h).fiber.app X).hom) e.hom ∧
       (j.y r (r.T.η X)).Holds (j.q.carry (j.x r X)) r.p
         (fun i h => ((r.m i h).fiber.app X).inv) e.inv :=
  (j.q.calls ((j.cPencil r).calls X)).iso ((j.gPencil r).calls _) r.large
    (fun i h => (r.m i h).fiber.app X)

/-- In trials, `fib` denotes `(j.fiber_ex r X).choose`. See `ArithmeticIntersections.Arith.Cones.Jury.fiber`, `ArithmeticIntersections.Arith.Cones.Jury.fiber_mul`. -/
def fib (X : r.T.C) := (j.fiber_ex r X).choose

theorem fiber (X : r.T.C) :
    (j.q.carry (j.x r X)).Holds (j.y r (r.T.η X)) r.p
      (fun i h => ((r.m i h).fiber.app X).hom) (j.fib r X).hom :=
  (j.fiber_ex r X).choose_spec.1

/-- In trials, `C` denotes `(j.cPencil r).pack`. See `ArithmeticIntersections.Arith.Cones.Jury.deg`, `ArithmeticIntersections.Arith.Cones.Jury.bundle`. -/
abbrev C := (j.cPencil r).pack
/-- In trials, `G` denotes `(j.gPencil r).pack`. See `ArithmeticIntersections.Arith.Cones.Jury.rank`, `ArithmeticIntersections.Arith.Cones.Jury.exactG`. -/
abbrev G := (j.gPencil r).pack

/-- Construction for trials used in `ArithmeticIntersections.Arith.Cones.Jury.vote`. -/
@[instance_reducible]
def fiberAI : AI ((j.C r).toAF.seq L.η) (r.T.η.seq (j.G r).toAF) where
  app := j.fib r
  natural f := ((j.q.arrow ((j.cPencil r).arrow f)).seq (j.fiber r _)).uniq r.large
    ((j.fiber r _).seq ((j.gPencil r).arrow (r.T.η.map f)))
    (fun i h => (r.m i h).fiber.natural f)

theorem fiber_mul (X Y : r.T.C) :
    (L.ηT.mul _ _).hom ≫ₐ L.η.map ((j.C r).mul X Y).hom ≫ₐ (j.fib r _).hom =
    (j.fib r X).hom ⊗ₐ (j.fib r Y).hom ≫ₐ
      ((j.G r).mul _ _).hom ≫ₐ (j.G r).map (r.T.ηT.mul X Y).hom :=
  let c := j.cPencil r
  let g := j.gPencil r
  ((j.q.tensor (c.calls X) (c.calls Y)).seq
   ((j.q.arrow (c.tensorator X Y)).seq (j.fiber r _))).uniq r.large
   (((j.fiber r X).tensor (j.fiber r Y)).seq
     ((g.tensorator _ _).seq (g.arrow (r.T.ηT.mul X Y).hom)))
   (fun i h => (r.m i h).fiber_mul X Y)

theorem fiber_unit :
    L.ηT.unit.hom ≫ₐ L.η.map (j.C r).unit.hom ≫ₐ (j.fib r _).hom =
    (j.G r).unit.hom ≫ₐ (j.G r).map r.T.ηT.unit.hom :=
  ((j.q.unit r.p).seq ((j.q.arrow (j.cPencil r).unitor).seq (j.fiber r _))).uniq r.large
    ((j.gPencil r).unitor.seq ((j.gPencil r).arrow _)) (fun i h => (r.m i h).fiber_unit)

theorem exactC : (j.C r).toAF.Exact :=
  (j.cPencil r).exact (fun i h => (r.m i h).exactC) j.model.ses

theorem exactG : (j.G r).toAF.Exact :=
  (j.gPencil r).exact (fun i h => (r.m i h).exactG) l.g_short

theorem rank (P : r.T.G) :
    L.rank (j.G r P) = r.T.rank P := by
  refine tendsto_nhds_unique (l.rank (j.y r P).seq)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [(j.gPencil r).calls P,r.large] with i h k
  exact ((congrArg _ (h k)).trans ((r.m i k).rank_eq P)).symm

theorem deg (X : r.T.C) :
    L.deg (j.C r X) = r.T.deg X := by
  refine tendsto_nhds_unique (j.model.deg (j.x r X).seq)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [(j.cPencil r).calls X,r.large] with i h k
  exact ((congrArg _ (h k)).trans ((r.m i k).deg_eq X)).symm

end Jury
end Cones
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
