-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PaddingAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Attach
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PadShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Pairing.PairingSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap.PairingBased

/-! Padding on rods -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    {R : Arith} [R.NeutralTensor]
    {L : PrimePlaces R} {m : PrimeMotion L G}
    [Division] {I : Type}
    {d Y : Type} {P : I → R.N}

/-- Construction for pad rod used in `FundamentalCurve.FrameBridge.Fits.pad`, `FundamentalCurve.FrameBridge.Sight.Same.pad`. -/
@[expose] def Rod.pad (D : Rod m P d Y) (J : Padding I m false) : Rod m P d Y where
  shift := D.shift + J.c
  X j i := (D.X j i).tensor (J.J i)
  y j W E i := AddMap.padSignal (D.X j i W) (J.J i) ((m.horiz false).F.bundle (P i))
    (D.y j W E i)

variable (D : Rod m P d Y) (v : Place R) (J : Padding I m false)

/-- In pad rod, `pairPin` denotes `(m.horiz false).realize.pairing.seq (v.pairing R.nInclT _ _ _ (add_div (D.shift i) (J.c i) _).symm)`. -/
def Rod.pairPin (i : I) :
    AddMap.Pairing ((D.pin v).mover i)
      (m.twist false v (J.c i)) (((D.pad J).pin v).mover i) :=
  (m.horiz false).realize.pairing.seq
    (v.pairing R.nInclT _ _ _ (add_div (D.shift i) (J.c i) _).symm)


/-- Construction for pad rod in terms of `ArithmeticIntersections.Arith`, `ArithmeticIntersections.Arith.NeutralTensor`. -/
def Rod.pairMove (z : I → TimeGroup G) (i : I) :
    AddMap.Pairing ((D.move v z).mover i)
      (m.moved false v (J.c i) (z i)) (((D.pad J).move v z).mover i) :=
  (m.D.translate false (z i)).pairing.seq
    ((m.horiz false).realize.pairing.seq
      (v.pairing R.nInclT
        ((z i).scale * D.shift i / v.weight) ((z i).scale * J.c i / v.weight)
        ((z i).scale * (D.shift i + J.c i) / v.weight)
        (by rw [mul_add, add_div])))

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
