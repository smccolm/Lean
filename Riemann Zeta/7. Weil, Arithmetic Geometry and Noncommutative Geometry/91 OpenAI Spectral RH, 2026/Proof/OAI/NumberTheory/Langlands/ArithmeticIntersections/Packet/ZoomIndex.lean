-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Thin-band magnification index
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Topology

/-- In zoom index, `ZIdx` denotes `ℕ × ℕ`. See `ArithmeticIntersections.Packet.zMass_pos`, `ArithmeticIntersections.Packet.zCount_pos`. -/
abbrev ZIdx := ℕ × ℕ

/-- In zoom index, `thinU` denotes `UFrame.omega.prod UFrame.omega`. See `ArithmeticIntersections.Packet.tendsto_zMass`, `ArithmeticIntersections.Packet.tendsto_zCount`. -/
def thinU : UFrame ZIdx := UFrame.omega.prod UFrame.omega

theorem eventually_thinU {P : ZIdx → Prop} :
    (∀ᶠ i in thinU.f, P i) ↔ ∀ᶠ i in UFrame.omega.f, ∀ᶠ j in UFrame.omega.f, P (i, j) :=
  Iff.rfl

/-- In zoom index, `zCount` denotes `i.2 + 1`. See `ArithmeticIntersections.Packet.zCount_pos`, `ArithmeticIntersections.Packet.tendsto_zCount`. -/
def zCount (i : ZIdx) : ℕ := i.2 + 1

lemma zCount_pos (i : ZIdx) : 0 < zCount i := Nat.succ_pos _

lemma tendsto_zCount : Tendsto zCount thinU.f atTop :=
  (tendsto_add_atTop_nat 1).comp
    ((UFrame.omega.prodSnd UFrame.omega).tendsto.mono_right UFrame.omega_le_atTop)

instance : thinU.CI := ⟨zCount, tendsto_zCount⟩

/-- In zoom index, `zMass` denotes `(zCount i : ℝ)⁻¹`. See `ArithmeticIntersections.Packet.zMass_pos`, `ArithmeticIntersections.Packet.zMass_le_one`. -/
def zMass (i : ZIdx) : ℝ := (zCount i : ℝ)⁻¹

lemma zMass_pos (i : ZIdx) : 0 < zMass i :=
  inv_pos.mpr (Nat.cast_pos.mpr (zCount_pos i))

lemma zMass_le_one (i : ZIdx) : zMass i ≤ 1 :=
  inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (zCount_pos i))

lemma zCount_mul_zMass (i : ZIdx) : zCount i * zMass i = 1 :=
  mul_inv_cancel₀ (ne_of_gt (Nat.cast_pos.mpr (zCount_pos i)))

lemma tendsto_zMass : Tendsto zMass thinU.f (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_zCount)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
