-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Story
public import OAI.ArithmeticGeometry.Langlands.IntegerMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
public import OAI.NumberTheory.Langlands.QpBar

/-!
# Using tents as reading tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open ArithmeticGeometry.Langlands

open Measurements

variable {p : ℕ} [Fact p.Prime] {N L : Type}

/-- In pattern, `putHeat` denotes `c.D.record (0, t) id ⊔ c.D.record (a.atTime t M) id`. See `ArithmeticIntersections.Meters.hotter`, `ArithmeticIntersections.Meters.putHeat_pi`. -/
def putHeat (c : LocalScene p N) (a : Apt N) (L : Type) [Finite L] (t M : ℝ) :
    State c.D.data L :=
  c.D.record (0, t) id ⊔ c.D.record (a.atTime t M) id

/-- In pattern, `peak` denotes `M * q.re⁺ + T * tent s a b q.re`. See `ArithmeticIntersections.Meters.peak_le`, `ArithmeticIntersections.Meters.Sweep.depth`. -/
def peak (s : Rise) (a b M T : ℝ) (q : Plane) :=
  M * q.re⁺ + T * tent s a b q.re

variable [Nontrivial N] [VerticalSystem]

/-- In pattern, `putRead` denotes `putHeat c ap L t M ⊔ c.test ap t r (peak s a b M T)`. See `ArithmeticIntersections.Meters.putRead_zero`, `ArithmeticIntersections.Meters.vert_putRead`. -/
def putRead [Finite L] (c : LocalScene p N) (ap : Apt N)
    (r : Measurements.Reading p L) (s : Rise) (a b t M T : ℝ) :
    State c.D.data L :=
  putHeat c ap L t M ⊔ c.test ap t r (peak s a b M T)

/-- In pattern, `Hopper` denotes `AlgClosure ℚ →ₐ[ℚ] QpBar p`. See `ArithmeticIntersections.Meters.Tab.hopper`, `ArithmeticIntersections.Meters.Trip.shows`. -/
abbrev Hopper (p : ℕ) [Fact p.Prime] := AlgClosure ℚ →ₐ[ℚ] QpBar p

/-- In pattern, `ang` denotes `(algebraMap (QpBar p) (Cp p)).comp (emb.toRingHom.comp F.emb)`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.Photo.apply_pack`, `ArithmeticIntersections.Measurements.Entropy.Comparison.Photo.letter_map`. -/
def Hopper.ang (emb : Hopper p) (F : GField) : F →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp (emb.toRingHom.comp F.emb)

/-- In pattern, `radio` denotes `.physical (fun i => integerMap ι (r.y i))`. See `ArithmeticIntersections.Meters.Reading.radio_valid`, `ArithmeticIntersections.Measurements.Entropy.Comparison.Photo.apply_pack`. -/
def Reading.radio (r : Reading) (ι : r.F →+* Cp p) : Measurements.Reading p r.lab :=
  .physical (fun i => integerMap ι (r.y i))

namespace Story

/-- In pattern, `radio` denotes `.arith (ι.comp q.color.toRingEquiv.toRingHom) q.q OKMod.rep`. See `ArithmeticIntersections.Meters.Story.Cube.radio_valid`, `ArithmeticIntersections.Meters.Story.Cube.game`. -/
def Cube.radio (q : Cube) (ι : q.F →+* Cp p) : Measurements.Reading p q.letters :=
  .arith (ι.comp q.color.toRingEquiv.toRingHom) q.q OKMod.rep

variable (x : Story) (c : LocalScene p N) (ap : Apt N) (emb : Hopper p) (s : ℕ)

/-- In pattern, `ply` denotes `putRead c ap (q.r.radio (emb.ang _)) (q.slope s) q.r.a q.r.b t (u*q.M) (v*q.T)`. See `ArithmeticIntersections.Meters.Story.unpack`, `ArithmeticIntersections.Meters.Visa.show_phys`. -/
def Phys.ply (q : Phys) (t u v : ℝ) : State c.D.data q.r.lab :=
  putRead c ap (q.r.radio (emb.ang _)) (q.slope s) q.r.a q.r.b t (u*q.M) (v*q.T)

/-- Construction for pattern used in `ArithmeticIntersections.Meters.Story.unpack`, `ArithmeticIntersections.Meters.Visa.show_box`. -/
def Box.ply (q : Box) (j : Fin q.J) (t u v : ℝ) : State c.D.data q.c.letters :=
  putRead c ap (q.c.radio (emb.ang _)) (rise s) (q.drawer j).a (q.drawer j).b t
    (u*(q.M/q.α j)) (v*(q.T/q.α j))

/-- In pattern, `ply` denotes `putHeat c ap _ t (u*q.M + v*q.T)`. See `ArithmeticIntersections.Meters.Story.unpack`, `ArithmeticIntersections.Meters.Story.slotPly`. -/
def Heat.ply (q : Heat) (t u v : ℝ) : State c.D.data (q.lab s) :=
  putHeat c ap _ t (u*q.M + v*q.T)

/-- Construction for pattern used in `ArithmeticIntersections.Meters.Story.slotPly_zero`, `ArithmeticIntersections.Meters.Story.vert_slotPly`. -/
def slotPly (t u v : ℝ) : (i : x.Slot s) → State c.D.data (x.lab i)
  | .inl i => (x.phys i.1).ply c ap emb s t u v
  | .inr (.inl i) => (x.box i.1).ply c ap emb s i.2.1 t u v
  | .inr (.inr i) => (x.heat i).ply c ap s t u v

/-- In pattern, `ply` denotes `⨆ i, (x.slotPly c ap emb s t u v i).pull (fun w => w i)`. See `ArithmeticIntersections.Meters.Story.unpack`, `ArithmeticIntersections.Meters.Story.ply_cold`. -/
def ply (t u v : ℝ) : State c.D.data (x.Word s) :=
  ⨆ i, (x.slotPly c ap emb s t u v i).pull (fun w => w i)

end Story

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
