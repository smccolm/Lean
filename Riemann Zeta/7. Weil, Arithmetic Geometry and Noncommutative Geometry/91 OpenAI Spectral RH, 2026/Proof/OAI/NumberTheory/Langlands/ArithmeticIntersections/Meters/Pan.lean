-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Paper.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CaseData
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.SlotPeriod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Script

/-!
# Panning a box to a branch
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open First Digit Real Filter Paper

/-- Data for pan with fields including `c`, `ι`. See `ArithmeticIntersections.Meters.Pan.eq`, `ArithmeticIntersections.Meters.Pan.hi`. -/
structure Pan (o : OrdFrame) (p : Nat.Primes) where
  /-- Field of `Pan` with type `Case o`. See `ArithmeticIntersections.Meters.Pan.eq`, `ArithmeticIntersections.Meters.Pan.aim`. -/
  c : Case o
  /-- Field of `Pan` with type `c.F →+* Cp p`. See `ArithmeticIntersections.Meters.Pan.aim`, `ArithmeticIntersections.Meters.Pan.checked`. -/
  ι : c.F →+* Cp p
  /-- Field of `Pan` with type `ℝ`. See `ArithmeticIntersections.Meters.Pan.fee`, `ArithmeticIntersections.Meters.Pan.cap`. -/
  H : ℝ
  pos : 0 < H
  /-- Field of `Pan` with type `o.Width`. See `ArithmeticIntersections.Meters.Pan.eq`, `ArithmeticIntersections.Meters.Pan.aim`. -/
  gauge : o.Width
  pure : gauge.Pure p
  ample : c.b.precision p H < gauge.w

namespace Pan

open ArithmeticGeometry.Langlands

variable {o : OrdFrame} {p : Nat.Primes} (r : Pan o p)

/-- In pan, `l` denotes `r.gauge.L n`. See `ArithmeticIntersections.Meters.Pan.good`. -/
abbrev l (n : ℕ) := r.gauge.L n
/-- In pan, `D` denotes `vec r.c.F r.c.m r.gauge n`. See `ArithmeticIntersections.Meters.Pan.eq`, `ArithmeticIntersections.Meters.Pan.image`. -/
abbrev D (n : ℕ) := vec r.c.F r.c.m r.gauge n

lemma power (n) : PPower p (r.D n) := r.pure.vec ..

/-- In pan, `color` denotes `readColor r.ι r.c.b.g`. See `ArithmeticIntersections.Meters.Pan.good`. -/
abbrev color := readColor r.ι r.c.b.g
/-- In pan, `lattice` denotes `slot r.ι r.c.m r.gauge r.c.b.profile r.H`. See `ArithmeticIntersections.Meters.Pan.eq`, `ArithmeticIntersections.Meters.Pan.tight`. -/
abbrev lattice := slot r.ι r.c.m r.gauge r.c.b.profile r.H
/-- In pan, `b` denotes `exp (-r.c.b.x)`. See `ArithmeticIntersections.Meters.Pan.cap`, `ArithmeticIntersections.Meters.Pan.core`. -/
abbrev b := exp (-r.c.b.x)
/-- In pan, `extra` denotes `(r.gauge.w - r.c.b.precision p r.H) / r.b / 2`. See `ArithmeticIntersections.Meters.Pan.fee`, `ArithmeticIntersections.Meters.Pan.extra_pos`. -/
def extra := (r.gauge.w - r.c.b.precision p r.H) / r.b / 2
lemma extra_pos : 0 < r.extra := div_pos (div_pos (sub_pos.mpr r.ample) (exp_pos _)) (by norm_num)
/-- In pan, `cap` denotes `n.factorial * (r.H + r.extra) * r.b`. See `ArithmeticIntersections.Meters.Pan.toll`, `ArithmeticIntersections.Meters.Pan.cap_ok`. -/
def cap (n : ℕ) := n.factorial * (r.H + r.extra) * r.b

open Story
/-- In pan, `cube` denotes `CaseData.cube r.c`. See `ArithmeticIntersections.Meters.Pan.blank`, `ArithmeticIntersections.Meters.Pan.core`. -/
abbrev cube := CaseData.cube r.c
lemma blank (n) : (r.cube n).Valid ∅ := CaseData.valid _ (by simp [Boxable]) _

/-- Construction for pan used in `ArithmeticIntersections.Meters.Pan.hi`, `ArithmeticIntersections.Meters.Pan.lo`. -/
def core (n : ℕ) : Sweep p :=
  ⟨(r.cube n).a,r.b,n.factorial * r.H,(r.blank n).a_pos,(r.blank n).lt,
    (r.blank n).b_small.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast p.prop.two_le) (r.blank n).a_pos.le),
    mul_nonneg (by positivity) r.pos.le⟩

lemma cap_ok (n) : (r.core n).b * (r.core n).h ≤ r.cap n := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right r.extra_pos.le) (Nat.cast_nonneg _)) (exp_pos _).le

/-- In pan, `lists` denotes `List (Row p (r.D n))`. See `ArithmeticIntersections.Meters.Pan.good`, `ArithmeticIntersections.Meters.Pan.rails`. -/
abbrev lists (n) := List (Row p (r.D n))
/-- In pan, `good` denotes `Prism (r.c.m.ι n) (r.l n) r.color (r.c.b.q n) (r.cap n) rs`. See `ArithmeticIntersections.Meters.Pan.aim`, `ArithmeticIntersections.Meters.Pan.exposed`. -/
abbrev good (n) (rs : r.lists n) :=
  Prism (r.c.m.ι n) (r.l n) r.color (r.c.b.q n) (r.cap n) rs

/-- In pan, `rails` denotes `Classical.epsilon (r.good n)`. See `ArithmeticIntersections.Meters.Pan.aim`, `ArithmeticIntersections.Meters.Pan.image`. -/
def rails (n) : r.lists n := Classical.epsilon (r.good n)

lemma fee :
    r.c.b.precision p (r.H+r.extra) < r.gauge.w := by
  have : r.extra * exp (-r.c.b.x) = (r.gauge.w - r.c.b.precision p r.H) / 2 := by
    unfold extra b; field_simp
  have h := r.ample
  unfold Bin.precision at *
  linarith

lemma exposed [BoxBranchAPI] [Measurements.ProfileAPI] :
    ∀ᶠ n in o.U.f, r.good n (r.rails n) := by
  filter_upwards [r.c.b.eventually_mem_boxSlice r.ι r.pure r.fee] with n hn
  obtain ⟨a,ha,h⟩ := hn
  obtain ⟨k,hk⟩ := r.pure n
  obtain ⟨rs,H⟩ := prism (r.c.m.ι n) (r.l n) r.color (r.c.b.q n) (a := a) hk (by
    rwa [Paper.slit,Measurements.Reading.slice_rat])
  exact Classical.epsilon_spec (p := r.good n)
    ⟨rs,fun x t ht => H x t (ht.trans ha)⟩

/-- In pan, `surface` denotes `(r.core n).target (r.rails n)`. See `ArithmeticIntersections.Meters.Pan.eq`, `ArithmeticIntersections.Meters.Pan.leaf`. -/
def surface (n : ℕ) := (r.core n).target (r.rails n)

end Pan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
