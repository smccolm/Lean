-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Data for solar grouping with fields `res_canSun`. See `ArithmeticIntersections.Arith.Stock.toSolarGrouping`, `ArithmeticIntersections.Arith.SolarGrouping.toSystemGrouping`. -/
class SolarGrouping (R : Arith) [HaveSun] [Full R] : Prop extends SystemGrouping R where
  res_canSun {u v : R.Place} (h : v.SectorOf u) {A} (x : R.generic A) :
    u.res v (u.canSun x) = v.canSun x

/-- Conditions for solar grouping with fields `groups`. -/
class HaveSolarGrouping : Prop where
  groups (R : Arith) [HaveSun] [Full R] [GroupingKit R] : SolarGrouping R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
