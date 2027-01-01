-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack
public import OAI.NumberTheory.Langlands.MP

/-!
# Charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Syntax for a residual packet: the integer-width parent packet cut at
a multi-profile (not required to have positive residual width). -/
@[ext]
structure Chart (G ι : Type) [TopologicalSpace G] [MeasurableSpace G] where
  /-- Field of `Chart` with type `Pack`. See `ArithmeticIntersections.Packet.Chart.pack_cut`, `ArithmeticIntersections.Packet.Chart.chart_cut`. -/
  pack : Pack
  /-- Field of `Chart` with type `MP G ι`. See `ArithmeticIntersections.Packet.Chart.base_cut`, `ArithmeticIntersections.Packet.Chart.base_smul`. -/
  base : MP G ι

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

/-- In chart, `chart` denotes `⟨p, 0⟩`. See `ArithmeticIntersections.Packet.Pack.base_chart`, `ArithmeticIntersections.Packet.Pack.pack_chart`. -/
def Pack.chart (p : Pack) : Chart G ι := ⟨p, 0⟩

@[simp] theorem Pack.pack_chart (p : Pack) : (p.chart : Chart G ι).pack = p := rfl
@[simp] theorem Pack.base_chart (p : Pack) : (p.chart : Chart G ι).base = 0 := rfl

namespace Chart

open Langlands

instance : Inhabited (Chart G ι) := ⟨Pack.chart default⟩

variable (P : Chart G ι) (f h : MP G ι) (g : Sym) {κ : Type} (σ : ι → κ)

/-- In chart, `wire` denotes `P.pack.wire`. See `ArithmeticIntersections.Packet.Chart.supports`, `ArithmeticIntersections.Packet.Chart.wire_cut`. -/
def wire : Wire := P.pack.wire
/-- In chart, `cut` denotes `⟨P.pack, P.base + f⟩`. See `ArithmeticIntersections.Packet.Chart.cut_cut`, `ArithmeticIntersections.Packet.Chart.base_cut`. -/
def cut : Chart G ι := ⟨P.pack, P.base + f⟩
/-- In chart, `reindex` denotes `⟨P.pack, P.base.mapDomain σ⟩`. See `ArithmeticIntersections.Packet.Chart.base_reindex`, `ArithmeticIntersections.Packet.Chart.pack_reindex`. -/
def reindex : Chart G κ := ⟨P.pack, P.base.mapDomain σ⟩

@[simp] theorem wire_chart (p : Pack) : (p.chart : Chart G ι).wire = p.wire := rfl
@[simp] theorem pack_cut : (P.cut f).pack = P.pack := rfl
@[simp] theorem wire_cut : (P.cut f).wire = P.wire := rfl
@[simp] theorem base_cut : (P.cut f).base = P.base + f := rfl
@[simp] theorem cut_zero : P.cut 0 = P := Chart.ext rfl (add_zero _)
theorem cut_cut : (P.cut f).cut h = P.cut (f + h) := Chart.ext rfl (add_assoc ..)

@[simp] theorem chart_cut : P.pack.chart.cut P.base = P := Chart.ext rfl (zero_add _)
@[simp] theorem pack_reindex : (P.reindex σ).pack = P.pack := rfl
@[simp] theorem wire_reindex : (P.reindex σ).wire = P.wire := rfl
@[simp] theorem base_reindex : (P.reindex σ).base = P.base.mapDomain σ := rfl

instance : MulAction Sym (Chart G ι) where
  smul g p := ⟨g • p.pack, p.base⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem pack_smul : (g • P).pack = g • P.pack := rfl
@[simp] theorem wire_smul : (g • P).wire = g • P.wire := rfl
@[simp] theorem base_smul : (g • P).base = P.base := rfl
theorem smul_chart (p : Pack) : g • (p.chart : Chart G ι) = (g • p).chart := rfl
theorem smul_cut : g • P.cut f = (g • P).cut f := rfl
theorem smul_reindex : g • P.reindex σ = (g • P).reindex σ := rfl

theorem supports : Supports {P.wire} P := by
  intro g hg
  exact Chart.ext (P.pack.supports g hg) rfl

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Residual width, can be negative. -/
def width : ℝ := P.pack.size - P.base.mass

@[simp] theorem width_smul : (g • P).width = P.width := rfl

end Chart

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
