-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Scale

/-! Interface between Assembly Worker and Outer. -/
@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly

variable (s : Scale)

/-- In file, `G` denotes `2^s.h / 8`. See `EF.Assembly.Outer.router`, `EF.Assembly.Slot.Pressure.pulls`. -/
def G := 2^s.h / 8

/-- In file, `Chunk` denotes `Fin s.Q → Bool`. See `EF.Assembly.Bus.Rel.pass`, `EF.Assembly.Outer.router`. -/
abbrev Chunk := Fin s.Q → Bool
/-- In file, `File` denotes `Fin (G s) → Chunk s`. See `EF.Assembly.Outer.router`, `EF.Assembly.Bus.Payload.eval`. -/
abbrev File := Fin (G s) → Chunk s
/-- In file, `Prog` denotes `BitVec (s.tiny 13 / s.T)`. See `EF.Assembly.Outer.router`, `EF.Assembly.Outer.Chip.net_cost`. -/
abbrev Prog := BitVec (s.tiny 13 / s.T)

end OAI.Geometry.Langlands.EF.Assembly
