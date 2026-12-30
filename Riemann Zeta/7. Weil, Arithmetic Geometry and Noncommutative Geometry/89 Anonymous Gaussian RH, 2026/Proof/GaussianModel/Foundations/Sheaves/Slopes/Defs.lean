-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Slopes.Product

namespace GaussianFoundations.Sheaf

/-- Slopes in the construction of slopes. -/
class Slopes (L : Lin) [World L] [Sheaves L] : Prop

instance (L : Lin) [World L] [Sheaves L] : Slopes L := ⟨⟩

end GaussianFoundations.Sheaf
