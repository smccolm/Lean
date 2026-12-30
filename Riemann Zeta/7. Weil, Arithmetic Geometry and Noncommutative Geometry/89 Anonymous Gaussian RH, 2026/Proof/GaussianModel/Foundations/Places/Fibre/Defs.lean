-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Defs

namespace GaussianFoundations.Places
open Lin.Sub Sheaf Filter

/-- Structure for fibre with fields including `r`, `Index`, `filter`, `neBot`. See `Places.Thin.exists_fibre`. -/
structure Thin (L : Lin) [World L] [Sheaves L] where
  /-- Field of `Thin` used by `Places.Thin.exists_fibre`, `Places.Thin.Fresh.rk_image`. -/
  r {ι : Type} [Finite ι] : L.Sheaf ι → ℝ
  /-- Field of `Thin` with values in `Type`. -/
  Index : Type
  /-- Field of `Thin` with values in `Filter Index`. -/
  filter : Filter Index
  neBot : filter.NeBot
  /-- Field of `Thin` with values in `Index → L.Sheaf Unit`. -/
  lo : Index → L.Sheaf Unit
  /-- Field of `Thin` with values in `Index → L.Sheaf Unit`. -/
  hi : Index → L.Sheaf Unit
  lt (n) : lo n < hi n
  sat_le (n) : sat (hi n) ≤ sat (lo n)
  uniform {ι : Type} [Finite ι] (F : L.Sheaf ι) {ε : ℝ} : 0 < ε → ∀ᶠ n in filter, ∀ g (X Y : L.Sheaf Unit),
    lo n ≤ Y → Y ≤ X → X ≤ hi n → Sheaf.Apart X (move g F) → Sheaf.Apart Y (move g F) →
      |len (X • move g F) (Y.pow ι) - r F * len X Y| ≤ ε * len (hi n) (lo n)

end GaussianFoundations.Places
