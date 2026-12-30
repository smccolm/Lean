-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.Defs

namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι : Type} [Finite ι]

/-- Predicate for incomplete models used in `slopesNear_iff`, `Limit.Low.slopesNear`. -/
def SlopesNear [Ranked L] [Degrees L] (D : ι → L.Div) (Y' Y : L.Sub ι) (a m : ℝ) : Prop :=
  ∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X - deg D Y' ≤ a * (rk X - rk Y') + m

/-- Conditions for incomplete models with fields `exists_packing`, `deg_tens`, `slopes_tens`. See `Limit.Low.tens`. -/
class PreModel₂ (L : Lin) [Tensor L] [Degrees L] [Invariant L] : Prop where
  exists_packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0
  deg_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} :
    On S X → On Sᶜ Y → Bdl X → Bdl Y → deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y
  slopes_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} :
    On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → Bdl X' → Bdl X → Bdl Y' → Bdl Y → X' ≤ X → Y' ≤ Y →
      let F (p : ι × κ) := D p.1 + E p.2
      deg F (X'.tens Y ⊔ X.tens Y') = deg F (X'.tens Y) + deg F (X.tens Y') - deg F (X'.tens Y') ∧
        ∀ a b m m', SlopesNear D X' X a m → SlopesNear E Y' Y b m' →
          SlopesNear F (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b) ((rk Y - rk Y') * m + (rk X - rk X') * m')

/-- Conditions for incomplete models with fields `out`. See `Bridge.exists_code`. -/
class HasCompletions : Prop where
  out (L : Lin) [Tensor L] [Degrees L] [Invariant L] [PreModel₂ L] : ∃ (L' : Lin) (_ : World L'), Nonempty (Ext L L')

end GaussianFoundations
