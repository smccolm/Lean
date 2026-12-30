-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Curve.GenericPoint
import GaussianModel.Foundations.Defs.Code
import GaussianModel.Foundations.Defs.FactorExchange
import GaussianModel.Foundations.CodesAndCurves.Defs
import GaussianModel.Foundations.Limit.Defs

namespace GaussianFoundations

/-- Conditions for codes give curves with fields `out`. See `codesGiveWeil`. -/
class CodesGiveCurves : Prop where
  out {Z : Flow} {π : Primes Z} {L : Lin} [World L] (c : Code L π) : c.A.Injective →
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (c' : Code L' π) (X : Curve L' Z),
      X.A = c'.A ∧ (c.Lipschitz → c'.Lipschitz ∧ X.Lipschitz)

/-- Conditions for codes give curves with fields `out`. -/
class RichFamilyGivesCurve : Prop where
  out {Z : Flow} {L : Lin} [World L] {b : Probe.Bounds Z} {A : Z → L.Sub Unit} : Probe.Rich b Neutral A → A.Injective →
    (∀ (u : Z) (n : ℕ) (g : Fin n → Equiv.Perm Site) (z : Fin n → Z) K, Neutral K →
      rk ((Lin.Sub.pi fun k => perm (g k) (A (z k * u))) ⊓ K) = rk ((Lin.Sub.pi fun k => perm (g k) (A (z k))) ⊓ K)) →
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.Keeps ∧ ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧ ∀ [Places L'],
      ∃ X : Curve L' Z, X.A = (fun z => φ (A z)) ∧ (∀ {ι : Type} [Finite ι] {Y : L.Sub ι}, Neutral Y → X.C (φ Y)) ∧ (b.Lipschitz → X.Lipschitz)

end GaussianFoundations
