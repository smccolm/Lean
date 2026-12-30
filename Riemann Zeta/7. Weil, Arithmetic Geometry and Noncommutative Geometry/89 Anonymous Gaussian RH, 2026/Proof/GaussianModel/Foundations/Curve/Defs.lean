-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Defs
import GaussianModel.Foundations.Places.Defs
import GaussianModel.Foundations.Classes.Main
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places MeasureTheory Equiv
variable {L : Lin} [World L] {Z : Flow}

/-- Conditions for curve with fields `const`, `rk_eq`. See `Curve.frequently`. -/
structure IsGeneric (C : Constants L) (A : Z → L.Sub Unit) (D : Class L) (G : Set (Perm Site)) (Y : Z → L.Sub Unit) : Prop where
  const (z) : C (Y z)
  rk_eq (n : ℕ) (g : Fin n → Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × Unit)) : (∀ k, g k ∈ G) → D K →
    rk ((pi fun k => perm (g k) (Y (z k))) ⊓ K) = rk ((pi fun k => perm (g k) (A (z k))) ⊓ K)

/-- Structure for curve with fields including `C`, `A`, `bdl`, `continuous`. See `Curve.alg_le`. -/
structure Curve (L : Lin) [World L] [Sheaves L] [Places L] (Z : Flow) where
  /-- Field of `Curve` used by `Curve.alg_le`, `Curve.expr_le`. -/
  C : Constants L
  /-- Field of `Curve` used by `Curve.alg_le`, `Curve.expr_le`. -/
  A : Z → L.Sub Unit
  bdl (z) : Bdl (A z)
  continuous : Continuous A
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z
  injective : Function.Injective A
  rk_translate (u : Z) (n : ℕ) (g : Fin n → Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × Unit)) : C K →
    rk ((pi fun k => perm (g k) (A (z k * u))) ⊓ K) = rk ((pi fun k => perm (g k) (A (z k))) ⊓ K)
  /-- Field of `Curve` used by `Curve.on_K`, `Curve.boxes`. -/
  σ : Sections C A
  off (z) : On σ.sitesᶜ (A z)
  exists_generic (D : Class L) (G : Set (Perm Site)) : D ≤ C.toClass → D.IsCountable → G.Countable →
    ∃ Y, IsGeneric C A D G Y ∧ volume {v : L.Place | ∃ s, ∀ z, val v (A z) = val v (Y (z * s))} ≠ 0

namespace Curve
variable [Sheaves L] [Places L] (c : Curve L Z) {ι : Type} [Finite ι] {X : L.Sub ι}
attribute [simp] bdl
attribute [fun_prop] continuous

/-- `c.C.expr c.A`, as used in `Curve.expr_le`, `Curve.expr_copy`. -/
abbrev Expr : Class L := c.C.expr c.A

/-- `c.C.algebraic c.A`, as used in `Curve.alg_le`, `Curve.alg_code`. -/
abbrev Alg : Class L := c.C.algebraic c.A

/-- `c.C.regular c.A`, as used in `Curve.reg_of_alg`, `Curve.eventually_exact`. -/
abbrev Reg : Class L := c.C.regular c.A

/-- `c.C.sheaves c.A`, as used in `Curve.MovingIn.const`, `Curve.eventually_share`. -/
abbrev CurveSheaves : Class (Core.lin L) := c.C.sheaves c.A

theorem closed_const : c.C.toClass.Closed := c.C.ample.closed
theorem closed_alg : c.Alg.Closed := Class.closed_closure _
theorem alg_of_const (h : c.C X) : c.Alg X := Class.le_span _ _ h
theorem alg_of_expr (h : c.Expr X) : c.Alg X := Class.le_closure _ h
theorem reg_of_alg (h : c.Alg X) : c.Reg X := fun _ m => m.1 h
theorem expr_copy (g z) : c.Expr (perm g (c.A z)) := Class.adjoin_self _ (fun p : Perm Site × Z => perm p.1 (c.A p.2)) (g, z)
theorem expr_code (z) : c.Expr (c.A z) := by simpa using c.expr_copy 1 z
theorem alg_code (z) : c.Alg (c.A z) := c.alg_of_expr (c.expr_code z)

theorem expr_le {P : Class L} (const : c.C.toClass ≤ P) (code : ∀ g z, P (perm g (c.A z))) : c.Expr ≤ P :=
  Class.adjoin_le.2 ⟨const, fun _ => code _ _⟩

theorem alg_le {P : Class L} (closed : P.Closed) (const : c.C.toClass ≤ P) (code : ∀ g z, P (perm g (c.A z))) : c.Alg ≤ P :=
  closed.closure_le.2 (c.expr_le const code)

theorem finiteHeight_of_const (h : c.C X) : Bdl X := (c.C.neutral h).1
theorem isBundle_of_expr (h : c.Expr X) : Bdl X := c.expr_le (fun _ _ _ => c.finiteHeight_of_const) (fun g z => Invariant.bdl_perm g (c.bdl z)) h

theorem const_perm {g} : c.C (perm g X) ↔ c.C X := ⟨fun h => by simpa using c.C.ample.perm g⁻¹ h, c.C.ample.perm g⟩

@[simp] theorem alg_perm {g} : c.Alg (perm g X) ↔ c.Alg X := by
  have h g : c.Alg ≤ c.Alg.preimage (perm g).toHom := c.alg_le (c.closed_alg.preimage _)
    (fun _ _ _ h => c.alg_of_const (c.const_perm.2 h)) fun k z => by simpa [perm_mul] using c.alg_of_expr (c.expr_copy (g * k) z)
  exact ⟨fun m => by simpa using h g⁻¹ m, fun m => h g m⟩

end Curve
end GaussianFoundations
