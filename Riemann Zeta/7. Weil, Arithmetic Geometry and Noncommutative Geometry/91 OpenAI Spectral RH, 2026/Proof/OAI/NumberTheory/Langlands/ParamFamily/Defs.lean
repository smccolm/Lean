-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ParamDefs
public import OAI.NumberTheory.Langlands.SU2Basic
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic

/-!
# Family of local parameters

Raw data for Euler factors with conductors. At finite places this also works with
the extended local groups in P2.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open NumberField Filter

universe u

namespace OAI.NumberTheory.Langlands

open Langlands


/-- Family of parameters for a number field (geometric convention on Euler factors).
Fields are data only; normally used with matching dimensions and almost everywhere
unramified. -/
@[ext] structure ParamFamily (F : Type) [Field F] [NumberField F]
    (W : FinPlace F → Type u) [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)] where
  /-- Field of `ParamFamily` with type `ℕ`. See `ParamFamily.dim_add`, `ParamFamily.dim_mul`. -/
  dim : ℕ
  /-- Field of `ParamFamily` with type `∀ v, Param (W v × SU2)`. See `ParamFamily.finite_add`, `ParamFamily.finite_mul`. -/
  finite : ∀ v, Param (W v × SU2)
  /-- Field of `ParamFamily` with type `∀ v : InfinitePlace F, Param (LocalWeil v.Comp)`. See `ParamFamily.euler_arch`, `ParamFamily.infinite_add`. -/
  infinite : ∀ v : InfinitePlace F, Param (LocalWeil v.Comp)

namespace ParamFamily

/-- Family on the usual local Weil groups. -/
abbrev Actual (F : Type) [Field F] [NumberField F] :=
  ParamFamily F fun v ↦ LocalWeil v.Comp

variable {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type u}
  [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]


/-- Dimension compatibility. -/
structure CompatibleDim (P : ParamFamily F W) : Prop where
  finite (v) : (P.finite v).dim = P.dim
  infinite (v) : (P.infinite v).dim = P.dim

end ParamFamily
end OAI.NumberTheory.Langlands
