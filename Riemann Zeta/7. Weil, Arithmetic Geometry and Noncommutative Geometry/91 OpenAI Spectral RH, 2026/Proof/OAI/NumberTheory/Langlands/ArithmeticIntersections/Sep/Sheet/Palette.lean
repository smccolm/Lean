-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Layout

/-!
# Volume palettes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor Filter

namespace Sheet

variable {F : Type} [Field F] {B : Type}

/-- Multisite companion of a sheet, for one tape layout.
Analysis can keep the same underlying witness/costs (of the sheet);
the palette only defines the *raw volume* term. -/
structure Palette (S : Sheet F) (p : B → ℕ+) where
  /-- Field of `Palette` with type `Type`. See `ArithmeticIntersections.Sep.Sheet.Palette.bulk`, `ArithmeticIntersections.Sep.Sheet.Palette.lower`. -/
  sites : Type
  /-- Field of `Palette` with type `ℕ+ → RawX F sites`. See `ArithmeticIntersections.Sep.Sheet.Palette.bulk`, `ArithmeticIntersections.Sep.Sheet.Palette.lower`. -/
  ink : ℕ+ → RawX F sites
  law (K) : (ink K).Law (S.tariff K)
  /-- Field of `Palette` with type `ℝ`. See `ArithmeticIntersections.Sep.Sheet.Palette.nonneg`, `ArithmeticIntersections.Sep.Sheet.Palette.raw_base`. -/
  k : ℝ
  /-- Field of `Palette` with type `Set sites`. -/
  pool : Set sites
  reserve (K) : (ink K).Reserve pool k
  /-- Field of `Palette` with type `Layout sites p`. See `ArithmeticIntersections.Sep.Sheet.Palette.bulk`, `ArithmeticIntersections.Sep.Sheet.Palette.lower`. -/
  layout : Layout sites p
  on_pool : layout.On pool

variable {S : Sheet F} {p : B → ℕ+}
  (P : S.Palette p)

lemma Palette.nonneg : 0 ≤ P.k := (P.reserve 1).nonneg

/-- Palette volume on pages. -/
def Palette.vol {s : Assay F B} {A : Row s.C} (x : s.Page p A) : ℝ :=
  limUnder S.U (fun K => (P.ink K).val (P.layout.fmt s A.grade) (x.tri K))

/-- Original, single-site sheet as palette. -/
@[instance_reducible]
def mono (S : Sheet F) (p : B → ℕ+) : S.Palette p where
  sites := Unit
  ink K := (S.raw K).unplaced
  law K := (S.law K).unplaced
  k := 1
  pool := Set.univ
  reserve K := (S.law K).unplaced_reserve
  layout := ⟨fun _ => .single ()⟩
  on_pool _ := Set.subset_univ _

@[simp] lemma mono_vol {s : Assay F B} {A : Row s.C} (x : s.Page p A) :
    (S.mono p).vol x = S.vol x := rfl

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
