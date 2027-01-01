-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.PlacesRestrict

/-! Abbreviations for fibers. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

variable (v : Place K) (f : K →+* L)

/-- In places fiber, `Fiber` denotes `{w : Place L // w.restrict f = v}`. See `Adele.map_single`, `Idele.map_single`. -/
abbrev Fiber := {w : Place L // w.restrict f = v}

/-- In places fiber, `Above` denotes `v.Fiber (algebraMap K L)`. See `Place.placeFamily`, `Place.tensorEquiv_tmul`. -/
abbrev Above (L : Type) [Field L] [NumberField L] [Algebra K L] := v.Fiber (algebraMap K L)

instance (w : v.Fiber f) : Fact (w.1.restrict f = v) := ⟨w.property⟩

instance : Nonempty (v.Fiber f) :=
  (restrict_surjective f v).elim (fun w hw => ⟨⟨w, hw⟩⟩)

end Place

namespace FinPlace

variable (v : FinPlace K) (f : K →+* L)

/-- In places fiber, `Fiber` denotes `{w : FinPlace L // w.restrict f = v}`. See `FinPlace.Above`. -/
abbrev Fiber := {w : FinPlace L // w.restrict f = v}

/-- In places fiber, `Above` denotes `v.Fiber (algebraMap K L)`. See `FinPlace.above_iff`, `FinPlace.placeFamily`. -/
abbrev Above (L : Type) [Field L] [Algebra K L] := v.Fiber (algebraMap K L)

instance (w : v.Fiber f) : Fact (w.1.restrict f = v) := ⟨w.property⟩

instance : Nonempty (v.Fiber f) :=
  (restrict_surjective f v).elim (fun w hw => ⟨⟨w, hw⟩⟩)

end FinPlace

end OAI.NumberTheory.Langlands
