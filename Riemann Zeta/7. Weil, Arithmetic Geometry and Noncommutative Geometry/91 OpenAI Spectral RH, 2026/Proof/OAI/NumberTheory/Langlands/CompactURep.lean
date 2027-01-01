-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.CompactUnitary
public import OAI.NumberTheory.Langlands.FRep.ClassDefs

/-!
# Unitary representation classes and dual

Here "unitary dual" refers only to **finite-dimensional** continuous unitary
representations; our principal use is compact groups.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The underlying finite-dimensional representation. -/
def URep.rep (X : URep G) : FRep ℂ G :=
  FRep.of X.act

/-- Is the underlying representation simple? -/
def URep.Simple (X : URep G) : Prop := X.rep.Simple

/-- Unitarizable **and continuous**. -/
def FRep.UNITARY (X : FRep ℂ G) : Prop :=
  ∃ Y : URep G, X.Iso Y.rep

lemma URep.rep_UNITARY (X : URep G) : X.rep.UNITARY := ⟨X, .refl _⟩

lemma FRep.Iso.unitary {X Y : FRep ℂ G} (h : X.Iso Y) : X.UNITARY ↔ Y.UNITARY :=
  ⟨fun ⟨Z, i⟩ ↦ ⟨Z, h.symm.trans i⟩, fun ⟨Z, i⟩ ↦ ⟨Z, h.trans i⟩⟩

/-- Unitarizable and continuous. -/
def FRep.Class.UNITARY (x : FRep.Class ℂ G) : Prop := x.out.UNITARY

namespace URep

variable (G) in
/-- Classes of finite-dimensional continuous unitary representations. -/
def Class := {x : FRep.Class ℂ G // x.UNITARY}

/-- The class of the representation. -/
def cl (X : URep G) : Class G :=
  ⟨X.rep.cl, X.rep.out_cl.unitary.mpr X.rep_UNITARY⟩

namespace Class

/-- The underlying class. -/
def toClass (x : Class G) : FRep.Class ℂ G := x.1

@[ext]
lemma ext {x y : Class G} : x.toClass = y.toClass → x = y :=
  Subtype.ext

lemma unitary (x : Class G) : x.toClass.UNITARY := x.2

variable (x : Class G)

/-- Chosen unitary representative. -/
@[no_expose] def urep : URep G := x.unitary.choose

/-- Underlying representation of the chosen representative. -/
abbrev rep := x.urep.rep

lemma rep_iso : x.rep.Iso x.toClass.out := x.unitary.choose_spec.symm

@[simp] lemma rep_cl : x.rep.cl = x.toClass := x.rep_iso.cl.trans x.toClass.cl_out

@[simp] lemma urep_cl : x.urep.cl = x := ext x.rep_cl

/-- Simplicity of the class via the chosen representative. -/
abbrev Simple := x.rep.Simple

/- Shortcuts for data on the chosen representative. -/
/-- In compact urep, `dim` denotes `x.urep.dim`. See `URep.Class.dim_add`, `URep.Class.dim_mul`. -/
abbrev dim := x.urep.dim
/-- In compact urep, `Space` denotes `x.urep.Space`. -/
abbrev Space := x.urep.Space
/-- In compact urep, `ρ` denotes `x.urep.ρ`. -/
abbrev ρ := x.urep.ρ
/-- In compact urep, `coeff` denotes `x.urep.coeff`. -/
abbrev coeff := x.urep.coeff
/-- In compact urep, `act` denotes `x.urep.act`. -/
abbrev act := x.urep.act
/-- In compact urep, `isom` denotes `x.urep.isom`. -/
abbrev isom := x.urep.isom
/-- In compact urep, `char` denotes `x.urep.char`. See `URep.Class.char_add`, `URep.Class.char_inj`. -/
abbrev char := x.urep.char

end Class

lemma cl_eq_iff {X Y : URep G} : X.cl = Y.cl ↔ X.rep.Iso Y.rep :=
  Iff.trans ⟨congrArg Class.toClass, Class.ext⟩ FRep.cl_eq_iff

lemma cl_iso (X : URep G) : X.cl.rep.Iso X.rep :=
  FRep.cl_eq_iff.mp X.cl.rep_cl

end URep

variable (G) in
/-- Classes of simple finite-dimensional continuous unitary representations. -/
def UDual := {x : URep.Class G // x.Simple}

namespace UDual

/-- The unitary representation class. -/
def val (x : UDual G) : URep.Class G := x.1

@[ext]
lemma ext {x y : UDual G} : x.val = y.val → x = y :=
  Subtype.ext

variable (x : UDual G)

/- Shortcuts for data on the chosen representative. -/
/-- In compact urep, `urep` denotes `x.val.urep`. See `UDual.schur`, `UDual.ρ_one`. -/
abbrev urep := x.val.urep
/-- In compact urep, `rep` denotes `x.val.rep`. See `UDual.simple`, `UDual.iso_iff`. -/
abbrev rep := x.val.rep
/-- In compact urep, `dim` denotes `x.urep.dim`. See `UDual.schur`, `UDual.dim_one`. -/
abbrev dim := x.urep.dim
/-- In compact urep, `Space` denotes `x.urep.Space`. See `UDual.IsCasimir`, `TimeMode.Space`. -/
abbrev Space := x.urep.Space
/-- In compact urep, `ρ` denotes `x.urep.ρ`. See `UDual.schur`, `UDual.ρ_one`. -/
abbrev ρ := x.urep.ρ
/-- In compact urep, `coeff` denotes `x.urep.coeff`. See `trig_eq_span`. -/
abbrev coeff := x.urep.coeff
/-- In compact urep, `act` denotes `x.urep.act`. See `UDual.act_one`, `UDual.act_line`. -/
abbrev act := x.urep.act
/-- In compact urep, `isom` denotes `x.urep.isom`. -/
abbrev isom := x.urep.isom
/-- In compact urep, `char` denotes `x.urep.char`. See `UDual.char_inj`, `UDual.char_one`. -/
abbrev char := x.urep.char

lemma simple : x.rep.Simple := x.2

lemma iso_iff (y : UDual G) : x.rep.Iso y.rep ↔ x = y := by
  change x.val.urep.rep.Iso y.val.urep.rep ↔ _
  rw [← URep.cl_eq_iff, URep.Class.urep_cl, URep.Class.urep_cl]
  exact ⟨ext, congrArg val⟩

end UDual

end

end OAI.NumberTheory.Langlands
