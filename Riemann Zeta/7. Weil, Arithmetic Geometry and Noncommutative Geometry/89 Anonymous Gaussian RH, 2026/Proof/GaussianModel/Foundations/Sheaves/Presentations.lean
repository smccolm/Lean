-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Basic

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L L' : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

/-- Structure for presentations with fields including `κ`, `V`, `X`, `f`. See `Sheaf.exists_pres`. -/
structure Pres (L : Lin) [World L] (ι : Type) where
  /-- Field of `Pres` used by `Sheaf.Pres.sat_val`, `Sheaf.Pres.height_val`. -/
  κ : Type
  [finite : Finite κ]
  /-- Field of `Pres` used by `Sheaf.Pres.height_val`, `Sheaf.Pres.alike`. -/
  V : κ → L.Div
  /-- Field of `Pres` used by `Sheaf.Pres.sat_val`, `Sheaf.Pres.height_val`. -/
  X : L.Sub κ
  /-- Field of `Pres` used by `Sheaf.Pres.sat_val`, `Sheaf.Pres.inf_ker`. -/
  f : Mat κ ι
  nonneg (k) : 0 ≤ V k
  bdl : Bdl X

attribute [instance] Pres.finite

namespace Pres
variable (p q : Pres L ι)

/-- `⟨p.κ, p.V, p.X, f.comp p.f, p.nonneg, p.bdl⟩`, as used in `Sheaf.Pres.val_map`, `Sheaf.Pres.val_map_tens`. -/
@[reducible] def map (f : Mat ι κ) : Pres L κ := ⟨p.κ, p.V, p.X, f.comp p.f, p.nonneg, p.bdl⟩

/-- Construction for presentations used in `Sheaf.Pres.val_sup`, `Sheaf.Pres.val_sup_tens`. -/
@[reducible] def sup : Pres L ι :=
  ⟨p.κ ⊕ q.κ, Sum.elim p.V q.V, p.X.prod q.X, p.f.copair q.f, Sum.rec p.nonneg q.nonneg, Bdl.prod p.bdl q.bdl⟩

/-- Construction for presentations used in `Sheaf.Pres.val_copy`. -/
@[reducible] def copy (g : Equiv.Perm Site) : Pres L ι := ⟨p.κ, p.V, perm g p.X, p.f, p.nonneg, Invariant.bdl_perm g p.bdl⟩

/-- `p.X ⊓ ker p.f`, as used in `Sheaf.Pres.height_val`, `Sheaf.Pres.bundle_presentation_subspace`. -/
abbrev K : L.Sub p.κ := p.X ⊓ ker p.f

theorem bundle_presentation_subspace : Bdl p.K := Bdl.inf p.bdl (by in_class)

variable [Core L]

/-- `(sheaf p.X ⊓ ideals p.V).map p.f`, as used in `Sheaf.Pres.sat_val`, `Sheaf.Pres.val_map`. -/
def val : L.Sheaf ι := (sheaf p.X ⊓ ideals p.V).map p.f

@[simp] theorem sat_val : sat p.val = p.X.map p.f := by simp [val, p.bdl]

theorem height_val : height p.val = deg (fun k => -p.V k) p.K - deg (fun k => -p.V k) p.X := by
  have := height_exact p.f (sheaf p.X ⊓ ideals p.V)
  rw [inf_right_comm, ← sheaf_ker, ← sheaf_inf p.bdl (by in_class), height_inf_ideals p.nonneg p.bundle_presentation_subspace,
    height_inf_ideals p.nonneg p.bdl] at this
  unfold val; linarith

@[simp] theorem val_map (f : Mat ι κ) : (p.map f).val = p.val.map f := (Lin.Sub.map_map ..).symm

@[simp] theorem val_sup : (p.sup q).val = p.val ⊔ q.val := by
  simp only [val]; rw [sheaf_prod p.bdl q.bdl, ideals_elim, ← prod_inf, map_copair_prod]

end Pres

variable [Core L] {F : L.Sheaf ι} {X : L.Sub ι}

theorem exists_pres (F : L.Sheaf ι) : ∃ p : Pres L ι, p.val = F :=
  let ⟨κ, _, V, X, f, n, b, e⟩ := Core.exists_image F; ⟨⟨κ, V, X, f, n, b⟩, e⟩

theorem hom_ext (φ ψ : Hom (Core.lin L) L') (h : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Bdl X → φ (sheaf X) = ψ (sheaf X))
    (h' : ∀ V : L.Div, φ (ideal V) = ψ (ideal V)) (F : L.Sheaf ι) : φ F = ψ F := by
  obtain ⟨p, rfl⟩ := exists_pres F
  simp [Pres.val, ideals, h', h _ p.bdl]

/-- Construction for presentations used in `Sheaf.images_iff`, `Sheaf.images_mono`. -/
def images (P : Class L) : Class (Core.lin L) :=
  let Mem {ι : Type} [Finite ι] (F : L.Sheaf ι) := ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι), P X ∧ Bdl X ∧ (sheaf X).map f = F
  have top {ι : Type} [Finite ι] : Mem (⊤ : L.Sheaf ι) := ⟨ι, ‹_›, ⊤, 1, by simp⟩
  have fibre {ι κ : Type} [Finite ι] [Finite κ] (g : Mat ι κ) {F G} : Mem F → Mem G → Mem (F ⊓ comap g G) := by
    rintro ⟨_, _, X, f, h, b, rfl⟩ ⟨_, _, Y, f', h', b', rfl⟩
    refine ⟨_, inferInstance, X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst), f.comp .fst, by in_class, by in_class, ?_⟩
    rw [sheaf_inf (by in_class) (by in_class), sheaf_prod b b', sheaf_ker]
    ext x; simp only [mem_map, mem_inf, mem_prod, mem_comap, mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩
  { Mem, top
    inf := fun h h' => by simpa using fibre 1 h h'
    comap := fun {_ _ _ _ f _} h => by simpa using fibre f top h
    map := fun {_ _ _ _ g _} ⟨_, _, X, f, h, b, e⟩ => ⟨_, _, X, g.comp f, h, b, by rw [← e, Lin.Sub.map_map]⟩ }

variable {P Q : Class L}

theorem images_iff : images P F ↔ ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι), P X ∧ Bdl X ∧ (sheaf X).map f = F := .rfl

theorem images_sheaf (h : P X) : images P (sheaf X) := by
  by_cases b : Bdl X
  · exact ⟨ι, ‹_›, X, 1, h, b, by simp⟩
  · simp [sheaf_of_not_isBundle b]

theorem sat_of_images : images P F → P (sat F) := by rintro ⟨_, _, X, f, h, b, rfl⟩; simpa [b] using P.map h
theorem images_mono (l : P ≤ Q) : images P ≤ images Q := fun _ _ _ ⟨_, _, X, f, h, e⟩ => ⟨_, _, X, f, l h, e⟩

end GaussianFoundations.Sheaf
