-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.LinearAlgebra.Homomorphisms

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' L'' : Lin} {ι κ : Type} [Finite ι] [Finite κ]

/-- `∀ {ι : Type} [Finite ι] (Y : L'.Sub ι), ∃ X, φ X = Y`, as used in `Lax.Surjective.comp`, `Hom.exists_lax`. -/
def Lax.Surjective (φ : Lax L L') : Prop := ∀ {ι : Type} [Finite ι] (Y : L'.Sub ι), ∃ X, φ X = Y

theorem Lax.Surjective.comp {ψ : Lax L' L''} {φ : Lax L L'} (hψ : ψ.Surjective) (hφ : φ.Surjective) : (ψ.comp φ).Surjective := by
  intro ι _ Z; obtain ⟨Y, rfl⟩ := hψ Z; obtain ⟨X, rfl⟩ := hφ Y; exact ⟨X, rfl⟩

theorem Hom.exists_lax (φ : Hom L L') (hφ : φ.Surjective) (ψ : Lax L L'')
    (h : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y → ψ X ≤ ψ Y) :
    ∃ χ : Lax L' L'', ∀ {ι : Type} [Finite ι] (X : L.Sub ι), χ (φ X) = ψ X := by
  obtain ⟨F, e⟩ : ∃ F : ∀ {ι : Type} [Finite ι], L'.Sub ι → L''.Sub ι, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), F (φ X) = ψ X :=
    ⟨fun Y => ψ (hφ Y).choose, fun X => (h _ _ (hφ _).choose_spec.le).antisymm (h _ _ (hφ _).choose_spec.ge)⟩
  refine ⟨⟨F, by simpa using fun {ι} [Finite ι] => e (ι := ι) ⊤, by simpa using fun {ι} [Finite ι] => e (ι := ι) ⊥, ?_⟩, e⟩
  intro ι κ _ _ f X Y l
  obtain ⟨X, rfl⟩ := hφ X; obtain ⟨Y, rfl⟩ := hφ Y
  rw [e, e]; exact (h _ _ (by simpa using l)).trans (ψ.comap_le Y f)

theorem Hom.exists_hom (φ : Hom L L') (hφ : φ.Surjective) (ψ : Hom L L'')
    (h : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y → ψ X ≤ ψ Y) :
    ∃ χ : Hom L' L'', ∀ {ι : Type} [Finite ι] (X : L.Sub ι), χ (φ X) = ψ X := by
  obtain ⟨χ, e⟩ := φ.exists_lax hφ ψ.toLax h
  refine ⟨⟨χ, fun f X => ?_, fun f X => ?_⟩, e⟩ <;> obtain ⟨X, rfl⟩ := hφ X
  · rw [← φ.map_map, e, e, ψ.map_map]
  · rw [← φ.map_comap, e, e, ψ.map_comap]

theorem Lin.exists_image {M : Type} [AddCommGroup M] (F : ∀ {ι : Type} [Finite ι], L.Sub ι → AddSubgroup (ι → M))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), F (X ⊓ Y) = F X ⊓ F Y)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), F (X.map f) = (F X).map f.app)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), F (X.comap f) = (F X).comap f.app) :
    ∃ (L' : Lin) (φ : Hom L L'), φ.Surjective ∧ ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y ↔ F X ≤ F Y := by
  let L' : Lin :=
    { M, IsSub := fun {ι} A => ∃ (_ : Finite ι) (X : L.Sub ι), F X = A
      top := fun {ι} _ => ⟨‹_›, _, (comap (0 : Mat ι ι) ⊤).trans (by ext; simp)⟩
      inf := by rintro ι _ _ _ ⟨_, X, rfl⟩ ⟨_, Y, rfl⟩; exact ⟨_, _, inf X Y⟩
      map := by rintro ι κ _ _ f _ ⟨_, X, rfl⟩; exact ⟨_, _, map f X⟩
      comap := by rintro ι κ _ _ f _ ⟨_, X, rfl⟩; exact ⟨_, _, comap f X⟩ }
  refine ⟨L', .mk' (fun X => ⟨F X, _, X, rfl⟩) (fun X Y => ext (AddSubgroup.ext_iff.1 (inf X Y)))
    (fun f X => ext (AddSubgroup.ext_iff.1 (map f X))) (fun f X => ext (AddSubgroup.ext_iff.1 (comap f X))), ?_, fun _ _ => .rfl⟩
  rintro ι _ ⟨_, _, X, rfl⟩; exact ⟨X, rfl⟩

/-- Construction for ultralimits used in `Ranked.rk_of`. -/
abbrev Ranked.of (r : ∀ {ι : Type} [Finite ι], L.Sub ι → ℝ) (top : r (⊤ : L.Sub Unit) = 1)
    (exact : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), r (X ⊓ ker f) + r (X.map f) = r X)
    (mono : ∀ {ι : Type} [Finite ι], StrictMono (r (ι := ι))) : Ranked L where
  rank {ι} X := by classical exact if _ : Finite ι then r X else 0
  rank_top := (dite_eq_left (c := Finite Unit) inferInstance).trans top
  rank_exact f X := by rw [dite_eq_left ‹_›, dite_eq_left ‹_›, dite_eq_left ‹_›, exact]
  rank_strictMono := by intro ι _ X Y h; dsimp only; rw [dite_eq_left ‹_›, dite_eq_left ‹_›]; exact mono h

theorem Ranked.rk_of (r : ∀ {ι : Type} [Finite ι], L.Sub ι → ℝ) (top exact mono) (X : L.Sub ι) :
    letI := Ranked.of @r top @exact @mono; rk X = r X := dite_eq_left ‹Finite ι›

section Module
variable (R : Type*) [Ring R] {M : Type} [AddCommGroup M] [Module R M]

@[simp] theorem Mat.app_smul {ι κ : Type} (f : Mat ι κ) (r : R) (x : ι → M) : f.app (r • x) = r • f.app x :=
  funext (f.app_natural (DistribSMul.toAddMonoidHom M r) x)

/-- `{ f.app with map_smul' := f.app_smul R }`, as used in `Mat.linearMap_apply`, `Lin.Sub.map_ofModule`. -/
def Mat.linearMap {ι κ : Type} (f : Mat ι κ) : (ι → M) →ₗ[R] (κ → M) := { f.app with map_smul' := f.app_smul R }

@[simp] theorem Mat.linearMap_apply {ι κ : Type} (f : Mat ι κ) (x : ι → M) : f.linearMap R x = f.app x := rfl

variable (M) in
/-- Construction for ultralimits used in `Lin.Sub.mem_ofModule`, `Lin.Sub.map_ofModule`. -/
abbrev Lin.ofModule : Lin where
  M := M
  IsSub X := ∀ (r : R), ∀ x ∈ X, r • x ∈ X
  top _ _ _ := trivial
  inf h h' r x m := ⟨h r x m.1, h' r x m.2⟩
  map f _ h r := by rintro _ ⟨x, m, rfl⟩; exact ⟨_, h r x m, by simp⟩
  comap f _ h r x m := by simpa using h r _ m

variable {R}

/-- Construction for ultralimits used in `Lin.Sub.mem_ofModule`, `Lin.Sub.map_ofModule`. -/
def Lin.Sub.ofModule {ι : Type} : Submodule R (ι → M) ≃o (Lin.ofModule R M).Sub ι where
  toFun X := ⟨X.toAddSubgroup, fun r _ => X.smul_mem r⟩
  invFun X := ⟨X.group.toAddSubmonoid, X.isSub⟩
  map_rel_iff' := .rfl

@[simp] theorem Lin.Sub.mem_ofModule {ι : Type} {X : Submodule R (ι → M)} {x : ι → M} : x ∈ ofModule X ↔ x ∈ X := .rfl
@[simp] theorem Lin.Sub.mem_ofModule_symm {ι : Type} {X : (Lin.ofModule R M).Sub ι} {x : ι → M} : x ∈ ofModule.symm X ↔ x ∈ X := .rfl
theorem Lin.Sub.map_ofModule (f : Mat ι κ) (X : Submodule R (ι → M)) : (ofModule X).map f = ofModule (X.map (f.linearMap R)) := rfl
theorem Lin.Sub.comap_ofModule (f : Mat ι κ) (X : Submodule R (κ → M)) : (ofModule X).comap f = ofModule (X.comap (f.linearMap R)) := rfl

end Module

namespace Class
variable (P : Class L)

/-- Construction for ultralimits used in `Class.complete_lin`, `Class.rk_incl`. -/
def lin : Lin where
  M := L.M
  IsSub {ι} A := ∃ (_ : Finite ι) (h : L.IsSub A), P ⟨A, h⟩
  top := ⟨_, _, P.top⟩
  inf := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, P.inf h h'⟩
  map f _ := fun ⟨_, _, h⟩ => ⟨_, _, P.map (f := f) h⟩
  comap f _ := fun ⟨_, _, h⟩ => ⟨_, _, P.comap (f := f) h⟩

/-- Construction for ultralimits used in `Class.rk_incl`, `Class.incl_mem`. -/
def incl : Hom P.lin L := .mk' (fun X => ⟨X.group, X.isSub.2.1⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- `⟨X.group, _, X.isSub, h⟩`, as used in `Class.rk_toLin`, `Class.incl_toLin`. -/
def toLin (X : L.Sub ι) (h : P X) : P.lin.Sub ι := ⟨X.group, _, X.isSub, h⟩

@[simp] theorem incl_mem (X : P.lin.Sub ι) : P (P.incl X) := X.isSub.2.2
@[simp] theorem incl_toLin (X : L.Sub ι) (h : P X) : P.incl (P.toLin X h) = X := rfl
@[simp] theorem toLin_incl (X : P.lin.Sub ι) (h) : P.toLin (P.incl X) h = X := rfl
@[simp] theorem incl_le_iff {X Y : P.lin.Sub ι} : P.incl X ≤ P.incl Y ↔ X ≤ Y := .rfl
@[simp] theorem incl_eq_iff {X Y : P.lin.Sub ι} : P.incl X = P.incl Y ↔ X = Y := by simp only [le_antisymm_iff, incl_le_iff]

theorem range_incl : Set.range (fun X : P.lin.Sub ι => P.incl X) = {X | P X} :=
  Set.ext fun X => ⟨by rintro ⟨X, rfl⟩; exact P.incl_mem X, fun h => ⟨P.toLin X h, rfl⟩⟩

variable [Ranked L]

instance : Ranked P.lin where
  rank X := Ranked.rank (L := L) ⟨X.group, X.isSub.2.1⟩
  rank_top := Ranked.rank_top (L := L)
  rank_exact f X := rk_exact f (P.incl X)
  rank_strictMono := by intro ι _ X Y h; exact rk_strictMono (a := P.incl X) (b := P.incl Y) h

/-- Construction for ultralimits used in `Class.emb_apply`, `Limit.Power.move`. -/
def emb : Emb P.lin L := ⟨P.incl, fun _ => rfl⟩

@[simp] theorem emb_apply (X : P.lin.Sub ι) : P.emb X = P.incl X := rfl
@[simp] theorem rk_incl (X : P.lin.Sub ι) : rk (P.incl X) = rk X := rfl
@[simp] theorem rk_toLin (X : L.Sub ι) (h : P X) : rk (P.toLin X h) = rk X := rfl
@[simp] theorem excess_incl (X Y : P.lin.Sub ι) : exc (P.incl X) (P.incl Y) = exc X Y := rfl
@[simp] theorem dist_incl (X Y : P.lin.Sub ι) : dist (P.incl X) (P.incl Y) = dist X Y := rfl

theorem complete_lin [Complete L] (h : P.Closed) : Complete P.lin :=
  ⟨fun {ι} _ => (P.emb.isometry (ι := ι)).isUniformInducing.completeSpace (P.range_incl (ι := ι) ▸ h ι).isComplete⟩

end Class
end GaussianFoundations
