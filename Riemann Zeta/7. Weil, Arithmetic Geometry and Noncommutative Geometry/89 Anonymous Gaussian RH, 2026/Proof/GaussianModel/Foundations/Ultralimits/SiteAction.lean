-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Basic
import GaussianModel.Foundations.Sites.Supports

noncomputable section
namespace GaussianFoundations
open Lin.Sub Equiv
variable {L K : Lin} {ι κ : Type} [Finite ι] [Finite κ] {S T A B : Set Site}

theorem Site.exists_move_off (hS : S.Countable) (hA : A.Countable) (hB : B.Countable) (d : Disjoint S B) :
    ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ Disjoint B (g '' A) := by
  obtain ⟨g, fix, h⟩ := exists_copy (T := A \ S) hS (hA.mono fun _ h => h.1) hB Set.disjoint_sdiff_right
  refine ⟨g, fix, (d.symm.union_right h).mono_right ?_⟩
  rintro _ ⟨s, m, rfl⟩
  by_cases e : s ∈ S
  exacts [.inl ((fix s e).symm ▸ e), .inr ⟨s, ⟨m, e⟩, rfl⟩]

theorem Site.exists_move_apart (hS : S.Countable) (hT : T.Countable) (hA : A.Countable) (hB : B.Countable) (d : Disjoint S T) :
    ∃ g h : Perm Site, (∀ s ∈ S, g s = s) ∧ (∀ s ∈ T, h s = s) ∧ Disjoint (g '' A) (h '' B) :=
  let ⟨g, e, d⟩ := exists_move_off hS hA hT d
  let ⟨h, e'⟩ := exists_move_off hT hB (hA.image g) d
  ⟨g, h, e, e'⟩

/-- Construction for site action used in `SiteAction.tensor`. -/
abbrev Tensor.ofRepresentatives [Sited K] (R : ∀ {ι : Type} [Finite ι], Set Site → K.Sub ι → Prop)
    (ex : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), ∃ S, S.Countable ∧ R S X)
    (image : ∀ {ι : Type} [Finite ι] {S} {X : K.Sub ι} (g : Perm Site), R S X → R (g '' S) (perm g X))
    (mul : ∀ {ι κ : Type} [Finite ι] [Finite κ] {S T} {X : K.Sub ι} {Y : K.Sub κ},
      S.Countable → T.Countable → Disjoint S T → R S X → R T Y → rk (X.tens Y) = rk X * rk Y) : Tensor K where
  rk_tens := by
    rintro ι κ _ _ S X Y ⟨T, s, c, e⟩ ⟨T', s', c', e'⟩
    obtain ⟨A, a, x⟩ := ex X; obtain ⟨B, b, y⟩ := ex Y
    obtain ⟨g, h, f, f', d⟩ := Site.exists_move_apart c c' a b (disjoint_compl_right.mono s s')
    exact mul (a.image g) (b.image h) d (e g f ▸ image g x) (e' h f' ▸ image h y)

/-- Structure for site action with fields `act`, `one`, `mul`, `exists_fixed`. See `SiteAction.exists_emb`. -/
structure SiteAction (L : Lin) where
  /-- Field of `SiteAction` used by `SiteAction.exists_emb`, `SiteAction.sited_perm`. -/
  act : Perm Site → Hom L L
  one {ι : Type} [Finite ι] (X : L.Sub ι) : act 1 X = X
  mul {ι : Type} [Finite ι] (g h) (X : L.Sub ι) : act (g * h) X = act g (act h X)
  exists_fixed {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ S : Set Site, S.Countable ∧ ∀ g : Perm Site, (∀ s ∈ S, g s = s) → act g X = X

namespace SiteAction
variable (a : SiteAction L)

/-- `∀ g : Perm Site, (∀ s ∈ S, g s = s) → a.act g X = X`, as used in `SiteAction.Supports.image`, `SiteAction.tensor`. -/
def Supports (S : Set Site) (X : L.Sub ι) : Prop := ∀ g : Perm Site, (∀ s ∈ S, g s = s) → a.act g X = X

theorem Supports.image {a : SiteAction L} {X : L.Sub ι} (h : a.Supports S X) (g : Perm Site) : a.Supports (g '' S) (a.act g X) := fun k f => by
  simpa [← a.mul, ← mul_assoc] using congrArg (fun X => a.act g X) (h (g⁻¹ * k * g) fun s m => by simp [f _ ⟨s, m, rfl⟩])

section
variable [Ranked K] (φ : Hom L K) (s : φ.Surjective) (h : ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), rk (φ (a.act g X)) = rk (φ X))
include s h

theorem exists_emb (g) : ∃ ψ : Emb K K, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ψ (φ X) = φ (a.act g X) := by
  obtain ⟨ψ, e⟩ := φ.exists_hom s (φ.comp (a.act g)) fun X Y l => by
    have := h g (X ⊔ Y)
    simp only [Hom.map_sup, sup_eq_right.2 l] at this
    rw [← excess_eq_zero₂, exc]; simp [this, h]
  exact ⟨⟨ψ, fun X => by obtain ⟨X, rfl⟩ := s X; simp [e, h]⟩, e⟩

/-- Construction for site action used in `SiteAction.sited_perm`. -/
abbrev sited : Sited K :=
  have e g {ι : Type} [Finite ι] (X : L.Sub ι) := (a.exists_emb φ s h g).choose_spec X
  { perm g := (a.exists_emb φ s h g).choose
    perm_one X := by obtain ⟨X, rfl⟩ := s X; rw [e, a.one]
    perm_mul g k X := by obtain ⟨X, rfl⟩ := s X; rw [e, e, e, a.mul]
    exists_fixed X := by
      obtain ⟨X, rfl⟩ := s X
      exact (a.exists_fixed X).imp fun _ m => ⟨m.1, fun g f => by rw [e, m.2 g f]⟩ }

theorem sited_perm (g) (X : L.Sub ι) : (a.sited φ s h).perm g (φ X) = φ (a.act g X) := (a.exists_emb φ s h g).choose_spec X

end

/-- Construction for site action in terms of `Lin`, `SiteAction`. -/
abbrev tensor [Sited K] (φ : Hom L K) (s : φ.Surjective) (e : ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), perm g (φ X) = φ (a.act g X))
    (mul : ∀ {ι κ : Type} [Finite ι] [Finite κ] {S T} {X : L.Sub ι} {Y : L.Sub κ}, S.Countable → T.Countable → Disjoint S T →
      a.Supports S X → a.Supports T Y → rk (φ (X.tens Y)) = rk (φ X) * rk (φ Y)) : Tensor K :=
  .ofRepresentatives (fun S Y => ∃ X, a.Supports S X ∧ φ X = Y)
    (fun Y => let ⟨X, q⟩ := s Y; (a.exists_fixed X).imp fun _ m => ⟨m.1, X, m.2, q⟩)
    (by rintro ι _ S _ g ⟨X, m, rfl⟩; exact ⟨_, m.image g, (e ..).symm⟩)
    (by rintro ι κ _ _ S T _ _ c c' d ⟨X, m, rfl⟩ ⟨Y, m', rfl⟩; simpa [tens] using mul c c' d m m')

end SiteAction

namespace Class

/-- Construction for site action used in `Class.on_incl`, `Class.incl_perm`. -/
abbrev stableClassSited [Sited L] (P : Class L) (h : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → P (perm g X)) : Sited P.lin where
  perm g := ⟨⟨⟨fun X => P.toLin _ (h g (P.incl_mem X)), by simp [← P.incl_eq_iff], by simp [← P.incl_eq_iff],
    fun l => P.incl_le_iff.1 <| by simpa using (perm g).mono (P.incl.mono l)⟩,
    fun _ _ => P.incl_eq_iff.1 (by simp), fun _ _ => P.incl_eq_iff.1 (by simp)⟩, by simp⟩
  perm_one := by simp
  perm_mul := by simp [perm_mul]
  exists_fixed X := (Sited.exists_fixed (P.incl X)).imp fun _ m => ⟨m.1, fun g f => P.incl_eq_iff.1 (m.2 g f)⟩

theorem incl_perm [Sited L] (P : Class L) (h) (g) (X : P.lin.Sub ι) : P.incl ((P.stableClassSited @h).perm g X) = perm g (P.incl X) := rfl

theorem on_incl [Sited L] (P : Class L) (h) {X : P.lin.Sub ι} : letI := P.stableClassSited @h; On S (P.incl X) ↔ On S X := by
  simp only [On, ← P.incl_eq_iff]; rfl

/-- Construction for site action in terms of `Lin`, `Tensor`. -/
abbrev linTensor [Tensor L] (P : Class L) (h : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → P (perm g X)) : Tensor P.lin where
  toSited := P.stableClassSited h
  rk_tens x y := by
    rw [← P.rk_incl, Lin.Sub.tens, Hom.map_inf, Lax.map_left, Lax.map_right]
    exact Tensor.rk_tens ((P.on_incl h).2 x) ((P.on_incl h).2 y)

end Class
end GaussianFoundations
