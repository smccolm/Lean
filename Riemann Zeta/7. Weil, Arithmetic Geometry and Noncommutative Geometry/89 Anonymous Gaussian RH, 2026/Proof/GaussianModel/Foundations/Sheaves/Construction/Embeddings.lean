-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Construction.FormalImages

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub Build
variable {L L' : Lin} [World L] [World L'] [Core L] [Core L'] {ι κ : Type} [Finite ι] [Finite κ]

theorem Pres.val_fibre (p : Pres L ι) (g : Mat ι κ) (q : Pres L κ) : (p.fibre g q).val = p.val ⊓ q.val.comap g := by
  simp only [val, ← Build.map_fibre]
  rw [sheaf_inf (Bdl.prod p.bdl q.bdl) (by in_class), sheaf_ker, sheaf_prod p.bdl q.bdl, ideals_elim, prod_inf, inf_right_comm]

variable (L) in
/-- Construction for embeddings in terms of `Lin`, `World`. -/
def Build.reading : PresentationReading L (Core.lin L) := ⟨fun p => p.val, by simp [Pres.val], fun p => p.val_map, fun p => p.val_fibre⟩

theorem exists_transport (φ : Hom L L') (δ : L.Div →+ L'.Div) (c : ℝ) (pos : ∀ V, δ (V ⊔ 0) = δ V ⊔ 0)
    (b : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → Bdl (φ X))
    (d : ∀ {ι : Type} [Finite ι] (D) {X : L.Sub ι}, Bdl X → deg (fun i => δ (D i)) (φ X) = c * deg D X) :
    ∃ ψ : Hom (Core.lin L) (Core.lin L'), (∀ V, ψ (ideal V) = ideal (δ V)) ∧ ∀ {ι : Type} [Finite ι],
      (∀ X : L.Sub ι, Bdl X → ψ (sheaf X) = sheaf (φ X)) ∧ ∀ F : L.Sheaf ι, sat (ψ F) = φ (sat F) ∧ height (ψ F) = c * height F := by
  have n V (h : 0 ≤ V) : 0 ≤ δ V := by simpa [h] using pos V
  let T {ι : Type} (p : Pres L ι) : Pres L' ι := ⟨p.κ, δ ∘ p.V, φ p.X, p.f, fun k => n _ (p.nonneg k), b p.bdl⟩
  have s {ι : Type} [Finite ι] (p : Pres L ι) : sat (T p).val = φ (sat p.val) := by rw [Pres.sat_val]; simp [T]
  have h {ι : Type} [Finite ι] (p : Pres L ι) : height (T p).val = c * height p.val := by
    rw [Pres.height_val, p.height_val, mul_sub, ← d _ p.bdl, ← d _ p.bundle_presentation_subspace]; simp [T, Pres.K]
  let S : PresentationReading L (Core.lin L') := ⟨fun p => (T p).val, by simp [T, Pres.val, Function.comp_def], fun p => (T p).val_map, fun p g q => by
    rw [← Pres.val_fibre]; simp [T, Pres.val, Sum.comp_elim]⟩
  obtain ⟨ψ, e⟩ := (reading L).exists_hom S exists_pres fun p q l => by
    have e : (p.fibre 1 q).val = p.val := ((reading L).inf p q).trans (inf_eq_left.2 l)
    have e' : (T (p.fibre 1 q)).val = (T p).val ⊓ (T q).val := S.inf p q
    exact inf_eq_left.1 (eq_of_le (F := (T p).val ⊓ (T q).val) (G := (T p).val) inf_le_left (by rw [← e', s, s, e]) (by rw [← e', h, h, e]))
  replace e {ι : Type} [Finite ι] (p : Pres L ι) : ψ p.val = (T p).val := e p
  refine ⟨ψ, fun V => ?_, ⟨fun X b => by simpa [T, Pres.val, Function.comp_def] using e (.of X b), fun F => ?_⟩⟩
  · simpa [T, Pres.val, Function.comp_def, pos, ideal_sup] using e (.of (⊤ : L.Sub Unit) Bdl.top fun _ => V ⊔ 0)
  · obtain ⟨p, rfl⟩ := exists_pres F
    rw [e]; exact ⟨s p, h p⟩

variable (L) in
theorem Build.nonempty_moves : Nonempty (Moves L) := by
  choose ψ i h using fun g => exists_transport (perm (L := L) g).toHom (.id _) 1 (fun _ => rfl) (Invariant.bdl_perm g)
    fun D _ b => by simp [deg, Invariant.vol_perm, Invariant.ht_perm, b]
  refine ⟨⟨ψ, fun g X => ?_, i⟩⟩
  by_cases b : Bdl X
  · exact (h g).1 X b
  · simp [sheaf_of_not_isBundle, b]

end GaussianFoundations.Sheaf
