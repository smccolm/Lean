-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Henkin

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

/-- Structure for quotient with fields `rank`, `top`, `exact`, `mono`. See `Prerank.rk_proj`. -/
structure Prerank (L : Lin) where
  /-- Field of `Prerank` used by `Prerank.rank_bot`, `Prerank.rank_map`. -/
  rank : ∀ {ι : Type} [Finite ι], L.Sub ι → ℝ
  top : rank (⊤ : L.Sub Unit) = 1
  exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rank (X ⊓ ker f) + rank (X.map f) = rank X
  mono {ι : Type} [Finite ι] {X Y : L.Sub ι} : X ≤ Y → rank X ≤ rank Y

namespace Prerank
variable (r : Prerank L) {X Y : L.Sub ι}

theorem rank_bot : r.rank (⊥ : L.Sub ι) = 0 := by simpa using r.exact (1 : Mat ι ι) ⊥

theorem rank_map {f : Mat ι κ} {Y : L.Sub κ} (h : ∀ x ∈ X, f.app x = 0 → x = 0) (e : X.map f = Y) : r.rank Y = r.rank X := by
  have : X ⊓ ker f = ⊥ := le_bot_iff.1 fun x hx => h x hx.1 hx.2
  simpa [this, rank_bot, e] using r.exact f X

theorem rank_comap (f : Mat κ ι) (X : L.Sub ι) : r.rank (X.comap f) = r.rank (ker f) + r.rank (X ⊓ map f ⊤) := by
  have h := r.exact f (⊤ ⊓ X.comap f)
  rwa [map_inf_comap, top_inf_eq, inf_eq_right.2 (comap_mono f bot_le), inf_comm, eq_comm] at h

theorem rank_prod (X : L.Sub ι) (Y : L.Sub κ) : r.rank (X.prod Y) = r.rank X + r.rank Y := by
  rw [← r.exact .fst, add_comm]; congr 1
  · congr 1; ext x
    exact ⟨by rintro ⟨y, h, rfl⟩; exact h.1, fun h => ⟨Sum.elim x 0, by simpa using h, by simp⟩⟩
  · refine r.rank_map (f := .inr) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)
    · rw [map_le_iff]; intro x h; simpa [funext_iff] using h
    · exact ⟨fun k => x (.inr k), (mem_prod.1 h.1).2, by simp_all [funext_iff]⟩

theorem rank_sup_add_inf (X Y : L.Sub ι) : r.rank (X ⊔ Y) + r.rank (X ⊓ Y) = r.rank X + r.rank Y := by
  rw [← r.rank_prod X Y, ← r.exact (.fst + .snd) (X.prod Y), ← Lin.Sub.sup_eq_map, add_comm]; congr 1
  refine (r.rank_map (f := .pair 1 (-1)) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)).symm
  · rw [map_le_iff]; intro x h; simpa [funext_iff] using ⟨h.1, neg_mem (s := Y) h.2⟩
  · have e i : x (.inl i) = -x (.inr i) := by simp_all [funext_iff, eq_neg_iff_add_eq_zero]
    refine ⟨fun k => x (.inl k), ⟨(mem_prod.1 h.1).1, ?_⟩, by simp [funext_iff, e]⟩
    simp only [e]; exact neg_mem (s := Y) (mem_prod.1 h.1).2

theorem inf_null (h : r.rank X ≤ r.rank (X ⊓ Y)) (Z : L.Sub ι) : r.rank (X ⊓ Z) ≤ r.rank (X ⊓ Y ⊓ Z) := by
  have := r.rank_sup_add_inf (X ⊓ Y) (X ⊓ Z)
  rw [← inf_inf_distrib_left, ← inf_assoc] at this
  linarith [r.mono (sup_le inf_le_left inf_le_left : X ⊓ Y ⊔ X ⊓ Z ≤ X)]

/-- Construction for quotient used in `Prerank.Quot`, `Prerank.proj`. -/
def null : Null L where
  le X Y := r.rank X ≤ r.rank (X ⊓ Y)
  of_le h := by simp [h]
  trans {ι _ X Y Z} h h' := h.trans <| (r.mono (by order)).trans <| (r.inf_null h' X).trans (r.mono (by order))
  le_inf {ι _ X Y Z} h h' := h'.trans (inf_assoc X Y Z ▸ r.inf_null h Z)
  map f X Y h := by
    linarith [r.exact f X, r.exact f (X ⊓ Y), r.mono (inf_le_inf_right (ker f) (inf_le_left : X ⊓ Y ≤ X)),
      r.mono ((gc f).monotone_l.map_inf_le X Y)]
  comap f X Y h := by rw [← comap_inf, r.rank_comap f X, r.rank_comap f (X ⊓ Y)]; linarith [r.inf_null h (map f ⊤)]

/-- `r.null.Quot`, as used in `Prerank.rk_proj`, `Prerank.dist_proj`. -/
def Quot : Lin := r.null.Quot
/-- `r.null.proj`, as used in `Prerank.rk_proj`, `Prerank.dist_proj`. -/
def proj : Hom L r.Quot := r.null.proj

theorem proj_surjective : r.proj.Surjective := r.null.proj_surjective
theorem proj_le_iff : r.proj X ≤ r.proj Y ↔ r.rank X ≤ r.rank (X ⊓ Y) := r.null.proj_le_iff

private theorem rank_choose (X : L.Sub ι) : r.rank (r.proj_surjective (r.proj X)).choose = r.rank X :=
  have h := (r.proj_surjective (r.proj X)).choose_spec
  ((r.proj_le_iff.1 h.le).trans (r.mono inf_le_right)).antisymm ((r.proj_le_iff.1 h.ge).trans (r.mono inf_le_right))

instance : Ranked r.Quot :=
  .of (fun X => r.rank (r.proj_surjective X).choose) (by rw [← r.proj.map_top, rank_choose, r.top])
    (fun f X => by
      obtain ⟨X, rfl⟩ := r.proj_surjective X
      rw [show r.proj X ⊓ ker f = r.proj (X ⊓ ker f) by simp, ← r.proj.map_map, rank_choose, rank_choose, rank_choose, r.exact])
    (by
      intro ι _ X Y h
      obtain ⟨X, rfl⟩ := r.proj_surjective X; obtain ⟨Y, rfl⟩ := r.proj_surjective Y
      dsimp only
      rw [← inf_eq_right.2 h.le, ← r.proj.map_inf, rank_choose, rank_choose, ← not_le, ← proj_le_iff]; exact h.not_ge)

@[simp] theorem rk_proj (X : L.Sub ι) : rk (r.proj X) = r.rank X := (dite_eq_left ‹Finite ι›).trans (r.rank_choose X)

theorem excess_proj₂ (X Y : L.Sub ι) : exc (r.proj X) (r.proj Y) = r.rank (X ⊔ Y) - r.rank Y := by
  rw [exc, ← r.proj.map_sup, rk_proj, rk_proj]

theorem dist_proj (X Y : L.Sub ι) : dist (r.proj X) (r.proj Y) = r.rank (X ⊔ Y) - r.rank (X ⊓ Y) := by
  rw [dist_eq_rk, ← r.proj.map_sup, ← r.proj.map_inf, rk_proj, rk_proj]

theorem exists_quotient :
    ∃ (L' : Lin) (_ : Ranked L') (φ : Hom L L'), φ.Surjective ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), rk (φ X) = r.rank X :=
  ⟨_, _, _, r.proj_surjective, r.rk_proj⟩

end Prerank
end GaussianFoundations
