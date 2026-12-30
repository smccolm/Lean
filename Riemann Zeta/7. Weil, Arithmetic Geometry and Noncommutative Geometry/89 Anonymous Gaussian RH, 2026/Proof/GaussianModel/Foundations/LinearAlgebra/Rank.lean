-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.LinearAlgebra.Basic
import GaussianModel.Foundations.LinearAlgebra.Lattice

noncomputable section
namespace GaussianFoundations
open Lin.Sub

/-- Structure for rank with fields `rank`, `rank_top`, `rank_exact`, `rank_strictMono`. See `rk_pi`. -/
class Ranked (L : Lin) where
  /-- Field of `Ranked` used by `Ranked.rank_bot`, `Ranked.rank_map`. -/
  rank {ι : Type} : L.Sub ι → ℝ
  rank_top : rank (⊤ : L.Sub Unit) = 1
  rank_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rank (X ⊓ ker f) + rank (X.map f) = rank X
  rank_strictMono {ι : Type} [Finite ι] : StrictMono (rank (ι := ι))

variable {L : Lin} [Ranked L] {ι κ α : Type} [Finite ι] [Finite κ]

namespace Ranked

theorem rank_bot : rank (⊥ : L.Sub ι) = 0 := by simpa using rank_exact (1 : Mat ι ι) (⊥ : L.Sub ι)

theorem rank_map {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} (h : ∀ x ∈ X, f.app x = 0 → x = 0) (e : X.map f = Y) :
    rank Y = rank X := by
  have : X ⊓ ker f = ⊥ := le_bot_iff.1 fun x hx => h x hx.1 hx.2
  simpa [this, rank_bot, e] using rank_exact f X

theorem rank_prod (X : L.Sub ι) (Y : L.Sub κ) : rank (X.prod Y) = rank X + rank Y := by
  rw [← rank_exact .fst, add_comm]; congr 1
  · congr 1; ext x
    exact ⟨by rintro ⟨y, h, rfl⟩; exact h.1, fun h => ⟨Sum.elim x 0, by simpa using h, by simp⟩⟩
  · refine rank_map (f := .inr) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)
    · rw [map_le_iff]; intro x h; simpa [funext_iff] using h
    · exact ⟨fun k => x (.inr k), (mem_prod.1 h.1).2, by simp_all [funext_iff]⟩

instance : RankLattice (L.Sub ι) where
  rk := rank
  rk_bot := rank_bot
  rk_strictMono := rank_strictMono
  rk_sup_add_inf X Y := by
    rw [← rank_prod X Y, ← rank_exact (.fst + .snd) (X.prod Y), ← Lin.Sub.sup_eq_map, add_comm]; congr 1
    refine (rank_map (f := .pair 1 (-1)) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)).symm
    · rw [map_le_iff]; intro x h; simpa [funext_iff] using ⟨h.1, neg_mem (s := Y) h.2⟩
    · have e i : x (.inl i) = -x (.inr i) := by simp_all [funext_iff, eq_neg_iff_add_eq_zero]
      refine ⟨fun k => x (.inl k), ⟨(mem_prod.1 h.1).1, ?_⟩, by simp [funext_iff, e]⟩
      simp only [e]; exact neg_mem (s := Y) (mem_prod.1 h.1).2

end Ranked

theorem rk_exact (f : Mat ι κ) (X : L.Sub ι) : rk (X ⊓ ker f) + rk (X.map f) = rk X := Ranked.rank_exact f X
theorem rk_map_le (f : Mat ι κ) (X : L.Sub ι) : rk (X.map f) ≤ rk X := by linarith [rk_exact f X, rk_nonneg (X ⊓ ker f)]
theorem rk_map_eq {f : Mat ι κ} {X : L.Sub ι} (h : ∀ x ∈ X, f.app x = 0 → x = 0) : rk (X.map f) = rk X := Ranked.rank_map h rfl
@[simp] theorem rk_prod (X : L.Sub ι) (Y : L.Sub κ) : rk (X.prod Y) = rk X + rk Y := Ranked.rank_prod X Y

theorem Lin.Sub.reindex_eq_map {L : Lin} (e : ι ≃ κ) (X : L.Sub ι) : X.reindex e = X.map (.pull e.symm) := by
  ext x; exact ⟨fun h => ⟨_, mem_reindex.1 h, by simp⟩, by rintro ⟨x, h, rfl⟩; simpa using h⟩

@[simp] theorem rk_reindex (e : ι ≃ κ) (X : L.Sub ι) : rk (X.reindex e) = rk X := by
  rw [reindex_eq_map]; exact rk_map_eq fun x _ h => funext fun i => by simpa using congrFun h (e i)

@[simp] theorem rk_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) : rk (sigma X) = ∑ a, rk (X a) := by
  revert ι
  refine Fintype.induction_empty_option (P := fun α _ => ∀ {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)),
    rk (sigma X) = ∑ a, rk (X a)) (fun α β _ e h ι _ X => ?_) (fun X => ?_) (fun α _ h ι _ X => ?_) α
  · let _ := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← h, ← rk_reindex e.sigmaCongrLeft]; congr 1; ext
    simpa using e.surjective.forall
  · simp; ext; simp [funext_iff]
  · let e : ι none ⊕ (Σ a, ι (some a)) ≃ Σ a, ι a :=
      ⟨Sum.elim (⟨none, ·⟩) fun x => ⟨_, x.2⟩, fun | ⟨none, x⟩ => .inl x | ⟨some a, x⟩ => .inr ⟨a, x⟩,
        by rintro (_ | _) <;> rfl, by rintro ⟨_ | _, _⟩ <;> rfl⟩
    rw [Fintype.sum_option, ← h, ← rk_prod, ← rk_reindex e]; congr 1; ext; simp [Option.forall, e]

@[simp] theorem rk_pi [Fintype α] (X : α → L.Sub ι) : rk (pi X) = ∑ a, rk (X a) := by
  rw [← rk_sigma, ← rk_reindex (Equiv.sigmaEquivProd α ι)]; congr 1; ext; simp

@[simp] theorem rk_right (X : L.Sub ι) : rk (X.right κ) = Nat.card κ * rk X := by
  have := Fintype.ofFinite κ; simp [right]

@[simp] theorem rk_left (X : L.Sub ι) : rk (X.left κ) = Nat.card κ * rk X := by
  rw [← rk_right, ← rk_reindex (Equiv.prodComm κ ι)]; congr 1; ext; simp

@[simp] theorem rk_pow (Q : L.Sub Unit) : rk (Q.pow ι) = Nat.card ι * rk Q := by
  rw [← rk_right, ← rk_reindex (Equiv.prodPUnit ι)]; congr 1; ext; simp

@[simp] theorem rk_top : rk (⊤ : L.Sub ι) = Nat.card ι := by
  rw [show (⊤ : L.Sub ι) = pow ι ⊤ by ext; simp, rk_pow, show rk (⊤ : L.Sub Unit) = 1 from Ranked.rank_top, mul_one]

theorem rk_le_card (X : L.Sub ι) : rk X ≤ Nat.card ι := by simpa using rk_mono (le_top (a := X))
theorem rk_le_one (X : L.Sub Unit) : rk X ≤ 1 := by simpa using rk_le_card X

theorem rk_comap (f : Mat ι κ) (Y : L.Sub κ) : rk (Y.comap f) = Nat.card ι - exc (map f ⊤) Y := by
  have h := rk_exact f (⊤ ⊓ Y.comap f)
  rw [map_inf_comap, top_inf_eq, inf_eq_right.2 (comap_mono f bot_le)] at h
  have := rk_exact f (⊤ : L.Sub ι)
  rw [top_inf_eq, rk_top] at this; rw [excess_eq_rank_sub_rank_inf₂]; linarith

theorem excess_map_le₃ (f : Mat ι κ) (X Y : L.Sub ι) : exc (X.map f) (Y.map f) ≤ exc X Y := by
  rw [exc, exc, ← Lin.Sub.map_sup]
  linarith [rk_exact f (X ⊔ Y), rk_exact f Y, rk_mono (inf_le_inf_right (ker f) (le_sup_right : Y ≤ X ⊔ Y))]

theorem excess_comap_le₄ (f : Mat ι κ) (X Y : L.Sub κ) : exc (X.comap f) (Y.comap f) ≤ exc X Y := by
  have := excess_triangle₄ (map f ⊤) X (X ⊓ Y)
  rw [excess_of_ge₂ (inf_le_left : X ⊓ Y ≤ X)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂ X, ← comap_inf, rk_comap, rk_comap]; linarith

theorem dist_map_le (f : Mat ι κ) (X Y : L.Sub ι) : dist (X.map f) (Y.map f) ≤ dist X Y := add_le_add (excess_map_le₃ ..) (excess_map_le₃ ..)
theorem dist_comap_le (f : Mat ι κ) (X Y : L.Sub κ) : dist (X.comap f) (Y.comap f) ≤ dist X Y :=
  add_le_add (excess_comap_le₄ ..) (excess_comap_le₄ ..)

@[fun_prop] theorem Lin.Sub.continuous_map (f : Mat ι κ) : Continuous (map (L := L) f) := (LipschitzWith.mk_one (dist_map_le f)).continuous
@[fun_prop] theorem Lin.Sub.continuous_comap (f : Mat ι κ) : Continuous (comap (L := L) f) :=
  (LipschitzWith.mk_one (dist_comap_le f)).continuous

/-- Conditions for rank with fields `complete`. See `World.toComplete`. -/
class Complete (L : Lin) [Ranked L] : Prop where
  complete {ι : Type} [Finite ι] : CompleteSpace (L.Sub ι)

attribute [instance] Complete.complete

end GaussianFoundations
