-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.DirectSums
import GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub
variable {K β ι : Type} {T : Finset K} {F : β → Finset K} {L L' : Lin}

/-- Conditions for direct sums with fields `subset`, `unique`. See `Theta.Bubble.Parts.sum`. -/
structure Parts (T : Finset K) (F : β → Finset K) : Prop where
  subset (b) : F b ⊆ T
  unique : ∀ a ∈ T, ∃! b, a ∈ F b

namespace Parts
variable (h : Parts T F)

/-- `(⟨p.1, h.subset b p.1.2⟩, p.2)`, as used in `Theta.Bubble.Parts.mem_glue`, `Theta.Bubble.Parts.map_glue`. -/
abbrev incl (b : β) (p : F b × ι) : T × ι := (⟨p.1, h.subset b p.1.2⟩, p.2)

theorem bijective : Function.Bijective fun x : Σ b, F b × ι => h.incl x.1 x.2 := by
  refine ⟨?_, fun p => let ⟨b, m, _⟩ := h.unique _ p.1.2; ⟨⟨b, ⟨_, m⟩, p.2⟩, rfl⟩⟩
  rintro ⟨b, ⟨a, m⟩, i⟩ ⟨b', ⟨a', m'⟩, i'⟩ ⟨⟩
  obtain rfl := (h.unique _ (h.subset _ m)).unique m m'; rfl

include h in
theorem sum [Fintype β] (f : K → ℝ) : ∑ a ∈ T, f a = ∑ b, ∑ a ∈ F b, f a := by
  simpa [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_attach] using ((h.bijective (ι := Unit)).sum_comp fun p => f p.1).symm

variable [Finite β] [Finite ι] (Y Z : ∀ b, L.Sub (F b × ι))

/-- `(sigma Y).reindex (.ofBijective _ h.bijective)`, as used in `Theta.Bubble.Parts.rk_glue`, `Theta.Bubble.Parts.glue_pi`. -/
def glue : L.Sub (T × ι) := (sigma Y).reindex (.ofBijective _ h.bijective)

@[simp] theorem mem_glue {x} : x ∈ h.glue Y ↔ ∀ b, (fun p => x (h.incl b p)) ∈ Y b := by simp [glue]
theorem glue_inf : (h.glue fun b => Y b ⊓ Z b) = h.glue Y ⊓ h.glue Z := by simp [glue, sigma_inf, reindex_inf]
theorem lax_glue (φ : Lax L L') : φ (h.glue Y) = h.glue fun b => φ (Y b) := by simp [glue]
theorem rk_glue [Ranked L] [Fintype β] : rk (h.glue Y) = ∑ b, rk (Y b) := by simp [glue]
theorem dist_glue [Ranked L] [Fintype β] : dist (h.glue Y) (h.glue Z) = ∑ b, dist (Y b) (Z b) := by simp [glue]

theorem glue_pi (Y : β → K → L.Sub ι) (Z : K → L.Sub ι) (e : ∀ b, ∀ a ∈ F b, Y b a = Z a) :
    (h.glue fun b => pi fun a => Y b a) = pi fun a : T => Z a := by
  ext x
  simp only [mem_glue, mem_pi, e _ _ (Subtype.prop _)]
  exact ⟨fun H a => let ⟨b, m, _⟩ := h.unique _ a.2; H b ⟨a, m⟩, fun H b a => H ⟨a, h.subset b a.2⟩⟩

theorem map_glue {T' : Finset K} {F' : β → Finset K} (h' : Parts T' F') {κ : Type} [Finite κ] (f : T' × κ → T × ι)
    (g : ∀ b, F' b × κ → F b × ι) (e : ∀ b p, f (h'.incl b p) = h.incl b (g b p)) :
    (h.glue Y).map (.pull f) = h'.glue fun b => (Y b).map (.pull (g b)) := by
  refine le_antisymm (map_le_iff.2 fun x m => (h'.mem_glue _).2 fun b => ⟨_, (h.mem_glue _).1 m b, by simp [e]⟩) fun y m => ?_
  choose x m q using fun b => mem_map.1 ((h'.mem_glue _).1 m b)
  obtain ⟨z, hz⟩ := (h.bijective (ι := ι)).1.surjective_comp_right fun p => x p.1 p.2
  replace hz b p : z (h.incl b p) = x b p := congrFun hz ⟨b, p⟩
  refine mem_map.2 ⟨z, by simpa [hz], funext (h'.bijective.2.forall.2 fun p => ?_)⟩
  simpa [e, hz] using congrFun (q p.1) p.2

end GaussianFoundations.Theta.Bubble.Parts
