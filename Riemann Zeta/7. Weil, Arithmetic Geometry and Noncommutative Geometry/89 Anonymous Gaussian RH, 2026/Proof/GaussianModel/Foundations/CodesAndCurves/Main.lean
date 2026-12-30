import GaussianModel.Foundations.CodesAndCurves.CodesGiveCurves
import GaussianModel.Foundations.CodesAndCurves.RescaledCodeLimit
import GaussianModel.Foundations.CodesAndCurves.Points
import GaussianModel.Foundations.CodesAndCurves.Growth.Main
import GaussianModel.Foundations.RiemannRoch.Statement
import GaussianModel.Foundations.Limit.Main
import GaussianModel.Foundations.Places.Main

noncomputable section
namespace GaussianFoundations
open Filter Probe RiemannRochFamily
variable {Z : Flow} {b : Bounds Z} {F G : Family Z}

namespace Probe

theorem Rich.linear {P} (h : Rich b P F.A) (low : ∃ a > 0, ∀ z X, Bdl X → dist X (F.A z) < a → a * Z.exp z ≤ ht X) : F.Linear := by
  have r z := (h.rk_eq z).trans (h.rk_eq 1).symm
  have r1 : rk (F.A 1) < 1 := not_le.1 fun l => by
    obtain ⟨a, p, H⟩ := low
    exact p.not_ge (by simpa using H 1 ⊤ Bdl.top (by rwa [eq_of_le_of_rk_le (a := F.A 1) le_top (by simpa), dist_self]))
  refine ⟨h.bdl, r, h.uniformContinuous, ⟨_, h.ht_le⟩, low, b.sites, b.countable, h.on, fun δ d => ?_⟩
  obtain ⟨C, -, H⟩ := h.congruences.exists_neutral h.on h.bdl h.ht_le r r1 d
  exact ⟨C, fun s g z ξ R hg hξ hR hz => (H s g z ξ R hg hξ hR hz).imp fun _ h => ⟨h.1, h.2.2⟩⟩

theorem Rich.derived (h : Rich b Neutral F.A) (d : F.Derived G) : Rich b Neutral G.A := by
  induction d with
  | refl => exact h
  | limit G H ξ Λ _ t ih => exact (Rich.limit Λ ih (fun _ => rfl) t).neutral
  | extension G H φ _ _ e ih => exact funext e ▸ (ih.map φ (Q := ⊤) fun _ _ => trivial).neutral

theorem Rich.solution (h : Rich b Neutral F.A) (G : F.Solution) : Rich b G.Λ.constants.toClass G.A :=
  Rich.limit G.Λ (fun n => h.derived (G.derived_term n)) (fun _ => rfl) G.to_A

end Probe

theorem PrimeDivisors.InheritsDistanceBounds.derived {L : Lin} [World L] {P} {D : PrimeDivisors L P} {A} (h : D.InheritsDistanceBounds A F.A) (d : F.Derived G) : D.InheritsDistanceBounds A G.A := by
  induction d with
  | refl => exact h
  | limit G H ξ Λ _ t ih => exact .limit Λ ih (fun _ => rfl) t
  | extension G H φ _ _ e ih => exact funext e ▸ ih.map φ

instance codesGiveCurves [RiemannRoch] : CodesGiveCurves := by
  refine ⟨fun {Z π L} _ c inj => ?_⟩
  obtain ⟨b, f, lip, ⟨W⟩⟩ := c.exists_windows
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨A, t, f₁⟩ := b.exists_limit Λ (A := fun _ => c.A) (C := fun _ => b.height) (by simpa) tendsto_const_nhds
  let F : Family Z := ⟨L₁, A⟩
  have rich : Rich b Neutral F.A := W.rich f Λ t
  have heir : c.InheritsDistanceBounds c.A F.A := .limit Λ (ξ := 0) (fun _ => .self) (by simp) (by simpa)
  obtain ⟨G⟩ := RiemannRoch.out F <| rich.linear <| have ⟨c₁, e, _⟩ := heir.exists_code f f₁; e ▸ c₁.le_ht
  have rich := rich.solution G
  obtain ⟨c', e, lip', -⟩ := (heir.derived G.derived).exists_code f rich.1
  obtain ⟨X, -, eX, l⟩ := rich.exists_curve (f.injective rich.1 inj) G.sections.some fun u n g z K h =>
    e ▸ c'.rk_translate g z (G.Λ.constants.neutral h) u
  exact ⟨G.L, _, _, _, c', X, eX.trans e.symm, fun h => ⟨lip' h, l (lip h)⟩⟩

end GaussianFoundations
