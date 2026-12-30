-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.Covariances
import GaussianModel.Foundations.ChargedBits.RingActionGraphs

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv

/-- Structure for approximate actions with fields including `𝒟`, `R`, `on`, `exists_on`. See `TestsBoundedBy.Approx.keeps`. -/
structure Rules where
  /-- Field of `Rules` used by `TestsBoundedBy.Approx.subDegree_graph_nonpos`, `TestsBoundedBy.Cut.J.err`. -/
  𝒟 : Divisors
  /-- Field of `Rules` used by `TestsBoundedBy.Approx.keeps`, `TestsBoundedBy.Approx.rk_graph`. -/
  R : Type
  [ring : Ring R]
  /-- Field of `Rules` used by `TestsBoundedBy.Approx.keeps`, `TestsBoundedBy.Rules.Const`. -/
  on : Finset Site → R → Prop
  exists_on (a) : ∃ I, on I a
  /-- Field of `Rules` used by `TestsBoundedBy.Rules.Const`, `TestsBoundedBy.Rules.HasUnits`. -/
  mor : R → 𝒟.group → Prop
  mem_closure (a) : a ∈ Subring.closure {a | ∃ D, mor a D}
  /-- Field of `Rules` used by `TestsBoundedBy.Action.perm_swap_le`. -/
  swap : Site → Site → R
  /-- Field of `Rules` used by `TestsBoundedBy.Action.exists_steps`, `TestsBoundedBy.exists_tensorDegreeStructure_hasSum_le`. -/
  test : ℕ → R
  /-- Field of `Rules` used by `TestsBoundedBy.Action.exists_steps`, `TestsBoundedBy.exists_tensorDegreeStructure_hasSum_le`. -/
  weight : ℕ → NNReal

attribute [instance] Rules.ring

/-- Conditions for approximate actions with fields `bd_perm`, `degreePerm`. See `TestsBoundedBy.bd_move`. -/
class Symmetric {𝒟 : Divisors} (L : Lin) [Sited L] [Deg 𝒟 L] : Prop where
  bd_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bd X → Bd (perm g X)
  degreePerm {ι : Type} [Finite ι] (g D) {X : L.Sub ι} : Bd X → dg D (perm g X) = dg D X

export Symmetric (bd_perm degreePerm)

/-- Structure for approximate actions with fields including `L`, `graph`, `rep`, `bd_graph`. See `TestsBoundedBy.Approx.keeps`. -/
structure Approx (Γ : Rules) where
  /-- Field of `Approx` used by `TestsBoundedBy.Approx.keeps`, `TestsBoundedBy.Approx.rk_graph`. -/
  L : Lin
  [sited : Sited L]
  [deg : Deg Γ.𝒟 L]
  [symmetric : Symmetric (𝒟 := Γ.𝒟) L]
  /-- Field of `Approx` used by `TestsBoundedBy.Approx.rk_graph`, `TestsBoundedBy.Approx.cov_graph`. -/
  graph : Γ.R → Graph L
  rep : IsRep graph
  bd_graph (a) : Bd (graph a)
  on_graph {I a} : Γ.on I a → On I (graph a)
  far {ι : Type} [Finite ι] (X : L.Sub ι) {I a} : Γ.on I a →
    ∃ S : Set Site, S.Countable ∧ ∀ g : Perm Site, (∀ s ∈ I, g s ∉ S) → Sends (perm g (graph a)) X X
  swaps {ι : Type} [Finite ι] (s t) (X : L.Sub ι) : Sends (graph (Γ.swap s t)) X (perm (swap s t) X)

attribute [instance] Approx.sited Approx.deg Approx.symmetric

variable {ι : Type} [Finite ι]

section
variable {𝒟 : Divisors} {L : Lin} [Sited L] [Deg 𝒟 L] [Symmetric L] {X : L.Sub ι}

theorem bd_move (e) (h : Bd X) : Bd (move e X) := let ⟨g, k⟩ := exists_move_eq e X; k ▸ bd_perm g h
theorem subDegree_move (e D) (h : Bd X) : dg D (move e X) = dg D X := let ⟨g, k⟩ := exists_move_eq e X; k ▸ degreePerm g D h

end

namespace Approx
variable {Γ : Rules} (ω : Approx Γ) {I : Finset Site} {a : Γ.R} {X : ω.L.Sub ι} {S : Set Site}

theorem keeps (h : Γ.on I a) (o : On S X) {g : Perm Site} (d : ∀ s ∈ I, g s ∉ S) : Sends (perm g (ω.graph a)) X X := by
  obtain ⟨A, c, H⟩ := ω.far X h
  obtain ⟨T, l, c', o⟩ := On.exists_countable o
  obtain ⟨k, f, m⟩ := exists_copy c' (I.countable_toSet.image g) c
    (Set.disjoint_right.2 (Set.forall_mem_image.2 fun s h x => d s h (l x)))
  rw [← sends_emb (perm k), On.fixed o f, ← perm_mul]
  exact H _ fun s h => Set.disjoint_right.1 m ⟨_, ⟨s, h, rfl⟩, rfl⟩

theorem keeps_odd (a) (X : ω.L.Sub ι) : Sends (move even (ω.graph a)) (move odd X) (move odd X) := by
  obtain ⟨I, h⟩ := Γ.exists_on a
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, e⟩ := Site.exists_extend I.countable_toSet even.injective.injOn
  obtain ⟨k, e'⟩ := Site.exists_extend c odd.injective.injOn
  rw [move_eq (ω.on_graph h) e, move_eq o e']
  exact ω.keeps h (On.image o k) fun s m ⟨t, m', x⟩ => even_ne_odd s t (by rw [← e s m, ← e' t m', x])

@[simp] theorem rk_graph (a) : rk (ω.graph a) = 1 := (ω.rep.isGraph a).rk_eq

@[simp] theorem cov_graph (a) (X : ω.L.Sub ι) : cov (ω.graph a) X = 0 := by
  simp [cov, ((ω.rep.hom (move even).toHom).isGraph a).rk_tens (ω.keeps_odd a X)]

theorem subDegree_graph_nonpos (a D) : dg (Sum.elim (fun _ => 0) D) (ω.graph a) ≤ 0 := by
  simpa [(ω.rep.isGraph a).map_fst] using subDegree_le_map_of_injective (.fst (D := fun _ => 0) (E := D)) (ω.bd_graph a) (ω.rep.isGraph a).inj

/-- `Γ.weight k * (1 - rk ((ω.graph (Γ.test k)).comap .inl))`, as used in `TestsBoundedBy.Approx.fine_nonneg`, `TestsBoundedBy.Cut.sum_fine`. -/
def fine (k : ℕ) : ℝ := Γ.weight k * (1 - rk ((ω.graph (Γ.test k)).comap .inl))

theorem fine_nonneg (k) : 0 ≤ ω.fine k := mul_nonneg (by simp) (sub_nonneg.2 (rk_le_one _))

/-- Conditions for approximate actions with fields `mor`, `summable`. See `TestsBoundedBy.Approx.exists_action`. -/
structure Good : Prop where
  mor {a D} : Γ.mor a D → 0 ≤ dg (Sum.elim (fun _ => 0) fun _ => D) (ω.graph a)
  summable : Summable ω.fine

end Approx
end GaussianFoundations.TestsBoundedBy
