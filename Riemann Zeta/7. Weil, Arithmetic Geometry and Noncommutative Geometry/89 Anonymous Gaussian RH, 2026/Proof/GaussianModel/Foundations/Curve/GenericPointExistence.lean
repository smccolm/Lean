-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Curve.GenericPoint
import GaussianModel.Foundations.Places.Values

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Equiv Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {P : Class L}

/-- Construction for generic point existence used in `PartialRankEmbedding.closed_agree`. -/
def PartialRankEmbedding.agree (φ ψ : PartialRankEmbedding P L) (v : L.Place) (n : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → Neutral (ψ X)) : Class L :=
  P.sep (fun X => val v (φ X) = val v (ψ X)) (by simp)
    (fun X Y h h' e e' => eq_of_le_of_rk_le
      (by rw [φ.map_inf h h', ψ.map_inf h h', val_inf v (n h) (n h'), ← e, ← e']; exact Lax.inf_le ..)
      (by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (P.inf h h'), le_rfl]))
    (fun f X h e => .symm <| eq_of_le_of_rk_le (by rw [φ.map_map f h, ψ.map_map f h, val_map v f (n h), ← e]; exact Lax.map_le ..)
      (by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (P.map h), le_rfl]))
    fun f X h e => eq_of_le_of_rk_le (by rw [φ.map_comap f h, ψ.map_comap f h, val_comap v f (n h), ← e]; exact Lax.comap_le ..)
      (by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (P.comap h), le_rfl])

theorem PartialRankEmbedding.closed_agree (φ ψ : PartialRankEmbedding P L) (v : L.Place) (n) (h : P.Closed) : (φ.agree ψ v @n).Closed := fun ι _ =>
  (h ι).isClosed_eq ((val v).continuous.comp_continuousOn φ.continuousOn) ((val v).continuous.comp_continuousOn ψ.continuousOn)

namespace Curve
variable (c : Curve L Z) {X K : L.Sub ι} {v : L.Place}

theorem dist_val_const (v : L.Place) (h : c.C X) (h' : c.C K) : dist (val v X) (val v K) = dist X K := by
  rw [dist_eq_rk, dist_eq_rk, ← val_sup v (c.C.neutral h) (c.C.neutral h'), ← val_inf v (c.C.neutral h) (c.C.neutral h')]
  simp only [Spec.rk_eq]

open Classical in
/-- `if h : ∃ K, c.C K ∧ val v X = val v K then h.choose else ⊥`, as used in `Curve.constAt_eq`, `Curve.constAt_perm`. -/
def constAt (v : L.Place) (X : L.Sub ι) : L.Sub ι := if h : ∃ K, c.C K ∧ val v X = val v K then h.choose else ⊥

theorem constAt_eq (k : c.C K) (e : val v X = val v K) : c.constAt v X = K := by
  have h : ∃ K, c.C K ∧ val v X = val v K := ⟨K, k, e⟩
  rw [constAt, dite_eq_left h, ← dist_eq_zero, ← c.dist_val_const v h.choose_spec.1 k, ← h.choose_spec.2, e, dist_self]

theorem const_constAt : c.C (c.constAt v X) := by unfold constAt; split_ifs with h; exacts [h.choose_spec.1, c.C.bot]

theorem constAt_perm (g) : c.constAt v (perm g X) = perm g (c.constAt v X) := by
  by_cases h : ∃ K, c.C K ∧ val v X = val v K
  · obtain ⟨K, k, e⟩ := h
    rw [c.constAt_eq k e, c.constAt_eq (c.const_perm.2 k)]; simp only [val_perm, e]
  · rw [constAt, constAt, dite_eq_right h, dite_eq_right, Lax.map_bot]
    exact fun ⟨K, k, e⟩ => h ⟨perm g⁻¹ K, c.const_perm.2 k, by rw [val_perm, ← e, val_perm, perm_inv_perm]⟩

/-- Construction for generic point existence used in `Curve.exists_over`, `Curve.exists_point`. -/
abbrev Over (D : Class L) (G : Set (Perm Site)) : Class L := D.span fun p : G × Z => perm p.1.1 (c.A p.2)

theorem exists_point {D G Y} (l : D ≤ c.C.toClass) (one : 1 ∈ G) (h : IsGeneric c.C c.A D G Y) {s}
    (pure : ∀ z, val v (c.A z) = val v (Y (z * s))) : ∃ y : c.Point, y.Dom = c.Over D G ∧ ∀ z, y (c.A z) = Y z := by
  have r : SameRanks (.id D) (fun p : G × Z => perm p.1.1 (c.A p.2)) fun p => perm p.1.1 (Y p.2) :=
    .of_pi fun n g K k => h.rk_eq n _ _ K (fun k => (g k).1.2) k
  have closed : (c.Over D G).Closed := Class.closed_span _ _
  have code (g : G) z : c.Over D G (perm g.1 (c.A z)) := D.span_self (fun p : G × Z => perm p.1.1 (c.A p.2)) (g, z)
  have alg : c.Over D G ≤ c.Alg := c.closed_alg.span_le.2 ⟨fun _ _ _ h => c.alg_of_const (l h), by simp [alg_code]⟩
  have const {ι : Type} [Finite ι] {X : L.Sub ι} : c.Over D G X → c.C (r.extend X) :=
    r.extend.mem_of_span c.closed_const (fun X m => by simpa [m] using l m) fun g => by rw [r.extend_gen]; exact c.const_perm.2 (h.const _)
  have agree := (((c.tr s⁻¹).restrict alg).closed_agree r.extend v (fun m => c.C.neutral (const m)) closed).span_le.2
    (show D ≤ _ ∧ ∀ p : G × Z, _ from ⟨fun _ _ X m => ⟨D.le_span _ m, by simp [m, l m]⟩,
      fun p => ⟨code p.1 p.2, by beta_reduce; rw [r.extend_gen p]; simp [val_perm, pure]⟩⟩)
  have e {ι : Type} [Finite ι] (X : L.Sub ι) : r.extend.orElse (fun X => c.constAt v (c.tr s⁻¹ X)) X = c.constAt v (c.tr s⁻¹ X) := by
    classical exact ite_eq_right_iff.2 fun m => (c.constAt_eq (const m) (agree m).2).symm
  refine ⟨{ Dom := c.Over D G, emb := r.extend.orElse fun X => c.constAt v (c.tr s⁻¹ X), closed
            dom_code z := by simpa using code ⟨1, one⟩ z
            dom_tr u X m := ?_
            dom_le p d a := p.span_le.2 ⟨(le_inf (D.le_span _) l).trans d, fun _ => a _ _ (code _ _)⟩
            const X := e X ▸ c.const_constAt
            map_const m := (e _).trans (c.constAt_eq m (by simp [m]))
            map_perm g X := by rw [e, e, tr_perm, constAt_perm] }, rfl, fun z => (e _).trans (c.constAt_eq (h.const z) (by simp [pure]))⟩
  exact (((c.tr u).closed_preimage c.closed_alg closed).span_le.2
    ⟨fun _ _ X m => ⟨c.alg_of_const (l m), by simpa [l m] using D.le_span _ m⟩, fun p => ⟨by simp [alg_code], by simpa using code p.1 _⟩⟩ m).2

theorem exists_over (a : P ≤ c.Alg) (n : P.IsCountable) :
    ∃ D G, D ≤ c.C.toClass ∧ D.IsCountable ∧ G.Countable ∧ 1 ∈ G ∧ P ≤ c.Over D G := by
  obtain ⟨D, l, d, h⟩ := n.le_span a
  have := n.members
  choose S s m using fun X : P.Members => Class.span_countable (h X.2.2)
  refine ⟨D, insert 1 (⋃ X, Prod.fst '' S X), l, d, .insert _ (Set.countable_iUnion fun X => (s X).image _), .inl rfl, ?_⟩
  refine P.gen_members.ge.trans (Class.gen_le.2 fun X => Class.span_le_span (fun g => ?_) (m X))
  exact D.span_self (fun p : ↑(insert 1 (⋃ X, Prod.fst '' S X)) × Z => perm p.1.1 (c.A p.2))
    (⟨g.1.1, .inr (Set.mem_iUnion.2 ⟨X, _, g.2, rfl⟩)⟩, g.1.2)

theorem frequently {p : (Z → L.Sub Unit) → Prop}
    (h : ∀ (D : Class L) (G : Set (Perm Site)), D ≤ c.C.toClass → D.IsCountable → G.Countable →
      ∃ Y, IsGeneric c.C c.A D G Y ∧ (∃ (v : L.Place) (s : Z), ∀ z, val v (c.A z) = val v (Y (z * s))) ∧ p Y) :
    ∃ᶠ y : c.Point in c.generic, p fun z => y (c.A z) := by
  rintro ⟨P, a, n, e⟩
  obtain ⟨D, G, l, d, g, one, m⟩ := c.exists_over a n
  obtain ⟨Y, gen, ⟨v, s, pure⟩, h⟩ := h D G l d g
  obtain ⟨y, dom, val⟩ := c.exists_point l one gen pure
  exact e y (dom ▸ m) (by simpa only [val] using h)

theorem frequently_pure : ∃ᶠ y in c.generic, volume (y.Ω .univ) ≠ 0 := by
  simpa [Point.Ω, Point.Pure] using c.frequently (p := fun Y => volume {v : L.Place | ∃ s, ∀ z, val v (c.A z) = val v (Y (z * s))} ≠ 0)
    fun D G l d g => (c.exists_generic D G l d g).imp fun Y h => ⟨h.1, nonempty_of_measure_ne_zero h.2, h.2⟩

instance : c.generic.NeBot := ⟨fun h => by simpa [h] using c.frequently_pure⟩
instance : Nonempty c.Point := c.generic.nonempty_of_neBot

end Curve
end GaussianFoundations
