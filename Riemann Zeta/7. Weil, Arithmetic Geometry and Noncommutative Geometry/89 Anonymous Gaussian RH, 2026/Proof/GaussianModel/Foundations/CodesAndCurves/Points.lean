-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.RichnessConsequences
import GaussianModel.Foundations.CodesAndCurves.PurePlaces
import GaussianModel.Foundations.Curve.GenericPointExistence
import GaussianModel.Foundations.RiemannRoch.Basic

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Set MeasureTheory Places
variable {Z : Flow} {L : Lin} [World L] {b : Bounds Z} {A : Z → L.Sub Unit} {C : Constants L} {D : Class L} {G : Set (Equiv.Perm Site)}

theorem Rich.exists_generic (h : Rich b C.toClass A) (hD : D ≤ Neutral) (cD : D.IsCountable) (cG : G.Countable) :
    ∃ (p : Probe b A) (s : Z), IsGeneric C A D G fun z => p.Y (z * s) := by
  obtain ⟨p, hC, sep⟩ := h.probes
  choose s _ hs using fun i => (p i).exists_centre b.isCompact
  have := cG.to_subtype
  obtain ⟨i, hi⟩ := (eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun g : Fin n → G =>
    (eventually_countable_ball (cD (Fin n × Unit))).2 fun K hK => eventually_generic h.1 sep hs (g ·) (hD hK)).exists
  refine ⟨p i, s i, fun z => hC i _, fun n g z K hg hK => ?_⟩
  have := hi n (fun k => ⟨g k, hg k⟩) K hK z
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, rk_pi, Emb.rk_eq, h.rk_eq, (p i).fits.rk_eq] at this
  linarith

variable [Sheaves L] [Places L]

theorem ae_pure_translate (p : Probe b A) (cont : Continuous A) (s : Z) :
    ∀ᵐ v : L.Place, order (p.part univ) v ≠ 0 → ∃ σ, ∀ z, val v (A z) = val v (p.Y (z * σ * s)) :=
  (p.ae_pure cont).mono fun _ h n => have ⟨σ, _, e⟩ := h n; ⟨σ * s⁻¹, by simpa [mul_assoc] using e⟩

theorem frequently_pure (p : Probe b A) (cont : Continuous A) (s : Z) : ∃ᵐ v : L.Place, ∃ σ, ∀ z, val v (A z) = val v (p.Y (z * σ * s)) := by
  refine fun e => one_ne_zero (α := ℝ) ?_
  rw [← p.divisorDegree_part_univ, ← integral_order (p.nonneg _)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [p.ae_pure_translate cont s, e] with v a n using not_not.1 (mt a n)

theorem exists_simple {α : Type} [Nonempty α] (s : Finset α) {V : α → L.Div} (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0) :
    ∃ q : SimpleFunc L.Place α, ∀ a ∈ s, ∀ᵐ v, order (V a) v ≠ 0 → q v = a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.const _ (Classical.arbitrary α), by simp⟩
  | cons a s n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨.piecewise _ (measurable_order (V a) (measurableSet_singleton 0)) q (.const _ a),
      (Finset.forall_mem_cons ..).2 ⟨.of_forall fun v h => by simp [h], fun b m => ?_⟩⟩
    filter_upwards [hq b m, order_inf (p b) (p a), ae_order_sum ∅ p] with v h e z ne
    rw [d (ne_of_mem_of_not_mem m n)] at e
    have : order (V a) v = 0 := by simp only [Finset.sum_empty] at z; grind
    simp [this, h ne]

theorem lipschitzAt {c : Curve L Z} (p : Probe b c.A) (r : rk (c.A 1) = b.rank) (l : b.Lipschitz) (u : Z) : c.LipschitzAt fun z => p.Y (z * u) := by
  obtain ⟨C, H⟩ := p.lipschitz l
  refine ⟨order (p.part univ), order_nonneg _, measurable_order _, integrable_order _, by simp [integral_order (p.nonneg _), p.divisorDegree_part_univ],
    p.ae_pure_translate c.continuous u, C / 2, fun h h0 => ?_⟩
  obtain ⟨s, V, V0, d, sum, H⟩ := H h h0
  obtain ⟨q, hq⟩ := exists_simple s V0 d
  let F τ v a := lenTo (Sheaf.sheaf (c.A 1) ⊔ Sheaf.sheaf (p.Y τ)) v a - rk (c.A 1) * a
  have int τ := integrable_lenTo (Sheaf.sheaf (c.A 1) ⊔ Sheaf.sheaf (p.Y τ)) (integrable_order (V τ))
  have int' τ := (integrable_order (V τ)).const_mul (rk (c.A 1))
  have one τ : ∫ v, F τ v (order (V τ) v) = lenDist (V τ) (c.A 1) (p.Y τ) / 2 := by
    rw [integral_sub (int τ) (int' τ), integral_const_mul, integral_order (V0 τ), lenDist, Places.mul_distAt_eq (V0 τ) (c.bdl 1) (p.fits.bdl τ),
      p.fits.rk_eq, r, lenMod]; ring
  refine ⟨q.map (· / u), (integral_congr_ae (g := fun v => ∑ τ ∈ s, F τ v (order (V τ) v)) ?_).trans_le ?_⟩
  · filter_upwards [(eventually_all_finset s).2 hq, ae_order_sum s V0, order_smul (p.nonneg univ) h0.le] with v hq e e'
    rw [SimpleFunc.map_apply, div_mul_cancel, ← e', ← sum, e]
    have z τ (m : τ ∈ s) (n : τ ≠ q v) : order (V τ) v = 0 := not_not.1 fun h => n (hq τ m h).symm
    by_cases m : q v ∈ s
    · rw [Finset.sum_eq_single_of_mem _ m z, Finset.sum_eq_single_of_mem _ m fun τ m n => by simp [F, z τ m n]]
    · have z τ (h : τ ∈ s) := z τ h (ne_of_mem_of_not_mem h m)
      rw [Finset.sum_eq_zero z, Finset.sum_eq_zero fun τ m => by simp [F, z τ m]]; simp
  · rw [integral_finsetSum (f := fun τ v => F τ v (order (V τ) v)) _ fun τ _ => (int τ).sub (int' τ)]
    simp only [one, ← Finset.sum_div]; linarith

variable (h : Rich b C.toClass A) (inj : A.Injective) (σ : Sections C A)
  (tr : ∀ (u : Z) (n : ℕ) (g : Fin n → Equiv.Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × Unit)), C K →
    rk ((Lin.Sub.pi fun k => perm (g k) (A (z k * u))) ⊓ K) = rk ((Lin.Sub.pi fun k => perm (g k) (A (z k))) ⊓ K))

/-- Construction for points used in `Probe.Rich.lipschitz_curve`. -/
def Rich.curve (off : ∀ z, On σ.sitesᶜ (A z)) : Curve L Z := ⟨C, A, h.bdl, h.continuous, ⟨_, h.ht_le⟩, inj, tr, σ, off, fun D _ l cD cG =>
  have ⟨p, s, H⟩ := h.exists_generic (D := D) (fun _ _ _ h => C.neutral (l h)) cD cG
  ⟨_, H, frequently_ae_iff.1 (p.frequently_pure h.continuous s)⟩⟩

theorem Rich.lipschitz_curve (off) (lip : b.Lipschitz) : (h.curve inj σ tr off).Lipschitz := Curve.frequently _ fun D _ l cD cG =>
  have ⟨p, s, H⟩ := h.exists_generic (D := D) (fun _ _ _ h => C.neutral (l h)) cD cG
  ⟨_, H, (p.frequently_pure h.continuous s).exists, lipschitzAt (c := h.curve inj σ tr off) p (h.rk_eq 1) lip s⟩

include h inj σ tr in
theorem Rich.exists_curve : ∃ c : Curve L Z, c.C = C ∧ c.A = A ∧ (b.Lipschitz → c.Lipschitz) :=
  have ⟨g, off⟩ := σ.exists_copy b.countable
  ⟨h.curve inj (σ.copy g) tr fun z => On.compl (h.on z) off, rfl, rfl, h.lipschitz_curve _ _ _ _⟩

end GaussianFoundations.Probe
