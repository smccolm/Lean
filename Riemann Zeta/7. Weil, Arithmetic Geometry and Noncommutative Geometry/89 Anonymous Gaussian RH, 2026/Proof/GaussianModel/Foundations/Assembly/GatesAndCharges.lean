import GaussianModel.Foundations.Statement.ChargedCategory
import GaussianModel.Foundations.ChargedBits.Main

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Equiv Finsupp Lin.Sub Statement
variable {K : Type} [Field K] [NumberField K] {Γ : Rules} {L : Lin} [World L] {I : Finset Site} {γ δ : Perm (Site → Bool)}

theorem isGate_inv (h : IsGate ↑I γ) : IsGate ↑I γ⁻¹ := ⟨fun x b m => by simpa using (h.writes (γ⁻¹ x) b m).symm, fun x y e b m => by
  have : γ (I.piecewise (γ⁻¹ x) y) = y := funext fun b => by
    by_cases m : b ∈ I
    · simpa [← e b m] using h.reads (I.piecewise (γ⁻¹ x) y) (γ⁻¹ x) (by simp +contextual) b m
    · simp [h.writes _ b m, m]
  rw [← this]; simp [Finset.mem_coe.1 m]⟩

namespace Action
variable (ρ : Action Γ L) (O : Operators K Γ)

theorem perm_swap_le {ι : Type} [Finite ι] (O : Operators K Γ) {X Y : L.Sub ι} {a b} (h : ∀ x ∈ X, (fun i => ρ.op (Γ.swap a b) (x i)) ∈ Y) :
    perm (swap a b) X ≤ Y :=
  let u := ρ.auto (O.const_swap a b) (O.const_swap a b) (O.swap_swap a b) (O.swap_swap a b)
  u.emb_eq ((ρ.isGraph _).sends.1 (ρ.swaps a b X)) (by simp) ▸ u.emb_le.2 h

theorem perm_fixed (g : Perm Site) (ξ : Site →₀ ℝ) (t) : perm g (ρ.fixed (O.e ξ t)) = ρ.fixed (O.e (ξ.equivMapDomain g) t) := by
  have le (g : Perm Site) (ξ : Site →₀ ℝ) : perm g (ρ.fixed (O.e ξ t)) ≤ ρ.fixed (O.e (ξ.equivMapDomain g) t) := by
    obtain ⟨h, l, e⟩ := exists_swaps g (fun h => perm h (ρ.fixed (O.e ξ t)) ≤ ρ.fixed (O.e (ξ.equivMapDomain h) t))
      (by rw [perm_one, Perm.one_def, equivMapDomain_refl]) (fun a b h _ _ l => by
        rw [perm_mul, Perm.mul_def, equivMapDomain_trans]
        exact ((perm _).mono l).trans (ρ.perm_swap_le O (ρ.maps_fixed (O.swap_e ..)))) ξ.support
    rwa [On.congr (X := ρ.fixed _) (Class.comap _ (ρ.on_graph (O.const_e ξ t).1)) fun s m => e s (.inl m), equivMapDomain_eq_mapDomain,
      mapDomain_congr fun s m => e s (.inl m), ← equivMapDomain_eq_mapDomain] at l
  exact eq_of_le_of_rk_le (le g ξ) (by simpa [← equivMapDomain_trans] using rk_mono (le g.symm (ξ.equivMapDomain g)))

theorem perm_graph (g : Perm Site) (h : IsGate ↑I γ) (copy : ∀ x, δ x ∘ g = γ (x ∘ g)) : perm g (ρ.graph (O.gate γ)) = ρ.graph (O.gate δ) := by
  obtain ⟨k, l, e⟩ := exists_swaps g (fun k => perm k (ρ.graph (O.gate γ)) ≤ ρ.graph (O.gate (bits k * γ * (bits k)⁻¹))) (by simp) (fun a b k _ _ l => by
    rw [perm_mul]
    refine ((perm _).mono l).trans (ρ.perm_swap_le O fun x m => ?_)
    rw [ρ.isGraph] at m ⊢
    have := O.swapConjGate (I := I.image k) (γ := bits k * γ * (bits k)⁻¹) a b (by simpa using isGate_conj_bits h k)
    rw [← m, show bits (swap a b * k) * γ * (bits (swap a b * k))⁻¹ = bits (swap a b) * (bits k * γ * (bits k)⁻¹) * (bits (swap a b))⁻¹ from rfl]
    simpa using congr(ρ.op $this (x (.inl ()))).symm) I
  have e s (m : s ∈ I) := e s (.inl m)
  have : bits k * γ * (bits k)⁻¹ = δ := by
    ext x s
    obtain ⟨s, rfl⟩ := g.surjective s
    refine Eq.trans (?_ : γ (x ∘ k) (k.symm (g s)) = _) (congrFun (copy x) s).symm
    by_cases m : s ∈ I
    · rw [← e s m, symm_apply_apply]; exact h.reads _ _ (fun b m => congrArg x (e b m)) s m
    · rw [h.writes _ s m, h.writes _ _ fun i => m (by have := e _ i; simp at this; rwa [this])]; simp
  rw [this, On.congr (ρ.on_graph (O.const_gate h).1) e] at l
  exact eq_of_le_of_rk_le l (by simp [(ρ.isGraph _).rk_eq])

theorem exists_bits (S : Steps L) (hS : S.Y = fun ξ t => ρ.fixed (O.e ξ t)) : Nonempty (BitPermutationGraphs L) := by
  obtain ⟨v, p, pair⟩ := S.exists_pair
  have move (g : Perm Site) (ξ : Site →₀ ℝ) : (√v)⁻¹ • ξ.equivMapDomain g = ((√v)⁻¹ • ξ).equivMapDomain g := by ext; rfl
  have maps {I : Finset Site} {γ ξ η} (h : IsGate ↑I γ) (k : ∀ t, O.e η t * (O.gate γ * O.e ξ t) = O.gate γ * O.e ξ t)
      (r : ∀ t, rk (S.Y η t) ≤ rk (S.Y ξ t)) t : ∀ x ∈ S.flag ξ t, (fun i => ρ.op (O.gate γ) (x i)) ∈ S.flag η t :=
    (ρ.gate O h (isGate_inv h)).emb_le.1 (S.emb_flag _ (fun t => Auto.emb_eq _ (hS ▸ ρ.maps_fixed (k t)) (r t)) t).le
  exact ⟨{
    gate γ := ρ.op (O.gate γ)
    gate_one := by simp [O.gate_one]
    gate_mul h h' := by simp [O.gate_mul h h']
    graph γ := ρ.graph (O.gate γ)
    mem_graph _ := ρ.isGraph _
    const_graph h := ⟨ρ.on_graph (O.const_gate h).1, ρ.neutral (O.const_gate h)⟩
    gatePreservesOfSupportedCompl h o := (ρ.isGraph _).sends.1 (ρ.keeps (O.const_gate h).1 o)
    perm_graph := ρ.perm_graph O
    q ξ := S.flag ((√v)⁻¹ • ξ)
    const_q ξ t := ⟨On.mono (S.on_flag _ t) (Finset.coe_subset.2 support_smul), S.neutral_flag _ t⟩
    perm_q g ξ := S.emb_flag _ fun t => by rw [hS, move]; exact ρ.perm_fixed O ..
    q_add ξ η := by rw [smul_add, S.additive]
    mean_q _ := S.mean_flag _
    pair_q ξ η := by
      rw [pair, sum_smul_index (by simp), mul_sum]
      exact sum_congr fun s _ => by have := Real.sqrt_pos.2 p; simp only [Finsupp.smul_apply, smul_eq_mul]; field_simp; rw [Real.sq_sqrt p.le]
    gate_q t h k := maps h (O.gateAbsorption · h fun a i b j => by simp [k a i b j]) (fun _ => le_rfl) t
    move_q {I g γ} ξ t h k := by
      obtain rfl : bits g = γ := Equiv.ext fun x => (g.comp_symm_eq _ _).2 (k x).symm
      rw [move]
      exact maps (isGate_bits h) (O.move_e · ⟨I, h⟩ (by simp)) (fun t => by simp [hS, ← perm_fixed]) t }⟩

end Action

theorem chargedBitModelWithMatricesExists_of_initial [h : FirstChargedBitModelsExist] : BitModelWithMatricesExists := fun K _ _ => by
  obtain ⟨_, _, _, _, ⟨W⟩⟩ := h.out K
  obtain ⟨Γ, O, A, good, err, lt⟩ := exists_operators W
  obtain ⟨L, _, ρ, c, sum, le⟩ := exists_tensorDegreeStructure_hasSum_le A good err O.hasUnits
  obtain ⟨S, e⟩ := ρ.exists_steps O sum (le.trans_lt lt)
  exact ⟨L, ‹_›, ⟨ρ.large O⟩, ρ.exists_bits O S e⟩

end GaussianFoundations.TestsBoundedBy
