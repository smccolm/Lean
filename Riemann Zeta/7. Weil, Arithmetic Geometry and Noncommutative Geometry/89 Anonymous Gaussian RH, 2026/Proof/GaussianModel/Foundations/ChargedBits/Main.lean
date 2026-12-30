-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.OperatorRelations

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Equiv Finsupp Lin.Sub
variable {K β ι : Type} [Field K] [NumberField K] [Finite ι] {Γ : Rules} {L : Lin} [World L]

theorem exists_wide {site : β → Site} (inj : site.Injective) : ∃ w : Perm (β → Bool) →* Perm (Site → Bool),
    (∀ γ x b, w γ x (site b) = γ (x ∘ site) b) ∧ ∀ γ x, ∀ s ∉ Set.range site, w γ x s = x s := by
  let w (γ : Perm (β → Bool)) (x : Site → Bool) := site.extend (γ (x ∘ site)) x
  refine ⟨MonoidHom.toHomPerm ⟨⟨w, (?_ : w 1 = id)⟩, fun γ δ => (?_ : w (γ * δ) = w γ ∘ w δ)⟩,
    fun _ _ => inj.extend_apply _ _, fun _ _ => Function.extend_apply' _ _⟩
  all_goals funext x s; obtain ⟨b, rfl⟩ | h := em (∃ b, site b = s) <;> simp [w, *]

namespace Action
variable (ρ : Action Γ L) (O : Operators K Γ) {a b : Γ.R} {I : Finset Site} {γ : Perm (Site → Bool)}

/-- Construction for charged bits in terms of `TestsBoundedBy.Rules`, `Lin`. -/
def large : LargeMatrices K L where
  div p := ρ.div (O.div p)
  div_nonneg p := inf_eq_left.1 (by simpa [O.div_nonneg] using (ρ.div_inf 0 (O.div p)).symm)
  divisorDegree_div p := (ρ.divisorDegree_div _).trans (O.degree_div p)
  div_inf h := by rw [← ρ.div_inf, O.div_inf h, map_zero]
  site := O.site
  act := ρ.op.comp O.mat
  graph a := ρ.graph (O.mat a)
  mem_graph _ := ρ.isGraph _
  on_graph a := by simpa using ρ.on_graph (O.on_mat a)
  bdl_graph _ := ρ.bdl_graph _
  act_congr h := congrArg ρ.op (O.mat_congr h)
  deg_graph h := by simpa only [apply_linearCombination, Function.comp_def] using ρ.deg_graph (O.mor_mat h)

theorem neutral (h : Γ.Const I a) : Neutral (ρ.graph a) := ⟨ρ.bdl_graph a, by simpa using ρ.deg_graph h.2⟩

/-- Construction for charged bits used in `TestsBoundedBy.Action.gate`. -/
def auto (h : Γ.Const I a) (h' : Γ.Const I b) (e : a * b = 1) (e' : b * a = 1) : Auto L :=
  ⟨⟨ρ.op a, _, ρ.isGraph a, ρ.neutral h⟩, ⟨ρ.op b, _, ρ.isGraph b, ρ.neutral h'⟩, Subtype.ext (map_mul_eq_one ρ.op e), Subtype.ext (map_mul_eq_one ρ.op e')⟩

include ρ O in
theorem hasSwaps (P : Class L) (neutral : ∀ G : Graph L, Neutral G → P G) : P.HasSwaps := fun g R _ fix ι _ X ε p => by
  obtain ⟨Y, ⟨I, o⟩, d⟩ := ρ.dense.exists_dist_lt X (half_pos p)
  obtain ⟨h, ⟨u, m, e⟩, k⟩ := exists_swaps g (fun h => ∃ u : Auto L, u.1.1 ∈ ends (On Rᶜ) ∧ u.emb X = perm h X) ⟨1, one_mem _, by simp⟩
    (fun s t h a b ⟨u, m, e⟩ => ⟨ρ.auto (O.const_swap s t) (O.const_swap s t) (O.swap_swap s t) (O.swap_swap s t) * u,
      mul_mem ⟨_, ρ.isGraph _, On.mono (ρ.on_graph (O.const_swap s t).1) (by grind)⟩ m, by
        rw [Auto.emb_mul, e, perm_mul]; exact Auto.emb_eq _ ((ρ.isGraph _).sends.1 (ρ.swaps s t _)) (by simp)⟩) I
  obtain ⟨G, x, n⟩ := u.1.2
  refine ⟨u.equiv, G, u.emb X, neutral G n, x.of_ends m, fun _ => (x _).trans eq_comm, fun _ => u.mem_emb.symm, ?_⟩
  grw [e, dist_triangle_right _ _ (perm h Y), Emb.dist_eq, On.congr o fun s m => k s (.inl m), Emb.dist_eq]; linarith

/-- Construction for charged bits in terms of `TestsBoundedBy.Rules`, `Lin`. -/
def gate (h : IsGate ↑I γ) (h' : IsGate ↑I γ⁻¹) : Auto L :=
  ρ.auto (O.const_gate h) (O.const_gate h') (by simp [← O.gate_mul h h', O.gate_one]) (by simp [← O.gate_mul h' h, O.gate_one])

/-- Construction for charged bits used in `TestsBoundedBy.Action.fixed_le`, `TestsBoundedBy.Action.mem_fixed`. -/
def fixed (a : Γ.R) : L.Sub Unit := (ρ.graph a).comap (.pull fun _ => ())

theorem mem_fixed {x} : x ∈ ρ.fixed a ↔ ρ.op a (x ()) = x () := by simp [fixed, ρ.isGraph a _]

theorem op_mem (h : b * a = a) (u) : (fun _ => ρ.op a u) ∈ ρ.fixed b := ρ.mem_fixed.2 (by simpa using congr(ρ.op $h u))
theorem fixed_le (h : b * a = a) : ρ.fixed a ≤ ρ.fixed b := fun x m => by simpa only [ρ.mem_fixed.1 m] using ρ.op_mem h (x ())

theorem maps_fixed {g} (h : b * (g * a) = g * a) : ∀ x ∈ ρ.fixed a, (fun i => ρ.op g (x i)) ∈ ρ.fixed b :=
  fun x m => by simpa [ρ.mem_fixed.1 m] using ρ.op_mem h (x ())

theorem op_sub (u) : ρ.op (1 - a) u = u - ρ.op a u := by rw [map_sub, ρ.op.map_one]; rfl

theorem ker_eq : (ρ.graph (1 - a)).comap .inl = ρ.fixed a := by
  ext x; rw [Lin.Sub.mem_comap, ρ.isGraph, op_sub, mem_fixed, eq_comm (b := x _)]; simp [sub_eq_zero]

theorem exists_steps {c} (sum : HasSum (fun k => Γ.weight k * (1 - rk ((ρ.graph (Γ.test k)).comap .inl))) c) (lt : c < 1) :
    ∃ S : Steps L, S.Y = fun ξ t => ρ.fixed (O.e ξ t) := by
  have same a b (c t : ℝ) : rk (ρ.fixed (O.e (single a c) t)) ≤ rk (ρ.fixed (O.e (single b c) t)) := by
    have g : IsGate ↑({a, b} : Finset Site) (bits (swap a b)) := isGate_bits (swap_fix a b)
    simpa using rk_mono ((ρ.gate O g g).emb_le.2 (ρ.maps_fixed (O.move_e (ξ := single a c) (η := single b c) t ⟨_, swap_fix a b⟩ (by grind))))
  refine ⟨{
    Y ξ t := ρ.fixed (O.e ξ t)
    neutral ξ t := Neutral.comap (ρ.neutral (O.const_e ξ t))
    on ξ t := Class.comap _ (ρ.on_graph (O.const_e ξ t).1)
    anti ξ _ _ l := ρ.fixed_le (O.anti ξ l)
    inf ξ η s t x m := ρ.fixed_le (O.inf ξ η s t) (ρ.mem_fixed.2 (by simp [ρ.mem_fixed.1 m.1, ρ.mem_fixed.1 m.2]))
    zero p := le_bot_iff.1 fun x m => funext fun _ => (ρ.mem_fixed.1 m).symm.trans (by rw [O.zero p, map_zero]; rfl)
    sup ξ t := top_le_iff.1 fun x _ => mem_sup_iff_sub.2 ⟨_, ρ.op_mem (O.anti ξ le_rfl) (x ()), by simpa only [op_sub] using ρ.op_mem (O.sup ξ t) (x ())⟩
    smul ξ t _ p := (ρ.fixed_le (O.smul ξ t p).2).antisymm (ρ.fixed_le (O.smul ξ t p).1)
    same a b c t := (same a b c t).antisymm (same b a c t)
    fourth := ⟨O.site, ?_⟩
    ne := ?_ }, rfl⟩
  · obtain ⟨w, p, h⟩ := O.later
    have s := (summable_nat_add_iff 1).2 sum.summable
    simp only [h, ker_eq, summable_mul_left_iff (NNReal.coe_ne_zero.2 p.ne')] at s
    exact s.of_nonneg_of_le (fun _ => sub_nonneg.2 (rk_le_one _)) fun k => sub_le_sub_left (rk_mono (le_inf
      (ρ.fixed_le (by rw [← mul_assoc, O.anti _ le_rfl])) (ρ.fixed_le (by rw [O.comm (single _ _), ← mul_assoc, O.anti _ le_rfl])))) 1
  · obtain ⟨w, a, b, t, p, e⟩ := O.first
    have := le_hasSum sum 0 fun _ _ => mul_nonneg (by simp) (sub_nonneg.2 (rk_le_one _))
    exact ⟨a, b, t, p, fun h => lt.not_ge (by simpa [w, e, ker_eq, h] using this)⟩

theorem exists_charges (S : Steps L) (hS : S.Y = fun ξ t => ρ.fixed (O.e ξ t)) :
    ∃ C, ∀ (β : Type) [Fintype β] (site : β → Site), site.Injective → Nonempty (Charges L site C) := by
  classical
  obtain ⟨C, kurt⟩ := S.exists_hasKurtosisBound
  obtain ⟨v, p, pair⟩ := S.exists_pair
  refine ⟨C, fun β _ site inj => ?_⟩
  obtain ⟨w, w₁, w₀⟩ := exists_wide inj
  obtain ⟨f, f₁, f₀⟩ : ∃ f : (β → ℝ) → Site →₀ ℝ, (∀ ξ b, f ξ (site b) = ξ b / √v) ∧ ∀ ξ, ∀ s ∉ Set.range site, f ξ s = 0 :=
    ⟨fun ξ => mapDomain site (equivFunOnFinite.symm (ξ · / √v)), fun _ => mapDomain_apply_of_injective inj _, fun _ => mapDomain_of_notMem_range _⟩
  have wide {I γ} (h : IsGate I γ) : IsGate ↑(site '' I).toFinset (w γ) := by
    rw [Set.coe_toFinset]
    refine ⟨fun x s m => ?_, fun x y e => Set.forall_mem_image.2 fun b m => by rw [w₁, w₁]; exact h.reads _ _ (fun a m => e _ ⟨a, m, rfl⟩) b m⟩
    obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [(w₁ ..).trans (h.writes _ _ fun i => m ⟨b, i, rfl⟩), w₀ _ _ _ n]
  have all γ := wide (I := .univ) (γ := γ) ⟨by simp, fun x y e b _ => by rw [show x = y from funext (e · trivial)]⟩
  let u γ := ρ.gate O (all γ) (map_inv w γ ▸ all γ⁻¹)
  have dot ξ η : (S.flag (f ξ)).pair (S.flag (f η)) = ∑ b, ξ b * η b := by
    rw [pair, sum_of_support_subset _ (s := Finset.univ.image site) (fun s m => by simpa using not_imp_comm.1 (f₀ ξ s) (mem_support_iff.1 m)) _ (by simp),
      Finset.sum_image inj.injOn]
    simp [f₁, div_mul_div_comm, p.le, Finset.mul_sum, mul_div_cancel₀ _ p.ne']
  have move {γ : Perm (β → Bool)} (σ : Perm β) ξ t (h : ∀ x, γ x = x ∘ σ) : (u γ).emb (S.Y (f ξ) t) ≤ S.Y (f (ξ ∘ σ)) t := by
    obtain ⟨τ, a, b⟩ : ∃ τ : Perm Site, (∀ b, τ (site b) = site (σ b)) ∧ ∀ s ∉ Set.range site, τ s = s :=
      ⟨σ.viaEmbedding ⟨site, inj⟩, σ.viaEmbedding_apply ⟨site, inj⟩, σ.viaEmbedding_apply_of_notMem ⟨site, inj⟩⟩
    have e : bits τ⁻¹ = w γ := by
      ext x s; show x (τ s) = _; obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [by simp [a, w₁, h], by simp [b s n, w₀ _ _ s n]]
    rw [hS]; refine (u γ).emb_le.2 (ρ.maps_fixed (e ▸ O.move_e t (inv_mem ⟨(Set.range site).toFinset, by simpa using b⟩) (τ.surjective.forall.2 fun s => ?_)))
    rw [show τ⁻¹ (τ s) = s from τ.symm_apply_apply s]
    obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [by simp [a, f₁], by simp [b s n, f₀ _ s n]]
  exact ⟨{
    gate γ := (u γ).emb
    gate_one X := by rw [show u 1 = 1 from Units.ext (Subtype.ext (show ρ.op _ = 1 by simp [O.gate_one])), Auto.emb_one]
    gate_mul γ δ X := by
      rw [show u (γ * δ) = u γ * u δ from Units.ext (Subtype.ext (show ρ.op _ = ρ.op _ * ρ.op _ by simp [O.gate_mul (all γ) (all δ)])), Auto.emb_mul]
    isBundle_gate γ _ := (u γ).isBundle_emb
    height_gate γ _ h := by simpa using (u γ).deg_emb 0 h
    gate_fix h o := Auto.emb_eq _ ((ρ.isGraph _).sends.1 (ρ.keeps (O.const_gate (wide h)).1 (by rwa [Set.coe_toFinset]))) le_rfl
    on_gate h l := Auto.class_emb _ ⟨_, ρ.isGraph _, On.mono (ρ.on_graph (O.const_gate (wide h)).1) (by rwa [Set.coe_toFinset])⟩
    q ξ := S.flag (f ξ)
    on_q ξ t := On.mono (S.on_flag _ t) fun s m => by
      obtain ⟨b, rfl⟩ := not_imp_comm.1 (f₀ ξ s) (mem_support_iff.1 m); exact ⟨b, fun z => by simp [f₁, z] at m, rfl⟩
    isBundle_family _ t := (S.neutral_flag _ t).1
    ht_q _ t := (S.neutral_flag _ t).2
    mean_q _ := S.mean_flag _
    pair_q := dot
    integrable_q _ := (kurt _).1
    fourth_q ξ := (kurt _).2.trans_eq (by rw [← Flag.pair_self, dot]; simp only [sq])
    gate_q t h k := S.emb_flag _ (fun t => Auto.emb_eq _ (by
      rw [hS]; exact ρ.maps_fixed (O.gateAbsorption t (wide h) (by simp only [Set.mem_toFinset, Set.forall_mem_image, f₁]; grind))) le_rfl) t
    move_q {γ} σ ξ t h := S.emb_flag _ (fun t => eq_of_le_of_rk_le (move σ ξ t h) (by
      simpa [Function.comp_def] using rk_mono (move (γ := bits σ) σ⁻¹ (ξ ∘ σ) t fun _ => rfl))) t }⟩

end Action

instance [h : FirstChargedBitModelsExist] : ChargedBitModelsWithSwapsExist := ⟨fun K _ _ => by
  obtain ⟨_, _, _, _, ⟨W⟩⟩ := h.out K
  obtain ⟨Γ, O, A, good, err, lt⟩ := exists_operators W
  obtain ⟨L, _, ρ, c, sum, le⟩ := exists_tensorDegreeStructure_hasSum_le A good err O.hasUnits
  obtain ⟨S, e⟩ := ρ.exists_steps O sum (le.trans_lt lt)
  obtain ⟨C, h⟩ := ρ.exists_charges O S e
  exact ⟨L, ‹_›, ρ.large O, C, h, fun P n => ρ.hasSwaps O P fun G k => n G (neutral_iff.1 k)⟩⟩

instance [h : ChargedBitModelsWithSwapsExist] : ChargedBitModelsExist := ⟨fun K _ _ => let ⟨L, w, m, C, c, _⟩ := h.out K; ⟨L, w, m, C, c⟩⟩

end GaussianFoundations.TestsBoundedBy
