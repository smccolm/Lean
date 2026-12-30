-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.InitialAction
import GaussianModel.Foundations.ChargedBits.SitePermutations
import GaussianModel.Foundations.Flag.Opposite

noncomputable section
namespace GaussianFoundations
open Equiv
namespace TestsBoundedBy
variable {β : Type} {I J : Set β} {γ δ : Perm (β → Bool)}

theorem isGate_mono (h : IsGate I γ) (l : I ⊆ J) : IsGate J γ := ⟨fun x b m => h.writes x b (mt (@l b) m), fun x y e b m => by
  by_cases i : b ∈ I; exacts [h.reads x y (fun b m => e b (l m)) b i, by rw [h.writes _ _ i, h.writes _ _ i, e b m]]⟩

theorem isGate_mul (h : IsGate I γ) (h' : IsGate I δ) : IsGate I (γ * δ) :=
  ⟨fun _ b m => (h.writes _ b m).trans (h'.writes _ b m), fun x y e => h.reads _ _ (h'.reads x y e)⟩

theorem mul_comm_of_isGate_of_disjoint (h : IsGate I γ) (h' : IsGate J δ) (d : Disjoint I J) : γ * δ = δ * γ := by
  have k {I J} {γ δ : Perm (β → Bool)} (h : IsGate I γ) (h' : IsGate J δ) (d : Disjoint I J) x b (m : b ∈ I) : γ (δ x) b = δ (γ x) b :=
    (h.reads _ x (fun b m => h'.writes _ _ (d.notMem_of_mem_left m)) b m).trans (h'.writes _ _ (d.notMem_of_mem_left m)).symm
  ext x b
  by_cases i : b ∈ I; exact k h h' d x b i
  by_cases j : b ∈ J; exact (k h' h d.symm x b j).symm
  simp [h.writes _ _ i, h'.writes _ _ j]

/-- Construction for charge projections used in `TestsBoundedBy.bits_apply`, `TestsBoundedBy.isGate_bits`. -/
def bits : Perm β →* Perm (β → Bool) := .mk' (·.arrowCongr (.refl _)) fun _ _ => rfl

@[simp] theorem bits_apply (σ : Perm β) (x b) : bits σ x b = x (σ.symm b) := rfl

theorem isGate_bits {σ : Perm β} (h : ∀ s ∉ I, σ s = s) : IsGate I (bits σ) :=
  ⟨fun x b m => congrArg x (σ.symm_apply_eq.2 (h b m).symm), fun x y e b m => e _ (by_contra fun n => n (by rwa [← h _ n, apply_symm_apply]))⟩

theorem isGate_conj_bits (h : IsGate I γ) (σ : Perm β) : IsGate (σ '' I) (bits σ * γ * bits σ⁻¹) :=
  ⟨fun x b m => (h.writes _ _ (by simpa using m)).trans (congrArg x (σ.apply_symm_apply b)),
    fun x y e b m => h.reads _ _ (fun a m => e _ ⟨a, m, rfl⟩) _ (by simpa using m)⟩

end TestsBoundedBy

theorem TestsBoundedBy.exists_size {K : Type} [Field K] [NumberField K] (a : Large K) : ∃ D, SizeLe a.1 D :=
  a.2.imp fun _ h v _ l => .of_forall fun n i j => (h v n i j).trans (by gcongr)

namespace FirstWorld
open TestsBoundedBy Lin.Sub
variable {K : Type} [Field K] [NumberField K] {L : Lin} [Ranked L] [Complete L] [Degrees L] (W : FirstWorld K L) (ξ η : Site →₀ ℝ) (s t : ℝ)

theorem linear : Flag.Additive W.q ∧ ∀ c ≥ (0 : ℝ), ∀ ξ, W.q (c • ξ) = c • W.q ξ :=
  let ⟨c, _, h⟩ := W.pair_q
  Flag.linear_of_pair (c • Finsupp.linearCombination ℝ Finsupp.lapply) fun _ _ => by simp [h, Finsupp.linearCombination_apply]

theorem compl : IsCompl (W.q ξ t) ((W.q (-ξ)).above (-t)) := Flag.isCompl_above (W.linear.1.add_neg ξ) t

theorem exists_proj : ∃ e ∈ ends (Neutral : Class L), ∀ u v, e u = v ↔ (fun _ => v) ∈ W.q ξ t ∧ (fun _ => u - v) ∈ (W.q (-ξ)).above (-t) := by
  have c := W.compl ξ t
  have a : Neutral (W.q ξ t) := W.neutral_q ξ t
  have b : Neutral ((W.q (-ξ)).above (-t)) := Flag.In.above (P := fun X => Neutral X) (W.neutral_q _) (closed_neutral _) _
  generalize W.q ξ t = A, (W.q (-ξ)).above (-t) = B at *
  have ex (u : L.M) : ∃ v, (fun _ => v) ∈ A ∧ (fun _ => u - v) ∈ B :=
    let ⟨x, h⟩ := mem_sup_iff_sub.1 (c.sup_eq_top.ge (mem_top (x := fun _ => u))); ⟨x (), h⟩
  choose f h using ex
  have e u v : f u = v ↔ (fun _ => v) ∈ A ∧ (fun _ => u - v) ∈ B := ⟨(· ▸ h u), fun k =>
    sub_eq_zero.1 (congrFun (c.inf_eq_bot.le ⟨fun_sub_mem (h u).1 k.1, by simpa using fun_sub_mem k.2 (h u).2⟩) ())⟩
  exact ⟨AddMonoidHom.mk' f fun u v => (e ..).2 ⟨add_mem (h u).1 (h v).1, add_sub_add_comm u v _ _ ▸ add_mem (h u).2 (h v).2⟩,
    ⟨A.comap .snd ⊓ B.comap (.fst - .snd), fun x => Iff.trans (by simp [Pi.sub_def]) (e ..).symm, by in_class⟩, e⟩

/-- `(W.exists_proj ξ t).choose`, as used in `FirstWorld.proj_q`, `FirstWorld.proj_eq`. -/
def proj : AddMonoid.End L.M := (W.exists_proj ξ t).choose

theorem proj_ends : W.proj ξ t ∈ ends Neutral := (W.exists_proj ξ t).choose_spec.1
theorem proj_eq {u v} : W.proj ξ t u = v ↔ (fun _ => v) ∈ W.q ξ t ∧ (fun _ => u - v) ∈ (W.q (-ξ)).above (-t) := (W.exists_proj ξ t).choose_spec.2 ..
theorem proj_mem (u) : (fun _ => W.proj ξ t u) ∈ W.q ξ t := ((W.proj_eq ξ t).1 rfl).1

theorem proj_mul {a : AddMonoid.End L.M} (h : ∀ u, (fun _ => a u) ∈ W.q ξ t) : W.proj ξ t * a = a :=
  AddMonoidHom.ext fun u => (W.proj_eq ξ t).2 ⟨h u, (sub_self (a u)).symm ▸ zero_mem _⟩

theorem proj_q : ∀ x ∈ W.q η s, (fun i => W.proj ξ t (x i)) ∈ W.q η s := fun x m => by
  obtain ⟨v, a, b⟩ := mem_sup_iff_sub.1 ((Flag.split_of_pair (W.linear.1.add_neg ξ)
    (by simp [Flag.pair_comm _ (W.q η), W.linear.1.pair_neg]) t s).le m)
  convert (mem_inf.1 a).1 using 2; exact (W.proj_eq ξ t).2 ⟨a.2, b.2⟩

variable {ξ η} in
theorem mul_proj {a G} (g : IsGraph G a) (h : ∀ t, ∀ x ∈ W.q ξ t, (fun i => a (x i)) ∈ W.q η t)
    (h' : ∀ t, ∀ x ∈ W.q (-ξ) t, (fun i => a (x i)) ∈ W.q (-η) t) : a * W.proj ξ t = W.proj η t * a := by
  have : Sends G ((W.q (-ξ)).above (-t)) ((W.q (-η)).above (-t)) := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.inf_nhds (tendsto_comapSub _ (Flag.tendsto_above ..))) (tendsto_comapSub _ (Flag.tendsto_above ..)) fun t => g.sends.2 (h' t)
  refine AddMonoidHom.ext fun u => ((W.proj_eq η t (u := a u) (v := a (W.proj ξ t u))).2 ⟨h t _ (W.proj_mem ξ t u), ?_⟩).symm
  simpa using g.sends.1 this _ ((W.proj_eq ξ t (u := u)).1 rfl).2

/-- Gen in the construction of charge projections. See `FirstWorld.gen_proj`. -/
inductive Gen (I : Finset Site) : AddMonoid.End L.M → Prop
  | mat {s : Site} (a) : s ∈ I → Gen I (W.mat s a)
  | index {σ : Perm Site} : (∀ s ∉ I, σ s = s) → Gen I (W.index σ)
  | gate {γ} : IsGate ↑I γ → Gen I (W.gate γ)
  | proj {ξ : Site →₀ ℝ} (t : ℝ) : (∀ s ∉ I, ξ s = 0) → Gen I (W.proj ξ t)

variable {I J : Finset Site} {σ : Perm Site} {γ δ : Perm (Site → Bool)} {a b : AddMonoid.End L.M}

omit [Complete L] in
theorem gate_map_mul (h : IsGate ↑I γ) (h' : IsGate ↑J δ) : W.gate (γ * δ) = W.gate γ * W.gate δ :=
  W.gate_mul (I := I ∪ J) (isGate_mono h (by simp)) (isGate_mono h' (by simp))

omit [Complete L] in
theorem index_mul' {τ} : σ ∈ finitary → τ ∈ finitary → W.index (σ * τ) = W.index σ * W.index τ :=
  fun ⟨I, a⟩ ⟨J, b⟩ => W.index_mul (I := I ∪ J) (by grind) (by grind)

omit [Complete L] in
theorem commute_gate_index (h : IsGate ↑I γ) : σ ∈ finitary → Commute (W.gate γ) (W.index σ) :=
  fun ⟨J, a⟩ => W.commuteGateIndex (I := I ∪ J) (isGate_mono h (by simp)) (by grind)

theorem index_proj : σ ∈ finitary → Commute (W.index σ) (W.proj ξ t) :=
  fun ⟨_, h⟩ => W.mul_proj t (W.index_morphism h).choose_spec.1 (W.index_q _ · h) (W.index_q _ · h)

theorem gen_proj (d : Disjoint I J) (h : W.Gen I a) (z : ∀ s ∉ J, ξ s = 0) : Commute a (W.proj ξ t) := by
  have z s (m : s ∈ I) := z s (Finset.disjoint_left.1 d m)
  cases h with
  | mat a => exact let ⟨_, h⟩ := exists_size a; W.mul_proj t (W.mat_morphism _ h).choose_spec.1 (W.mat_q _ _ _) (W.mat_q _ _ _)
  | index h => exact W.index_proj ξ t ⟨_, h⟩
  | gate h => exact W.mul_proj t (W.isMorphismGate h).choose_spec.1 (W.gate_q · h (by simp +contextual [z])) (W.gate_q · h (by simp +contextual [z]))
  | proj => exact W.mul_proj t (W.proj_ends ..).choose_spec.1 (W.proj_q _ _ · _) (W.proj_q _ _ · _)

theorem gen_comm (d : Disjoint I J) (h : W.Gen I a) (h' : W.Gen J b) : Commute a b := by
  have l := Finset.disjoint_left.1 d; have r := Finset.disjoint_right.1 d
  exact match h, h' with
  | h, .proj t z => W.gen_proj _ t d h z
  | .proj t z, h => (W.gen_proj _ t d.symm h z).symm
  | .mat _ i, .mat _ j => W.mat_mat _ _ fun e => l i (e ▸ j)
  | .mat a i, .index h => ((W.index_mat _ a h).trans (by rw [h _ (l i)])).symm
  | .index h, .mat a j => (W.index_mat _ a h).trans (by rw [h _ (r j)])
  | .mat a _, .gate h => (W.commuteGateMatrix _ a h).symm
  | .gate h, .mat a _ => W.commuteGateMatrix _ a h
  | .index i, .gate h => (W.commute_gate_index h ⟨_, i⟩).symm
  | .gate h, .index j => W.commute_gate_index h ⟨_, j⟩
  | .gate i, .gate j => by rw [commute_iff_eq, ← W.gate_map_mul i j, mul_comm_of_isGate_of_disjoint i j (by simpa), W.gate_map_mul j i]
  | .index i, .index j => by
    rw [commute_iff_eq, ← W.index_mul' ⟨_, i⟩ ⟨_, j⟩, (Perm.Disjoint.commute fun s => by grind).eq, W.index_mul' ⟨_, j⟩ ⟨_, i⟩]

/-- Construction for charge projections used in `FirstWorld.germ`. -/
def θ : finitary →* ends (Neutral : Class L) where
  toFun σ := ⟨W.index σ * W.gate (bits σ.1), let ⟨_, h⟩ := σ.2
    mul_mem (mor_zero.1 (W.index_morphism h)) (mor_zero.1 (W.isMorphismGate (isGate_bits h)))⟩
  map_one' := Subtype.ext (by simp [W.index_one, W.gate_one])
  map_mul' σ τ := Subtype.ext <| by
    obtain ⟨⟨I, a⟩, J, b⟩ := And.intro σ.2 τ.2
    simp only [Subgroup.coe_mul, map_mul, W.index_mul' σ.2 τ.2, W.gate_map_mul (isGate_bits a) (isGate_bits b)]
    exact (W.commute_gate_index (isGate_bits a) τ.2).symm.mul_mul_mul_comm ..

/-- Construction for charge projections in terms of `Lin`, `Ranked`. -/
def germ : Germ L where
  gen I := {a | W.Gen I a}
  mono _ _ l _
  | .mat a h => .mat a (l h)
  | .index h => .index fun s m => h s (mt (@l s) m)
  | .gate h => .gate (isGate_mono h l)
  | .proj t h => .proj t fun s m => h s (mt (@l s) m)
  comm := W.gen_comm
  mor
  | .mat a _ => let ⟨_, h⟩ := exists_size a; ⟨_, W.mat_morphism _ h⟩
  | .index h => ⟨_, W.index_morphism h⟩
  | .gate h => ⟨_, W.isMorphismGate h⟩
  | .proj .. => ⟨_, mor_zero.2 (W.proj_ends ..)⟩
  θ := W.θ.toHomUnits
  θ_mem h := mul_mem (Subring.subset_closure (Gen.index h)) (Subring.subset_closure (Gen.gate (isGate_bits h)))
  conj {I a} σ h := by
    obtain ⟨J, f⟩ := σ.2
    have g : IsGate ↑J (bits σ.1) := isGate_bits f
    have out {s} (m : s ∉ I.image σ.1) : σ.1.symm s ∉ I := fun h => m (Finset.mem_image.2 ⟨_, h, by simp⟩)
    show ∃ b, W.Gen _ b ∧ SemiconjBy (W.index σ * W.gate (bits σ.1)) a b
    cases h with
    | mat a h => exact ⟨_, .mat a (Finset.mem_image_of_mem _ h), .mul_left (W.index_mat _ a f) (W.commuteGateMatrix _ a g)⟩
    | @index τ h =>
      have k s (m : s ∉ I.image σ.1) : (σ.1 * τ * σ.1⁻¹) s = s := by simp [h _ (out m)]
      exact ⟨_, .index k, .mul_left (by rw [SemiconjBy, ← W.index_mul' σ.2 ⟨_, h⟩, ← W.index_mul' ⟨_, k⟩ σ.2]; simp) (W.commute_gate_index g ⟨_, h⟩)⟩
    | gate h =>
      have k := isGate_conj_bits h σ.1; rw [← Finset.coe_image] at k
      exact ⟨_, .gate k, .mul_left (W.commute_gate_index k σ.2).symm (by rw [SemiconjBy, ← W.gate_map_mul g h, ← W.gate_map_mul k g]; simp)⟩
    | @proj ξ t h =>
      exact ⟨_, .proj (ξ := ξ.equivMapDomain σ.1) t fun s m => h _ (out m), .mul_left (W.index_proj _ t σ.2) <|
        W.mul_proj t (W.isMorphismGate g).choose_spec.1 (W.move_q · σ⁻¹.2.choose_spec (fun _ => rfl) fun _ => rfl)
          (W.move_q · σ⁻¹.2.choose_spec (fun _ => rfl) fun _ => rfl)⟩

end FirstWorld
end GaussianFoundations
