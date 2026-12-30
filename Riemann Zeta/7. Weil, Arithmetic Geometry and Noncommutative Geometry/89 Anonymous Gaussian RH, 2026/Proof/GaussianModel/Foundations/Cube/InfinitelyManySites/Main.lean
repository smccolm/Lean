-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.InfinitelyManySites.FiniteStage
import GaussianModel.Foundations.Cube.InfinitelyManySites.FlagLimits

noncomputable section
namespace GaussianFoundations.Cube.InfiniteSiteLimit
open NumberField IsDedekindDomain Filter Topology Lin.Sub Equiv

variable {K : Type} [Field K] [NumberField K] {C D : ℝ} {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]
  {T : I → Finset Site} {S : I → Finset (HeightOneSpectrum (𝓞 K))} (W : ∀ i, Stage (T i) (S i) C D) (hD : 0 < D)
  (hT : ∀ J, ∀ᶠ i in 𝒰, J ⊆ T i) (hS : Tendsto S 𝒰 atTop)
include hD hT

omit [Unbounded (𝒰 : Filter I)] in
theorem light (ξ : Site →₀ ℝ) : ∃ B, ∃ c > (0 : ℝ), ∀ᶠ i in 𝒰, ∀ t ≥ (0 : ℝ),
    rk ((W i).F.q (fun x => ξ x) (c * (t + 1))) ≤ B * Real.exp (-t) := by
  induction ξ using Finsupp.induction with
  | zero => exact ⟨0, 1, one_pos, .of_forall fun i t l => by
      simp [← Pi.zero_def, ((W i).F.q_add hD).zero, Flag.zero_apply, show ¬t + 1 ≤ 0 by linarith]⟩
  | single_add x a ξ _ ha ih =>
    obtain ⟨B, c, pos, h⟩ := ih
    refine ⟨C + B, |a| + c, by positivity, (h.and (hT {x})).mono fun i h t l => ?_⟩
    rw [show (fun y : T i => (Finsupp.single x a + ξ) y) = Pi.single ⟨x, by simpa using h.2⟩ a + fun y : T i => ξ y by
      ext; simp [Pi.single_apply, Finsupp.single_apply, Subtype.ext_iff, eq_comm], (W i).F.q_add hD, add_mul C]
    exact (rk_mono (Flag.add_le_sup _ _ (add_mul ..).ge)).trans <| (rk_sup_le ..).trans <|
      add_le_add ((W i).F.tail_single hD _ ha l) (h.1 t l)

-- The two one-sided estimates require no unboundedness assumption.
omit [Unbounded (𝒰 : Filter I)] in
theorem tails_le (ξ : Site →₀ ℝ) : ∃ B, ∃ c > (0 : ℝ), ∀ᶠ i in 𝒰, ∀ t ≥ (0 : ℝ),
    Flag.tails ((W i).F.q fun x => ξ x) (c * (t + 1)) ≤ B * Real.exp (-t) := by
  obtain ⟨B, c, pos, h⟩ := light W hD hT ξ
  obtain ⟨B', c', pos', h'⟩ := light W hD hT (-ξ)
  refine ⟨B + B', c + c', by positivity, (h.and h').mono fun i h t l => ?_⟩
  have e := (Flag.add_eq_zero_iff_steps.1 (((W i).F.q_add hD).add_neg fun x => ξ x)).2
    (-((c + c') * (t + 1))) (c' * (t + 1)) (by nlinarith)
  rw [add_mul B]
  exact add_le_add ((rk_mono (Flag.step_le _ (by nlinarith))).trans (h.1 t l))
    ((sub_le_iff_le_add'.2 ((rk_mono e.ge).trans (rk_sup_le ..))).trans (h.2 t l))

omit hD hT in
theorem exists_near {L : I → Lin} [∀ i, Ranked (L i)] {X : ∀ i, (L i).Sub Unit} {V : ∀ i, Set ((L i).Sub Unit)}
    (h : ∀ i, X i ∈ closure (V i)) :
    ∃ Z : ∀ i, (L i).Sub Unit, (∀ i, Z i ∈ V i) ∧ Tendsto (fun i => dist (X i) (Z i)) 𝒰 (𝓝 0) := by
  obtain ⟨N, t⟩ := Unbounded.out (l := (𝒰 : Filter I))
  choose Z m d using fun i => Metric.mem_closure_iff.1 (h i) (1 / (N i + 1)) (by positivity)
  exact ⟨Z, m, squeeze_zero (fun _ => dist_nonneg) (fun i => (d i).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp t)⟩

set_option maxHeartbeats 800000 in
include W hS in
theorem exists_initialGateStructure : ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L), Nonempty (FirstWorld K L) := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := UltraOn.exists 𝒰 (tame 𝒰 fun i => (W i).pre)
  have cpl := Λ.complete closed_tame
  have hp E : ∀ᶠ i in 𝒰, (W i).pre.degree E = (finsuppDivisors K).degree E := by
    obtain ⟨E, rfl⟩ := divisor.surjective E; exact (hS.eventually_ge_atTop _).mono fun i => (W i).degree E
  let dg := degrees Λ hp
  obtain ⟨Q, Λ', ext⟩ := exists_extend Λ
  let op i (g : Perm (T i → Bool)) (a : Adm (T i) (S i)) :=
    Module.toAddMonoidEnd (Op (Adm (T i) (S i)) (T i)) (W i).F.L.M (.single g a)
  have op_mul i g h a b : op i g a * op i h b = op i (g * h) (a * b) := by
    simp only [op, ← map_mul, MonoidAlgebra.single_mul_single]
  have op_one i : op i 1 1 = 1 := map_one _
  have op_add i a b : op i 1 a + op i 1 b = op i 1 (a + b) := by simp only [op, map_add, MonoidAlgebra.single_add]
  have (g : ∀ i, Perm (T i → Bool)) (a : ∀ i, Adm (T i) (S i)) (E₀) (h : ∀ᶠ i in 𝒰, SizeLe (a i).1 E₀) :
      ∃ b, HasOperatorLimit Λ' (fun i => op i (g i) (a i)) b ∧ ∀ E, (∀ᶠ i in 𝒰, SizeLe (a i).1 E) → IsMorphism b (divisor E) := by
    choose G gr d le using fun i => (W i).graph (.single (g i) (a i))
    have le E (h : ∀ᶠ i in 𝒰, SizeLe (a i).1 E) := h.mono fun i => le i _ _ E rfl
    obtain ⟨B, hB⟩ := exists_lipschitz hp (Sum.elim (fun _ : Unit => 0) fun _ : Unit => divisor E₀)
    have t : tame 𝒰 (fun i => (W i).pre) G := Tame.of_le (C := |B| * 2) d <| (hB.and (le _ h)).mono fun i h => by
      have := h.1 _ ⊥ (d i) (by simp)
      rw [PreDegrees.vol_bot, dist_zero_right, dist_comm, dist_of_le bot_le, rk_bot, sub_zero] at this
      exact h.2.trans <| (le_abs_self _).trans <| this.trans <|
        mul_le_mul (le_abs_self B) (by simpa using rk_le_card (G i)) (rk_nonneg _) (abs_nonneg _)
    obtain ⟨b, hb⟩ := exists_graph (Λ := Λ) t gr
    obtain ⟨q, e⟩ := ext (X := G) t (by simp)
    refine ⟨b, ⟨G, q, gr, e ▸ hb⟩, fun E h => ?_⟩
    have := HtLe.of_tendsto (Λ := Λ) t (le E h) (tendsto_volume Λ hp _ t)
    exact ⟨_, hb, ⟨_, this⟩, sub_nonneg.2 this.le⟩
  have op_q i g a (y z : Flag ((W i).F.L.Sub Unit))
      (h : ∀ t, ∀ x ∈ y t, (MonoidAlgebra.single g a : Op (Adm (T i) (S i)) (T i)) • x ∈ z t) :
      ∀ t, ∀ x ∈ y t, (fun k => op i g a (x k)) ∈ z t := h
  clear_value op
  have ne i : Nonempty (Adm (T i) (S i)) := ⟨1⟩
  have ne' : Nonempty (∀ i, Adm (T i) (S i)) := ⟨1⟩
  have site (x : Site) (a : Large K) : ∃ c : ∀ i, Adm (T i) (S i),
      ∀ᶠ i in 𝒰, ∃ m : x ∈ T i, (c i).1 = fun n => onSite ⟨x, m⟩ (a.1 n) := by
    refine (skolem (P := fun i (c : Adm (T i) (S i)) => ∃ m : x ∈ T i, c.1 = fun n => onSite (⟨x, m⟩ : T i) (a.1 n))).1 ?_
    filter_upwards [hT {x}, hS.eventually (eventually_onSite a)] with i m h
    exact ⟨⟨_, h (T i) ⟨x, by simpa using m⟩⟩, _, rfl⟩
  choose c hc using site
  have size x (a : Large K) {E} (h : SizeLe a.1 E) : ∀ᶠ i in 𝒰, SizeLe (c x a i).1 E :=
    (hc x a).mono fun i ⟨_, e⟩ => e ▸ sizeLe_onSite h _
  have index_id i : index (S i) (id : T i → T i) = 1 := Subtype.ext (funext fun _ => moveIndex_id)
  choose mat tm mm using fun x (a : Large K) => this (fun _ => 1) (c x a) a.2.choose <| size x a
    fun v c l => .of_forall fun n i j => (a.2.choose_spec v n i j).trans (by gcongr)
  choose idx ti mi using fun σ => this (fun _ => 1) (fun i => index (S i) (resPerm (T i) σ)) 0
    (.of_forall fun _ => sizeLe_moveIndex _)
  have size1 : ∀ᶠ i in 𝒰, SizeLe (1 : Adm (T i) (S i)).1 0 := .of_forall fun i => index_id i ▸ sizeLe_moveIndex _
  choose gate tg mg using fun γ => this (fun i => restrictGate (T i) γ) (fun _ => 1) 0 size1
  have neutral (ξ : Site →₀ ℝ) t : Q (fun i => (W i).F.q (fun x => ξ x) t) ∧
      HtLe Λ (Λ'.lim fun i => (W i).F.q (fun x => ξ x) t) 0 := by
    obtain ⟨Z, m, d⟩ := exists_near (𝒰 := 𝒰) fun i => (W i).neutral (fun x => ξ x) t
    have l : ∀ᶠ i in 𝒰, _ := .of_forall fun i => (m i).2
    have t := Tame.of_le (fun i => (m i).1) l
    exact ⟨(ext t d).1, subset_closure ⟨Z, t, (ext t d).2.symm, l⟩⟩
  obtain ⟨q, lim, pair, four⟩ := exists_flags Λ' (fun (ξ : Site →₀ ℝ) i => (W i).F.q fun x => ξ x)
    (fun ξ t => (neutral ξ t).1) (tails_le W hD hT)
  have maps {a b} (h : HasOperatorLimit Λ' a b) {ξ η : Site →₀ ℝ}
      (m : ∀ᶠ i in 𝒰, ∀ t, ∀ x ∈ (W i).F.q (fun x => ξ x) t, (fun k => a i (x k)) ∈ (W i).F.q (fun x => η x) t) t :=
    h.isClosed.mem_of_tendsto ((lim ξ t).prodMk_nhds (lim η t))
      (.of_forall fun t => h.maps (neutral ξ t).1 (neutral η t).1 (m.mono fun _ m => m t))
  have add x a b : mat x (a + b) = mat x a + mat x b := (tm ..).add (tm ..) (tm ..) <| by
    filter_upwards [hc x a, hc x b, hc x (a + b)] with i ⟨_, e⟩ ⟨_, f⟩ ⟨_, g⟩
    rw [op_add]; congr 1; ext : 2; simp [e, f, g, onSite_add]
  refine ⟨L, _, cpl, dg, ⟨{
    div p := divisor (.single p 1)
    div_nonneg p := (Finsupp.single_nonneg.2 zero_le_one : 0 ≤ Finsupp.single p (1 : ℝ))
    divisorDegree_div p := (degree_divisor _).trans (by simp)
    div_inf {p p'} h := Subtype.ext <| funext fun r : Spot K =>
      show min (Finsupp.single p (1 : ℝ) r) (Finsupp.single p' 1 r) = 0 by classical grind
    mat x := RingHom.mk' ⟨⟨mat x, (tm ..).eq_one ?_⟩, fun a b => (tm ..).mul (tm ..) (tm ..) ?_⟩ (add x)
    mat_congr x a b h := ?_
    mat_morphism x a E h := ?_
    mat_mat {x y} a b h := (tm ..).square (tm ..) (tm ..) (tm ..) ?_
    index := idx
    index_one := (ti _).eq_one (.of_forall fun i => ?_)
    index_mul {J σ τ} h h' := (ti _).mul (ti _) (ti _) ((hT J).mono fun i l => ?_)
    index_morphism _ := map_zero (divisor (K := K)) ▸ mi _ 0 (.of_forall fun _ => sizeLe_moveIndex _)
    index_mat {J σ} x a h := (ti _).square (tm ..) (tm ..) (ti _) ?_
    gate := gate
    gate_one := (tg _).eq_one (.of_forall fun i => ?_)
    gate_mul {J γ δ} h h' := (tg _).mul (tg _) (tg _) ((hT J).mono fun i l => ?_)
    isMorphismGate _ := map_zero (divisor (K := K)) ▸ mg _ 0 size1
    commuteGateMatrix _ _ _ := (tg _).square (tm ..) (tm ..) (tg _) (by simp [op_mul])
    commuteGateIndex _ _ := (tg _).square (ti _) (ti _) (tg _) (by simp [op_mul])
    q := q
    neutral_q ξ t := ?_
    pair_q := ⟨4 * D, by positivity, fun ξ η => tendsto_nhds_unique_of_eventuallyEq (pair ξ η) tendsto_const_nhds
      ((hT ξ.support).mono fun i l => ((W i).F.pair_q hD ..).trans ?_)⟩
    integrable_q _ := four _
    mat_q x a ξ := maps (tm x a) (.of_forall fun i => op_q i _ _ _ _ ((W i).F.gate_smul_mem hD (I := ∅) ⟨by simp, by simp⟩ _ (by simp)))
    index_q ξ t _ := maps (ti _) (.of_forall fun i => op_q i _ _ _ _ ((W i).F.gate_smul_mem hD (I := ∅) ⟨by simp, by simp⟩ _ (by simp))) t
    gate_q {J _ _} t h e := maps (tg _) ((hT J).mono fun i l =>
      op_q i _ _ _ _ ((W i).F.gate_smul_mem hD (isGate_restrictGate h l) _ fun a m b => e a m b)) t
    move_q {J σ γ ξ η} t h e e' := maps (tg _) ((hT J).mono fun i l => op_q i _ _ _ _ ?_) t }⟩⟩
  · filter_upwards [hc x 1] with i ⟨_, e⟩
    rw [← op_one]; congr 1; ext : 2; simp [e, onSite_one]
  · filter_upwards [hc x a, hc x b, hc x (a * b)] with i ⟨_, e⟩ ⟨_, f⟩ ⟨_, g⟩
    rw [op_mul]; congr 1; ext : 2; simp [e, f, g, onSite_mul]
  · have := eq_zero_of_neg (mm x (a - b) (.single none (-1)) (size x _ fun v c _ => h.mono fun n e i j => by
      simp [e, Real.exp_nonneg])) ((degree_divisor _).trans_lt (by simp [-Finsupp.single_neg]))
    change mat x a = mat x b
    simpa [this] using add x (a - b) b
  · have e : Finsupp.linearCombination ℝ (fun p => divisor (.single p 1)) = (divisor (K := K)).toLinearMap :=
      Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp)
    exact (congrArg (IsMorphism (mat x a)) (DFunLike.congr_fun e E)).mpr (mm x a E (size x a h))
  · filter_upwards [hc x a, hc y b] with i ⟨m, e⟩ ⟨m', f⟩
    rw [op_mul, op_mul]; congr 1; ext : 2; simpa [e, f] using onSite_comm (by simpa) ..
  · rw [← op_one, ← index_id]; congr 2; ext; simp [resPerm]
  · rw [op_mul, show resPerm (T i) (σ * τ) = resPerm _ σ ∘ resPerm _ τ by
      ext; rw [resPerm_apply (fun x m => by rw [Perm.mul_apply, h' x m, h x m]) l]; simp [resPerm_apply h l, resPerm_apply h' l]]
    exact congrArg _ (Subtype.ext (funext fun _ => moveIndex_comp ..))
  · filter_upwards [hc x a, hc (σ x) a, hT J] with i ⟨m, e⟩ ⟨m', f⟩ l
    let τ : Perm (T i) := .ofBijective (resPerm _ σ) <| Finite.injective_iff_bijective.1 fun a b e =>
      Subtype.ext (σ.injective (by rw [← resPerm_apply h l, e, resPerm_apply h l]))
    rw [show (⟨_, m'⟩ : T i) = τ ⟨x, m⟩ from Subtype.ext (resPerm_apply h l ⟨x, m⟩).symm] at f
    rw [op_mul, op_mul]; congr 1; ext : 2
    simp only [Subring.coe_mul, Pi.mul_apply, e, f]; exact moveIndex_onSite τ ..
  · rw [← op_one]; congr 1
    exact Equiv.ext ((res_surjective _).forall.2 (restrictGate_apply (I := ∅) ⟨by simp, by simp⟩ (by simp)))
  · have g : IsGate ↑J (γ * δ) := ⟨fun x b m => (h.writes _ b m).trans (h'.writes x b m), fun x y e => h.reads _ _ (h'.reads x y e)⟩
    rw [op_mul, mul_one]; congr 1
    exact Equiv.ext ((res_surjective _).forall.2 (by simp [restrictGate_apply g l, restrictGate_apply h l, restrictGate_apply h' l]))
  · have := (Degrees.closed (L := L) 0).mem_of_tendsto (lim ξ t)
      (.of_forall fun t => ⟨⟨_, (neutral ξ t).2⟩, (neutral ξ t).2.le⟩)
    exact ⟨this.1, this.2.antisymm (Degrees.ht_nonneg this.1)⟩
  · rw [ξ.sum_of_support_subset l _ (by simp), ← Finset.sum_coe_sort (T i)]
  · have g : IsGate ↑J γ := ⟨by simp +contextual [e, h], fun x y k b m => by
      simpa [e, resPerm_apply h le_rfl] using k _ (resPerm J σ ⟨b, m⟩).2⟩
    convert (W i).F.move_q hD (g := restrictGate _ γ) (σ := resPerm _ σ) ((res_surjective _).forall.2 fun x => by
      ext; simp [restrictGate_apply g l, e, resPerm_apply h l]) fun x => ξ x
    simp [e', resPerm_apply h l]

omit hD hT in
theorem exists_initialChargedBitModel_of_fibres (hD : 0 < D) (h : ∀ (T : Finset Site) (S : Finset (HeightOneSpectrum (𝓞 K))), (∃ l : ℕ, T.card = 4 ^ l) →
      Nonempty (Fibre T (coeffs T S) (places S) C D)) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L), Nonempty (FirstWorld K L) := by
  classical
  choose T l e using fun J : Finset Site => Infinite.exists_superset_card_eq J (4 ^ J.card) (Nat.lt_pow_self (by simp)).le
  let I := Finset Site × Finset (HeightOneSpectrum (𝓞 K))
  have : Unbounded (atTop ×ˢ atTop : Filter I) := ⟨_, tendsto_card_atTop_atTop.comp tendsto_fst⟩
  exact exists_initialGateStructure (𝒰 := .of (atTop ×ˢ atTop : Filter I)) (T := fun i => T i.1) (S := Prod.snd)
    (fun i => (nonempty_stage (h _ _ ⟨_, e _⟩).some hD).some) hD
    (fun J => Ultrafilter.of_le _ ((tendsto_fst.eventually_ge_atTop J).mono fun i m => m.trans (l _)))
    (tendsto_snd.mono_left (Ultrafilter.of_le _))

end GaussianFoundations.Cube.InfiniteSiteLimit
