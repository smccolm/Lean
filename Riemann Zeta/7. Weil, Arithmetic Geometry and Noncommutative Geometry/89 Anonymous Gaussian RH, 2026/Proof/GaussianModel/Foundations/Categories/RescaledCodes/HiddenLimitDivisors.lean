-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Completion.Basic
import GaussianModel.Foundations.Categories.RescaledCodes.Twists
import GaussianModel.Foundations.Categories.RescaledCodes.PrimeIntervals

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Bridge LimitCategory
variable {P Q : Type} {V : Q → ℕ → DivisorGroup P}

theorem Scattered.eventually (h : Scattered V) {good : P → Prop} (most : ∀ᶠ p in cofinite, good p) (q) :
    ∀ᶠ n in hyperfilter ℕ, ∀ p, 0 < (V q n).1 p → good p := hyperfilter_le_cofinite <| eventually_cofinite.2 <|
  ((eventually_cofinite.1 most).biUnion fun p _ => Set.Subsingleton.finite (s := {n | 0 < (V q n).1 p}) fun _ a _ b => (h.once a b).2).subset
    fun n => by simp +contextual [and_comm]

theorem realizes_pull {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin}
    [World L] {τ : Twists C P} {δ} {W W' : C} {c : Chart L W} (h : Realizes τ δ c) (u : W' ⟶ W) [IsIso u] : Realizes τ δ (c.pull u) := by
  have sat {ι : Type} [Finite ι] {X : SumSubobject W' ι} (s : Sat X ⊤) : Sat (push u X) ⊤ := push_top (ι := ι) u ▸ s.push u
  refine ⟨fun _ => h.bdl _, fun s => by simp [h.ht_eq (sat s)], fun p Δ s t d => (h.distAt_eq p (sat s) (sat t) d).trans ?_⟩
  simp only [gap_eq, ← size_push degree u, push_sup, push_act, push_top]

variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) (τ : ∀ n, Twists (C n) P)

variable (V) in
/-- Structure for hidden limit divisors with fields including `L`, `K`, `τ'`, `twistsTo`. See `Cat.Scattered.exists_hidden`. -/
structure Hidden where
  /-- Field of `Hidden` used by `Cat.Family.IsAnyCode.exists_meshes`. -/
  L : Lin
  [world : World L]
  /-- Field of `Hidden` used by `Cat.Family.IsAnyCode.exists_meshes`. -/
  K : Completion Λ.D L
  /-- Field of `Hidden` with values in `Twists Λ.D P`. -/
  τ' : Twists Λ.D P
  twistsTo : Λ.TwistsTo τ τ'
  /-- Field of `Hidden` with values in `PrimeDivisors L P`. -/
  δ : PrimeDivisors L P
  realizes (s) {W} (h : Spectator W) : Realizes τ' δ (K.chart s h)
  /-- Field of `Hidden` with values in `Q → L.Div`. -/
  U : Q → L.Div
  nonneg (q) : 0 ≤ U q
  inf : Pairwise fun q q' => U q ⊓ U q' = 0
  tendsto (q) : Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 (ddeg (U q)))
  distAt_le {F X X' Y Y' q} {t ε : ℝ} (s h) : Λ.SubTo (F := F) X Y → Λ.SubTo X' Y' → 0 < t → 0 < ddeg (U q) →
    (∀ᶠ n in hyperfilter ℕ, ∀ p, 0 < (V q n).1 p → (τ n).distance p (t * (ξ n).exp * (V q n).1 p) (X n) (X' n) ≤ ε) →
      distAt (t • U q) (K.chart s h (auxiliaryTransform Y)) (K.chart s h (auxiliaryTransform Y')) ≤ ε

attribute [instance] Hidden.world

theorem Scattered.exists_twists (h : Scattered V) {d : Q → ℝ} (lim : ∀ q, Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 (d q))) :
    ∃ τ' : Twists Λ.D (P ⊕ {q // 0 < d q}), (∀ p, ∀ t > 0, Λ.IdealTo (fun n => ideal (τ n) ((t * (ξ n).exp) • prime p)) (auxiliaryTransform (τ'.O (.inl p) t))) ∧
      ∀ q, ∀ t > 0, Λ.IdealTo (fun n => ideal (τ n) ((t * (ξ n).exp) • V q.1 n)) (auxiliaryTransform (τ'.O (.inr q) (t * d q.1))) := by
  let V' : P ⊕ {q // 0 < d q} → ℕ → DivisorGroup P := Sum.elim (fun p _ => prime p) fun q n => (d q)⁻¹ • V q n
  have v : ∀ q n, 0 ≤ V' q n := Sum.forall.2 ⟨fun _ _ => Finsupp.single_nonneg.2 zero_le_one, fun q n p => mul_nonneg (inv_pos.2 q.2).le (h.nonneg q n p)⟩
  have old {p q n} (l : 0 < (V' (.inl p) n).1 q) : q = p := (Finsupp.single_apply_ne_zero.1 l.ne').1
  have new {p q n} (l : 0 < (V' (.inr q) n).1 p) : 0 < (V q n).1 p := pos_of_mul_pos_right l (inv_pos.2 q.2).le
  obtain ⟨τ', j⟩ := Λ.exists_twists τ v (Sum.forall.2 ⟨by simp [V'], fun q => by simpa [V', q.2.ne'] using (lim q).const_mul (d q)⁻¹⟩) <| by
    rintro (p | q) (p' | q') ne
    · exact .of_forall fun n _ a b => ne (by rw [← old a, ← old b])
    · exact (h.eventually (eventually_cofinite_ne p) q').mono fun n k _ a b => k _ (new b) (old a)
    · exact (h.eventually (eventually_cofinite_ne p') q).mono fun n k _ a b => k _ (new a) (old b)
    · exact .of_forall fun n _ a b => ne (congrArg _ (Subtype.ext (h.once (new a) (new b)).1))
  refine ⟨τ', fun p => j (.inl p), fun q t t0 => ?_⟩
  simpa only [V', Sum.elim_inr, smul_smul, mul_right_comm t (d q), mul_inv_cancel_right₀ q.2.ne'] using j (.inr q) _ (mul_pos t0 q.2)

theorem Scattered.exists_hidden (h : Scattered V) (hc : CompletionsExist) : Nonempty (Hidden V Λ τ) := by
  have : ∀ q, ∃ d ∈ Set.Icc 0 1, Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 d) := fun q => isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map _)
    (Ultrafilter.mem_map.2 (univ_mem' fun n => ⟨(divisors P).degree_nonneg _ (h.nonneg q n), h.le_one q n⟩))
  choose d mem lim using this
  obtain ⟨τ', old, new⟩ := h.exists_twists Λ τ lim
  obtain ⟨L, _, K, δ, real⟩ := hc _ _ τ'
  have real s {W} (w : Spectator W) : Realizes τ' δ (K.chart s w) := realizes_pull (real ..) _
  let U q := if l : 0 < d q then d q • δ.div (.inr ⟨q, l⟩) else 0
  have deg q : ddeg (U q) = d q := by obtain l | l := (mem q).1.eq_or_lt' <;> simp [U, l, δ.divisorDegree_div]
  refine ⟨L, K, ⟨(τ'.O <| .inl ·), fun _ => τ'.length _, fun _ => τ'.add _, fun n => τ'.sup (by simpa)⟩, twistsTo_iff.2 old,
    ⟨(δ.div <| .inl ·), fun _ => δ.div_nonneg _, fun _ => δ.divisorDegree_div _, fun n => δ.div_inf (by simpa)⟩,
    fun s _ w => ⟨(real s w).bdl, (real s w).ht_eq, fun _ => (real s w).distAt_eq _⟩, U, fun q => ?_, fun q q' n => ?_, by simpa only [deg],
    fun {F X X' Y Y' q t ε} s w x x' t0 l con => ?_⟩
  · unfold U; split; exacts [smul_nonneg (mem q).1 (δ.div_nonneg _), le_rfl]
  · have pos q p := smul_nonneg (mem q).1 (δ.div_nonneg p)
    dsimp only [U]; split_ifs <;> simp [pos, Probe.smul_inf_smul (mem q).1 (mem q').1, δ.div_inf, n]
  rw [deg] at l
  have Δ := mul_pos t0 l
  have pos n : 0 ≤ (t * (ξ n).exp) • V q n := fun p => mul_nonneg (by positivity) (h.nonneg q n p)
  rw [show U q = _ from dite_eq_left l, smul_smul, (real s w).distAt_eq _ (subbundle_iff.1 x.subbundle) (subbundle_iff.1 x'.subbundle) Δ, div_le_iff₀ Δ]
  refine le_of_tendsto_of_tendsto ((new ⟨q, l⟩ t t0).tendsto_gap (fun n => (size_ideal _ (pos n)).1) x x') (((lim q).const_mul t).const_mul ε) (con.mono fun n con => ?_)
  simp only [div_le_iff₀ (ξ n).exp_pos]
  exact (gap_ideal_le _ (pos n) fun p l => con p (pos_of_mul_pos_right l (by positivity))).trans_eq (by rw [map_smul, smul_eq_mul]; ring)

end GaussianFoundations.Cat
