-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.Marks.Gates
import GaussianModel.Foundations.Theta.Marks.UniformFunctions
import GaussianModel.Foundations.Slopes.Height

noncomputable section
namespace GaussianFoundations.Theta.Marks
open GaussianFoundations.Flag Equiv Function Finset
open scoped Classical
variable {L : Lin} [World L] {C : ℝ}

variable (L) in
/-- Structure for bits with fields including `on_Q`, `on_R`, `mean_Q`, `mean_R`. See `Theta.Marks.separate`. -/
structure Witness (S : Set Site) (c ε B s : ℝ) where
  /-- Parameters of `Witness` shared by the fields that follow. -/
  (Q R : Flag (L.Sub Unit))
  /-- Parameters of `Witness` shared by the fields that follow. -/
  (Φ t : ℝ)
  on_Q (t) : On S (Q t)
  on_R (t) : On S (R t)
  mean_Q : Q.mean = 0
  mean_R : R.mean = 0
  norm_Q : ‖Q‖ ^ 2 ≤ B
  norm_R : ‖R‖ ^ 2 ≤ B
  abs_le : |Φ| ≤ 1
  tangent (V) : Q.meanOn V + R.meanOn V ≤ Φ + t * (rk V - s)
  strict (V) : Q.meanOn V + R.meanOn V ≤ Φ + t * (rk V - s) + ε * (rk V - (s - c))

variable (L) in
/-- Structure for bits with fields including `Y`, `s`, `off`, `neutral`. See `Theta.Marks.exists_bits`. -/
structure Bits (S : Set Site) (Ω G : Type) [AddCommGroup G] (c ε δ : ℝ) where
  /-- Field of `Bits` used by `Theta.Marks.Bits.dist_le`. -/
  Y : (Ω → G) → L.Sub Unit
  /-- Field of `Bits` with values in `ℝ`. -/
  s : ℝ
  off (f) : On S (Y f)
  neutral (f) : Neutral (Y f)
  rk_eq (f) : rk (Y f) = s
  lt_one : s < 1
  carry {f g} (A : Finset G) : (∀ ω, f ω - g ω ∈ A) → dist (Y f) (Y g) ≤ #A * δ
  add (f) {g} : Uniform g → 6 * c ≤ dist (Y (f + g)) (Y f)
  charge {κ : Type} [Fintype κ] (f) {g : Ω → κ ⊕ κ → G} : Uniform g → ∃ W : Witness L S c ε (1 + Fintype.card κ) s, ∀ h : (κ → G) → G,
    W.Φ ≤ W.Q.meanOn (Y (f + fun ω => h (g ω ∘ .inl))) ∧ W.R.meanOn (Y (f + fun ω => h (g ω ∘ .inr))) = 0

theorem meanOn_q {β : Type} [Fintype β] {site : β → Site} (𝒞 : Charges L site C) (inj : Injective site) {I ξ} {V : L.Sub Unit}
    (h : On (site '' I) V) (k : ∀ b ∈ I, ξ b = 0) : (𝒞.q ξ).meanOn V = 0 :=
  meanOn_eq_zero (𝒞.mean_q ξ) fun t =>
    (On.indep (𝒞.on_q ξ t) h ((Set.disjoint_image_iff inj).2 (Set.disjoint_left.2 fun b n m => n (k b m)))).rk_inf

theorem exists_split {R P G κ : Type} [Fintype R] [Fintype P] [Fintype κ] (e : (R → Bool) ≃ G) {site : R ⊕ P → Site} (𝒞 : Charges L site C)
    (inj : Injective site) {a : ℝ} (n : Fintype.card R * a ^ 2 = 1) (t) {g : (P → Bool) → κ ⊕ κ → G} (u : Uniform g) :
    ∃ (σ : _) (η : P → ℝ), ∑ p, η p ^ 2 = Fintype.card κ ∧ ∀ h : (κ → G) → Perm G, let Y := 𝒞.q (vec a 0) t
      (𝒞.q (vec a 0)).meanOn Y ≤ (move 𝒞 (side σ) (𝒞.q (vec a η))).meanOn (𝒞.gate (act e fun x => h (g x ∘ .inl)) Y) ∧
        (move 𝒞 (side σ) (𝒞.q (vec 0 (-η)))).meanOn (𝒞.gate (act e fun x => h (g x ∘ .inr)) Y) = 0 := by
  obtain ⟨j, σ, k⟩ := ((uniform_equiv ((piCongrRight fun _ => e.symm).trans (Equiv.curry (κ ⊕ κ) R Bool).symm)).comp u).exists_register
  replace k x i : g (σ x) i = e fun b => x (j (i, b)) := e.symm_apply_eq.1 (funext fun b => congrFun (k x) (i, b))
  let J := univ.image fun p : κ × R => j (.inl p.1, p.2)
  let η p := if p ∈ J then a else 0
  refine ⟨σ, η, ?_, fun h => ?_⟩
  · have : #J = Fintype.card κ * Fintype.card R := (card_image_of_injective _ fun _ _ => by simp [Prod.ext_iff]).trans (by simp)
    simp [η, this, mul_assoc, n]
  dsimp only; constructor <;> rw [← gate_side_gate_act_comp e _ σ, meanOn_move]
  · have : move 𝒞 (act e fun x => h (g (σ x) ∘ .inl)) (𝒞.q (vec a η)) = 𝒞.q (vec a η) := Flag.ext fun t =>
      gate_act_eq_self_of_dependsOn e 𝒞 t (J := J) (fun x y m => by simp only [comp_def, k]; congr! 4; exact m _ (by simp [J])) (by simp +contextual [η])
    rw [← this, meanOn_move, show vec (R := R) a η = vec a 0 + vec 0 η by ext (_ | _) <;> simp, q_add]
    refine le_trans ?_ (le_meanOn_add ..)
    rw [meanOn_q 𝒞 inj (ξ := vec 0 η) (𝒞.on_q ..) (by simp), add_zero]
  · refine meanOn_q 𝒞 inj (𝒞.on_gate (isGate_act_of_dependsOn e (J := (↑J)ᶜ) fun x y m => ?_) le_rfl (On.mono (𝒞.on_q ..) (Set.image_mono ?_))) ?_
    · simp only [comp_def, k]; congr! 4; exact m _ (by simp [J])
    · rintro (_ | _) <;> simp
    · simp +contextual [η]

variable (L C) in
/-- Predicate for bits used in `Theta.Marks.exists_bits`, `Theta.Marks.exists_marks`. -/
def HasCharges : Prop := ∀ (β : Type) [Fintype β] (site : β → Site), site.Injective → Nonempty (Charges L site C)

theorem exists_bits (H : HasCharges L C) (s : Site) :
    ∃ c > 0, ∃ ε > 0, ∀ δ > 0, ∃ T : ℕ, ∀ (P : Type) [Fintype P], Nonempty (Bits L {s}ᶜ (P → Bool) (ZMod (2 ^ T)) c ε δ) := by
  obtain ⟨B, pB, l⟩ : ∃ B > (0 : ℝ), C ≤ B ^ 2 / 16 := ⟨4 * |C| + 4, by positivity, by nlinarith [le_abs_self C, abs_nonneg C]⟩
  obtain ⟨c, pc, level⟩ := exists_level L (a := B⁻¹ / 3) (by positivity)
  obtain ⟨ε, pε, hε⟩ : ∃ ε > 0, (c / 6)⁻¹ * ε = c / 2 := ⟨c / 6 * (c / 2), by positivity, by field_simp⟩
  refine ⟨c / 6, by positivity, ε, pε, fun δ pδ => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / 8 * (c / 2) by positivity)
  refine ⟨(N + 1) ^ 2, fun P _ => ?_⟩
  have n : Fintype.card (Fin ((N + 1) ^ 2)) * (1 / (N + 1) : ℝ) ^ 2 = 1 := by simp; field_simp
  generalize (N + 1) ^ 2 = T at n ⊢
  have e : (Fin T → Bool) ≃ ZMod (2 ^ T) := Fintype.equivOfCardEq (by simp)
  obtain ⟨site, inj, new⟩ := Site.exists_new (Fin T ⊕ Fin T ⊕ Option P) (Set.countable_singleton s)
  obtain ⟨𝒞⟩ := H _ site inj
  obtain ⟨a, ha, far⟩ := exists_sign e 𝒞 n pB l
  rw [← ha] at n
  obtain ⟨r', near, carry⟩ : ∃ r' : Flag (L.Sub Unit), dist (𝒞.q (vec a 0)) r' ≤ 1 / (N + 1) ∧ ∀ t (f : (P → Bool) → _) (A : Finset _), (∀ ω, f ω ∈ A) →
      cost e (fun x => .addLeft (f fun p => x (.inr (some p)))) 𝒞 a t ≤ #A * (8 * dist (𝒞.q (vec a 0) t) (r' t)) := by
    refine ⟨_, ?_, fun t f A m => le_trans (by simp [m])
      (cost_carry_le_card_mul_eight_mul_dist e 𝒞 a t (.inr none) (f := fun x => f fun p => x (.inr (some p))) (by simp) A)⟩
    refine le_of_sq_le_sq ((dist_sq_le ..).trans ?_) (by positivity)
    rw [← ha]; simp [d2_sq, norm_q, 𝒞.pair_q, Pi.single_apply]; linarith
  set r := 𝒞.q (vec a 0)
  have nr : ‖r‖ ^ 2 = 1 := by simpa [r, norm_q] using n
  have anti t : 0 ≤ rk (r t) - rk (r.shift (-ε) t) := sub_nonneg.2 (rk_mono (by simpa using r.step_le (by linarith)))
  obtain ⟨t, far, g⟩ := level _ r (by simpa only [norm_move]) nr far _ _
    (((integrates_rk_sub r (r.shift (-ε))).mul (c / 6)⁻¹).add ((integrates_dist r r').mul (δ / 8)⁻¹)) (fun t => by have := anti t; positivity)
    ((add_le_add (hε.le.trans' (by simp)) ((inv_mul_le_iff₀ (by positivity)).2 (near.trans hN.le))).trans (by simp))
  have thin := (inv_mul_le_one₀ (by positivity)).1 (le_of_add_le_of_nonneg_left g (by positivity))
  have cheap := (inv_mul_le_one₀ (by positivity)).1 (le_of_add_le_of_nonneg_right g (by have := anti t; positivity))
  let γ (f : (P → Bool) → ZMod (2 ^ T)) := act e fun x : Fin T ⊕ Option P → Bool => .addLeft (f fun p => x (.inr (some p)))
  have add f g : 𝒞.gate (γ (f + g)) (r t) = 𝒞.gate (γ f) (𝒞.gate (γ g) (r t)) := by
    rw [← 𝒞.gate_mul]; simp only [γ, ← map_mul, Pi.add_apply, Equiv.addLeft_add]; rfl
  have res := uniform_restrict (j := fun p : P => (.inr (some p) : Fin T ⊕ _)) fun _ _ => by simp
  have sub I : site '' I ⊆ {s}ᶜ := Set.image_subset_iff.2 fun b _ => new b
  have off γ ξ t : On {s}ᶜ (𝒞.gate γ (𝒞.q ξ t)) :=
    𝒞.on_gate (I := .univ) ⟨by simp, fun x y h => by simp [show x = y from funext fun b => h b trivial]⟩ (sub _) (On.mono (𝒞.on_q ..) (sub _))
  refine ⟨fun f => 𝒞.gate (γ f) (r t), rk (r t), fun _ => off .., fun _ => ⟨𝒞.isBundle_gate _ (𝒞.isBundle_family ..), (𝒞.height_gate _ (𝒞.isBundle_family ..)).trans (𝒞.ht_q ..)⟩,
    by simp, ?_, fun {f g} A m => ?_, fun f g u => ?_, fun {κ} _ f g u => ?_⟩
  · refine (rk_strictMono (lt_top_iff_ne_top.2 fun h => ?_)).trans_eq (by simp)
    simp [h] at far; linarith
  · rw [← add_sub_cancel g f, add, Emb.dist_eq]; exact (carry t (f - g) A m).trans (by gcongr; linarith)
  · obtain ⟨σ, h⟩ := (u.comp res).exists_perm ((uniform_equiv (e.trans (.neg _))).comp (uniform_restrict Sum.inl_injective))
    rw [add, Emb.dist_eq]; refine le_trans ?_ (cost_functional_comp_eq e _ σ 𝒞 a t).le
    simp only [h]; exact le_trans (by linarith) far
  obtain ⟨σ, η, hη, h⟩ := exists_split e 𝒞 inj n t (u.comp res)
  let q ξ := move 𝒞 (γ f * side σ) (𝒞.q ξ)
  have hq τ : q (vec a 0) τ = 𝒞.gate (γ f * side σ) (r τ) := rfl
  have tangent V τ : (q (vec a η)).meanOn V + (q (vec 0 (-η))).meanOn V ≤ r.meanOn (r τ) + τ * (rk V - rk (r τ)) := by
    refine (le_meanOn_add ..).trans ?_
    rw [← move_add, ← q_add, show vec (R := Fin T) a η + vec 0 (-η) = vec a 0 by ext (_ | _) <;> simp]
    exact (meanOn_le_step _ V τ).trans (by simp [r])
  refine ⟨⟨q (vec a η), q (vec 0 (-η)), r.meanOn (r t), t, off _ _, off _ _, by simp [q, 𝒞.mean_q], by simp [q, 𝒞.mean_q], ?_, ?_, ?_,
    fun V => tangent V t, fun V => ?_⟩, fun k => ?_⟩
  · rw [norm_move, norm_q, Fintype.sum_sum_type]; exact add_le_add (by simpa using n.le) hη.le
  · rw [norm_move, norm_q, Fintype.sum_sum_type, ← hη]; simp
  · exact (r.abs_meanOn_le _).trans ((mul_le_of_le_one_left (by positivity) (by nlinarith)).trans (Real.sqrt_le_one.2 (rk_le_one _)))
  · rw [shift_apply, sub_neg_eq_add] at thin
    linarith [tangent V (t + ε), meanOn_le_step r (r (t + ε)) t, mul_le_mul_of_nonneg_left thin pε.le]
  · simp only [add, q, move_mul, meanOn_move]; exact h fun x => .addLeft (k x)

end GaussianFoundations.Theta.Marks
