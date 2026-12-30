-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Topology Set

section Gauge
variable {M : Type*} [AddCommMonoid M]

/-- Conditions for convex duality with fields `add`, `smul`, `rule`. See `Cube.CubeVolumes.Below.deriv`. -/
structure Below (c₀ c : M → ℝ) : Prop where
  add (a b) : c (a + b) ≤ c a + c b
  smul (n : ℕ) (a) : c (n • a) = n * c a
  rule (a b t) : (∀ z, c₀ (a + z) ≤ c₀ (b + z) + t) → c a ≤ c b + t

theorem Below.deriv {c₀ c : M → ℝ} (h : Below c₀ c) (h0 : ∀ a z, c₀ z ≤ c₀ (a + z)) (m : M) :
    ∃ c', Below c₀ c' ∧ (∀ a, c' (a + m) = c' a + c m) ∧
      ∀ b t, (∀ a, c (a + b) = c a + t) → ∀ a, c' (a + b) = c' a + t := by
  have ex (a) : ∃ x, Tendsto (fun n : ℕ => c (a + n • m) - n * c m) atTop (𝓝 x) := by
    refine ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => ?_) ⟨0, ?_⟩⟩
    · have := h.add (a + n • m) m
      rw [succ_nsmul, ← add_assoc]; push_cast; linarith
    · rintro _ ⟨n, rfl⟩
      have := h.rule (n • m) (a + n • m) 0 fun z => by simpa [add_assoc] using h0 a (n • m + z)
      rw [h.smul] at this; dsimp; linarith
  choose c' hc using ex
  refine ⟨c', ⟨fun a b => ?_, fun k a => ?_, fun a b t ht => ?_⟩, fun a => ?_, fun b t ht a => ?_⟩
  · refine le_of_tendsto_of_tendsto' ((hc _).comp (tendsto_id.atTop_add_atTop tendsto_id))
      ((hc a).add (hc b)) fun n => ?_
    have := h.add (a + n • m) (b + n • m)
    simp only [Function.comp, id, add_nsmul, Nat.cast_add]
    rw [add_add_add_comm]; linarith
  · rcases k.eq_zero_or_pos with rfl | hk
    · have := hc 0
      simpa [h.smul, eq_comm] using this
    refine tendsto_nhds_unique ((hc _).comp (tendsto_id.const_mul_atTop' hk))
      (((hc a).const_mul (k : ℝ)).congr fun n => ?_)
    simp only [Function.comp, id, mul_smul, ← smul_add, h.smul, Nat.cast_mul]; ring
  · refine le_of_tendsto_of_tendsto' (hc a) ((hc b).add_const t) fun n => ?_
    have := h.rule (a + n • m) (b + n • m) t fun z => by simpa [add_assoc] using ht (n • m + z)
    linarith
  · refine tendsto_nhds_unique (hc _)
      ((((hc a).comp (tendsto_add_atTop_nat 1)).add_const (c m)).congr fun n => ?_)
    simp only [Function.comp, succ_nsmul', add_assoc]; push_cast; ring
  · refine tendsto_nhds_unique (hc _) (((hc a).add_const t).congr fun n => ?_)
    rw [add_right_comm a, ht]; ring

theorem exists_additive (c : M → ℝ) (hadd : ∀ a b, c (a + b) ≤ c a + c b)
    (hsmul : ∀ (n : ℕ) a, c (n • a) = n * c a) (h0 : ∀ a z, c z ≤ c (a + z)) (m : M) :
    ∃ r : M →+ ℝ, r m = c m ∧ ∀ a b t, (∀ z, c (a + z) ≤ c (b + z) + t) → r a ≤ r b + t := by
  classical
  have z {r} (h : Below c r) : r 0 = 0 := by simpa using h.smul 0 0
  have fin (S : Finset M) : ∃ r, Below c r ∧ (∀ a, r (a + m) = r a + c m) ∧
      ∀ b ∈ S, ∃ t, ∀ a, r (a + b) = r a + t := by
    induction S using Finset.induction with
    | empty =>
      obtain ⟨r, h, e, -⟩ := Below.deriv ⟨hadd, hsmul, fun a b t h => by simpa using h 0⟩ h0 m
      exact ⟨r, h, e, by simp⟩
    | insert b S _ ih =>
      obtain ⟨r, h, e, l⟩ := ih
      obtain ⟨r', h', e', l'⟩ := h.deriv h0 b
      exact ⟨r', h', l' _ _ e, (Finset.forall_mem_insert ..).2
        ⟨⟨_, e'⟩, fun b hb => (l b hb).imp fun t => l' b t⟩⟩
  choose r h e l using fin
  let U : Ultrafilter (Finset M) := .of atTop
  have ex (a) : ∃ x, Tendsto (r · a) U (𝓝 x) := by
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := 0) (b := c a)).ultrafilter_le_nhds' (U.map (r · a))
      (Ultrafilter.mem_map.2 <| univ_mem' fun S => ⟨by simpa [z (h S)] using (h S).rule 0 a 0 (by simpa using h0 a),
        by simpa [z (h S)] using (h S).rule a 0 (c a) fun y => by simpa [add_comm] using hadd a y⟩)
    exact ⟨x, hx⟩
  choose R hR using ex
  refine ⟨.mk' R fun a b => ?_, ?_, fun a b t ht =>
    le_of_tendsto_of_tendsto' (hR a) ((hR b).add_const t) fun S => (h S).rule a b t ht⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hR _) ((hR a).add (hR b)) ?_
    filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop {b})] with S hS
    obtain ⟨t, ht⟩ := l S b (by simpa using hS)
    have : r S b = t := by simpa [z (h S)] using ht 0
    rw [ht, this]
  · exact tendsto_nhds_unique (hR m) (tendsto_const_nhds.congr fun S => by
      simpa [z (h S)] using (e S 0).symm)

end Gauge

section Minimax
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

theorem minimax {V : Set E} (hV : IsCompact V) (hc : Convex ℝ V) (hne : V.Nonempty) {I : Type*}
    (f : I → E → ℝ) (hf : ∀ i, Continuous (f i))
    (ha : ∀ i x y (t : ℝ), f i ((1 - t) • x + t • y) = (1 - t) * f i x + t * f i y)
    (hadd : ∀ i j, ∃ k, ∀ x ∈ V, f k x = f i x + f j x) (h : ∀ i, ∃ x ∈ V, 0 ≤ f i x) :
    ∃ x ∈ V, ∀ i, 0 ≤ f i x := by
  let N : AddSubmonoid (E → ℝ) :=
    { carrier := {g | g = 0 ∨ ∃ k, ∀ x ∈ V, f k x = g x}
      zero_mem' := .inl rfl
      add_mem' := by
        rintro g g' (rfl | ⟨i, hi⟩) hg'
        · simpa using hg'
        rcases hg' with rfl | ⟨j, hj⟩
        · exact .inr ⟨i, by simpa using hi⟩
        exact .inr ((hadd i j).imp fun k hk x hx => by simp [hk, hi, hj, hx]) }
  have real (S : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) : ∃ x ∈ V, 0 ≤ ∑ i ∈ S, w i * f i x := by
    have (t : ℝ) : ∃ x ∈ V, 0 ≤ (∑ i ∈ S, ⌊w i * t⌋₊ • f i) x := by
      rcases N.sum_mem (t := S) fun i _ =>
        N.nsmul_mem (x := f i) (.inr ⟨i, fun _ _ => rfl⟩) ⌊w i * t⌋₊ with e | ⟨k, e⟩
      · rw [e]; exact hne.imp fun x hx => ⟨hx, le_rfl⟩
      · obtain ⟨x, hx, h⟩ := h k
        exact ⟨x, hx, e x hx ▸ h⟩
    choose x hx h0 using this
    let U : Ultrafilter ℝ := .of atTop
    obtain ⟨y, hy, l⟩ := hV.ultrafilter_le_nhds' (U.map x) (Ultrafilter.mem_map.2 (univ_mem' hx))
    refine ⟨y, hy, ge_of_tendsto (tendsto_finsetSum S fun i _ =>
      ((tendsto_nat_floor_mul_div_atTop (hw i)).mono_left (Ultrafilter.of_le _)).mul
        (((hf i).tendsto y).comp l)) ?_⟩
    filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop (0 : ℝ))] with t ht
    simpa [Finset.sum_div, div_mul_eq_mul_div] using div_nonneg (h0 t) ht
  suffices (V ∩ ⋂ i, {x | 0 ≤ f i x}).Nonempty by simpa [Set.Nonempty] using this
  refine hV.inter_iInter_nonempty _ (fun i => isClosed_le continuous_const (hf i)) fun S => ?_
  obtain ⟨x, hx, hm⟩ := hV.exists_isMinOn hne (f := fun x => ∑ i ∈ S, max (-f i x) 0 ^ 2) (by fun_prop)
  obtain ⟨y, hy, h0⟩ := real S (fun i => max (-f i x) 0) fun i => le_max_right _ _
  set Q := ∑ i ∈ S, max (-f i x) 0 ^ 2 with hQ
  have key (t : ℝ) (ht : t ∈ Ioo 0 1) : (2 - t) * Q ≤ t * ∑ i ∈ S, f i y ^ 2 := by
    have h1 : Q ≤ _ := hm (hc hx hy (sub_nonneg.2 ht.2.le) ht.1.le (by ring))
    have h2 : ∑ i ∈ S, max (-f i ((1 - t) • x + t • y)) 0 ^ 2 ≤ ∑ i ∈ S, ((1 - t) ^ 2 *
        max (-f i x) 0 ^ 2 - 2 * (t * (1 - t)) * (max (-f i x) 0 * f i y) + t ^ 2 * f i y ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have : -f i ((1 - t) • x + t • y) ≤ (1 - t) * max (-f i x) 0 - t * f i y := by
        rw [ha]; nlinarith [le_max_left (-f i x) 0, ht.2]
      have := pow_le_pow_left₀ (le_max_right _ 0) (max_le (this.trans (le_abs_self _)) (abs_nonneg _)) 2
      rw [sq_abs] at this; linarith
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hQ] at h2
    have := mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.2 ht.2.le)) h0
    exact le_of_mul_le_mul_left (by beta_reduce at h1; linarith) ht.1
  have : (2 - 0) * Q ≤ 0 * ∑ i ∈ S, f i y ^ 2 :=
    le_on_closure key (by fun_prop) (by fun_prop) (x := 0) (by simp)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (max (-f i x) 0)).1
    (le_antisymm (by linarith : Q ≤ 0) (by positivity))
  exact ⟨x, hx, by simpa using this⟩

end Minimax

theorem eq_of_mean {P : Type*} [Fintype P] {y : P → ℝ} {a : ℝ} (h : ∀ p, y p ≤ a)
    (h' : Fintype.card P * a ≤ ∑ p, y p) (p : P) : y p = a :=
  (Finset.sum_eq_sum_iff_of_le (s := .univ) fun p _ => h p).1
    ((Finset.sum_le_sum fun p _ => h p).antisymm (by simpa using h')) p (Finset.mem_univ p)

theorem exists_extreme {E I : Type*} [TopologicalSpace E] [T2Space E] (P : Type*) [Fintype P]
    {V : Set E} (hV : IsCompact V) (hne : V.Nonempty) (f : I → E → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ x ∈ V, ∀ y : P → E, (∀ p, y p ∈ V) → (∀ i, Fintype.card P * f i x ≤ ∑ p, f i (y p)) →
      ∀ p i, f i (y p) = f i x := by
  let S : Set (Set E) := {F | F.Nonempty ∧ IsCompact F ∧ ∀ x ∈ F, ∀ y : P → E, (∀ p, y p ∈ V) →
    (∀ i, Fintype.card P * f i x ≤ ∑ p, f i (y p)) → ∀ p, y p ∈ F}
  obtain ⟨F, hFV, hF⟩ := zorn_superset_nonempty S (fun c hc ch ⟨F, hF⟩ => by
    have : Nonempty c := ⟨⟨F, hF⟩⟩
    refine ⟨⋂₀ c, ⟨?_, ?_, fun x hx y hy h p G hG => (hc hG).2.2 x (hx G hG) y hy h p⟩,
      fun _ => sInter_subset_of_mem⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun a ha b hb => (ch.total ha hb).elim (fun h => ⟨a, ha, subset_rfl, h⟩) fun h => ⟨b, hb, h, subset_rfl⟩)
        (fun G h => (hc h).1) (fun G h => (hc h).2.1) fun G h => (hc h).2.1.isClosed
    · exact (hc hF).2.1.of_isClosed_subset (isClosed_sInter fun G h => (hc h).2.1.isClosed)
        (sInter_subset_of_mem hF)) V ⟨hne, hV, fun _ _ _ h _ => h⟩
  obtain ⟨⟨x, hx⟩, hc, face⟩ := hF.prop
  have const (i) : ∀ a ∈ F, ∀ b ∈ F, f i a = f i b := by
    obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn ⟨x, hx⟩ (hf i).continuousOn
    have : F ⊆ F ∩ {a | f i a = f i z} := hF.2 ⟨⟨z, hz, rfl⟩,
      hc.inter_right (isClosed_eq (hf i) continuous_const), fun a ha y hy h p =>
        ⟨face a ha.1 y hy h p, eq_of_mean (y := fun p => f i (y p))
          (fun p => hm (face a ha.1 y hy h p)) (ha.2 ▸ h i) p⟩⟩ inter_subset_left
    exact fun a ha b hb => (this ha).2.trans (this hb).2.symm
  exact ⟨x, hFV hx, fun y hy h p i => const i _ (face x hx y hy h p) _ hx⟩

end GaussianFoundations.Cube.CubeVolumes
