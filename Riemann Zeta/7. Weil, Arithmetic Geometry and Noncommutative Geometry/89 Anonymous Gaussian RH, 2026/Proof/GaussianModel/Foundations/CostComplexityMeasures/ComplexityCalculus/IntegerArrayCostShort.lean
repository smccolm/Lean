-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.ProductFormula

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

variable {K A B A' B' : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ} {τ ρ ρ' x : ℝ}
  [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] {Z : Arr A B A' B' ℤ}

variable (K) in
/-- `Z.map Int.cast`, as used in `Cost.HasComplexityLe.shot`, `Cost.HasComplexityLe.rough`. -/
abbrev intCastMatrix₃ (Z : Arr A B A' B' ℤ) : Arr A B A' B' (Pol K) := Z.map Int.cast

/-- Construction for integer array cost short used in `Cost.HasComplexityLe.isBuiltFromBoundedLadders_of_hasComplexityLe`. -/
def Base.plain : Base := ⟨⊤, 1, 0, by simp, by simp, by simp⟩

lemma HasComplexityLe.shot (hQ : Q.U.NeBot) (h : HasComplexityLe Q (Cost.zero K) 1 ρ ρ' (fun _ => x) fun _ => intCastMatrix₃ K Z) :
    ∃ C' : ℝ, ∀ C : ℝ, ∀ δ > (0 : ℝ), ∃ n, ∀ᶠ k : ℕ in atTop,
      Shot ρ ρ' (exp (C' * (Q.Λ n * k))) (exp (C * (Q.Λ n * k))) (δ * k) (x * k) (power k Z) := by
  have m (A : Type) := Moderate.pi Q.std Q.std.k fun _ => A
  obtain ⟨E, c, h⟩ := Eventually.exists (h Q.std Q.std.k inferInstance).each_zero
  obtain ⟨C', c1, c2⟩ := ((Poly.exp (S := Q.std) c).ev.and (Q.std.poly_auxiliarySize E).ev).exists
  refine ⟨C', fun C δ hδ => ?_⟩
  obtain ⟨n, h⟩ := (eventually_curry_iff.1 ((h C δ hδ).and (c1.and c2))).exists
  refine ⟨n, h.mono fun k ⟨h, c1, c2⟩ => ?_⟩
  obtain ⟨F, h1, h2, h3⟩ := h 0
  refine ⟨Q.std.sp E (n, k), Nat.succ_pos _, c2, F, ?_, h2,
    fun f hf => (h3 f hf).mono c1 (by simp [Base.std])⟩
  suffices Near (exp (C * Q.std.sz (n, k))) F (spare _ (power (Q.std.k (n, k)) Z)) from this
  intro ℓ a b
  have := h1 ℓ a b
  beta_reduce at this
  rw [show power _ (intCastMatrix₃ K Z) = intCastMatrix₃ K (power _ Z) from Matrix.ext (by simp [power]), spare_map] at this
  exact Int.cast_injective (α := K) (by simpa [pair, AddMonoidAlgebra.intCast_def] using this)

lemma HasComplexityLe.rough (hQ : Q.U.NeBot) (h : HasComplexityLe Q (Cost.zero K) 1 ρ ρ' (fun _ => x) fun _ => intCastMatrix₃ K Z) :
    Rough ρ ρ' x Z :=
  let ⟨C', h⟩ := h.shot hQ
  ⟨C', fun C δ hδ => let ⟨n, h⟩ := h C δ hδ; ⟨_, Q.one_le n, h⟩⟩

lemma HasComplexityLe.isBuiltFromBoundedLadders_of_hasComplexityLe (h : HasComplexityLe .plain (Cost.zero K) 1 ρ ρ' (fun _ => x) fun _ => intCastMatrix₃ K Z) :
    IsBuiltFromBoundedLadders ρ ρ' x Z := by
  simpa only [Base.plain, Pi.one_apply, one_mul, exists_const, IsBuiltFromBoundedLadders] using h.shot (inferInstanceAs (NeBot ⊤))

variable [Nonempty A'] [Nonempty B'] [Nonempty B]

variable (ρ ρ' Z) in
lemma exists_net_power : ∃ c : ℝ, ∀ k : ℕ, Net 1 ρ ρ' (exp (c * k)) (c * k) (power k Z) := by
  classical
  obtain ⟨b, hb⟩ := Finite.exists_le fun p : _ × _ => |(Z p.1 p.2 : ℝ)|
  obtain ⟨b, x, h⟩ : ∃ b x, Net 1 ρ ρ' b x Z := ⟨_, _, .ladder_of_rung (b := max b 1)
    (.intro (J := B' × B) (fun g i j => Z (i, g.1) (j, g.2)) (fun g i j => if g = (i, j) then 1 else 0)
      rfl (fun _ _ _ => le_max_of_le_left (hb (_, _))) (by intros; split_ifs <;> simp) (by simp))
    (by simp) Fintype.card_pos⟩
  have h := h.mono (b' := exp (max b x)) (by linarith [Real.add_one_le_exp (max b x), le_max_left b x])
    (le_max_right b x)
  refine ⟨max b x, fun k => ?_⟩
  induction k with
  | zero =>
    convert (Net.one (τ := 1) (ρ := ρ) (ρ' := ρ') (A := Unit) (B := Unit)).sum_pull (J := Unit)
      ⊤ ⊤ 0 0 0 0 using 1 <;> simp [power, pull]
  | succ k ih =>
    let f {A : Type} (_ : Unit) (a : Fin (k + 1) → A) := (a 0, fun t : Fin k => a t.succ)
    convert (h.tens ih).sum_pull ⊤ ⊤ f f f f using 1 <;>
      simp [power, pull, tens, f, Fin.prod_univ_succ, mul_add, add_comm, Real.exp_add]

lemma IsBuiltFromBoundedLadders.uniform (h : IsBuiltFromBoundedLadders ρ ρ' x Z) : ∃ C' : ℝ, ∀ (c : ℕ) (C : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ j ≤ c * k, Shot ρ ρ' (exp (C' * j)) (exp (C * k)) (δ * k) (x * j) (power j Z) := by
  obtain ⟨c₀, h0⟩ := exists_net_power ρ ρ' Z
  obtain ⟨C', h⟩ := h
  refine ⟨max |c₀| C', fun c C δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := exists_lt_nsmul hδ (c₀ - x)
  obtain ⟨j₀, h⟩ := eventually_atTop.1 (h (|C| * m) (δ / (c + 1)) (by positivity))
  filter_upwards [eventually_ge_atTop (m * j₀)] with k hk j hj
  by_cases hs : m * j ≤ k
  · refine ⟨1, one_pos, by simp; positivity, {spare 1 (power j Z)}, fun ℓ _ h => h _ (by simp),
      by simp; positivity, fun f hf => ?_⟩
    rw [Finset.mem_singleton.1 hf]
    refine ((h0 j).tens .one).mono (by simp; gcongr; simp [le_abs_self]) ?_
    have : (m * j : ℝ) ≤ k := by exact_mod_cast hs
    simp at hm ⊢; nlinarith [j.cast_nonneg (α := ℝ)]
  obtain ⟨n, h1, h2, F, h3, h4, h5⟩ := h j (by nlinarith)
  have a1 : exp (C' * j) ≤ exp (max |c₀| C' * j) := by gcongr; simp
  have a2 : δ / (c + 1) * j ≤ δ * k := calc
    _ ≤ δ / (c + 1) * ((c + 1) * k) := by gcongr; norm_cast; nlinarith
    _ = _ := by field_simp
  refine ⟨n, h1, h2.trans a1, F, h3.mono ?_, h4.trans (by gcongr 1),
    fun f hf => (h5 f hf).mono a1 (by linarith)⟩
  rw [mul_assoc]; gcongr; exacts [le_abs_self _, by norm_cast; omega]

omit [CharZero K] in
lemma IsBuiltFromBoundedLadders.le (h : IsBuiltFromBoundedLadders (ρ / τ) (ρ' / τ) x Z) (hτ : τ ∈ Set.Ioc 0 1) :
    HasComplexityLe Q v τ ρ ρ' (fun _ => τ * x) fun _ => intCastMatrix₃ K Z := by
  intro Ω S j hj
  obtain ⟨C', h⟩ := h.uniform
  obtain ⟨c, hc⟩ := hj.out
  obtain ⟨τ0, τ1⟩ := hτ
  have m (A : Type) := Moderate.pi S j fun _ => A
  have pe (a : ℝ) : Poly S fun ω => exp (a * j ω) := (m (Fin ⌈exp a⌉₊)).out.mono (.of_forall fun ω => by
    rw [mul_comm, Real.exp_nat_mul]; simp; gcongr; exact Nat.le_ceil _)
  obtain ⟨c₀, h0⟩ := exists_net_power 0 0 Z
  filter_upwards [(pe C').ev] with E hE
  obtain ⟨a, a1, a2⟩ := (((pe c₀).pow 7).ev.and (S.poly fun ω =>
    (((Fin (j ω) → A') × Fin (S.sp E ω)) × (Fin (j ω) → B') × Fin (S.sp E ω)) ×
    (((Fin (j ω) → A) × Fin (S.sp E ω)) × (Fin (j ω) → B) × Fin (S.sp E ω)) × Unit).ev).exists
  have p2 := (Poly.const 2).mul (S.poly_auxiliarySize E)
  refine ⟨_, (pe C').mul (p2.mul p2), fun C δ hδ => ?_⟩
  have h3 : 0 < δ / 3 := by positivity
  filter_upwards [S.ev (.of_forall fun n => h c ((C + a) * Q.Λ n) _ h3), hc, hE, a1, a2, S.slight a h3,
    S.large (fun _ => 2 * |τ| * log 2) h3] with ω h hc hE a1 a2 s1 s2
  obtain ⟨n, n0, n1, F, F1, F2, F3⟩ := h _ hc
  have : NeZero n := ⟨n0.ne'⟩
  have k0 : 0 ≤ δ / 3 * S.k ω := by positivity
  rw [mul_assoc, add_mul] at F1
  have := HasBoundedExpansion.of_near (v := v) (c := a * S.sz ω) (𝒩 := fun y => Net τ ρ ρ' (exp (C' * j ω))
    (τ * (x * j ω + 2 * log n) + 2 * (δ / 3 * S.k ω) + y)) F1
    (spare_ind (fun z : ℤ => |(z : ℝ)| ≤ _) (by simp; positivity) ((h0 _).bdd.mono a1))
    (Q.nonneg (S.n ω)) k0 F2 fun f hf => ((F3 f hf).scale τ0.le (by simp) (by field_simp; rfl)
      (by field_simp; rfl)).mono le_rfl (by nlinarith)
  rw [← spare_map, ← show power _ (intCastMatrix₃ K Z) = (power _ Z).map Int.cast from
    Matrix.ext (by simp [power])] at this
  have hn : card (Fin n) ≤ S.sp E ω := by simpa using Scale.le_sp_of_le_exp (n1.trans hE)
  exact (this.enlarge (Q.nonneg _) hn hn a2).mono le_rfl (by linarith) fun _ _ h =>
    h.mono le_rfl (by simp only [Fintype.card_fin]; linarith)

end GaussianFoundations.Cost
