-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.Code

noncomputable section
namespace GaussianFoundations.Orbits
open Filter Topology Finset
variable {Z : Flow} {Γ : Type*} {τ : Γ → Z} {f : Z → ℝ} {m : ℝ}

theorem tendsto_exp : Tendsto Z.exp (comap Z.pos atTop) atTop := Real.tendsto_exp_atTop.comp tendsto_comap

theorem tendsto_mul (a : Z) : Tendsto (a * ·) (comap Z.pos atTop) (comap Z.pos atTop) :=
  tendsto_comap_iff.2 <| by simpa [Function.comp_def] using tendsto_atTop_add_const_left _ (Z.pos a) tendsto_comap

theorem tendsto_real : Tendsto Z.real atTop (comap Z.pos atTop) := tendsto_comap_iff.2 <| tendsto_id.congr (by simp)

variable (τ f m) in
/-- Conditions for weil inequality with fields including `pos`, `continuous`, `compact`, `nonneg`. See `Orbits.Crossings.sum_le`. -/
structure Crossings : Prop where
  pos (γ) : 0 < Z.pos (τ γ)
  continuous : Continuous f
  compact : HasCompactSupport f
  nonneg (u) : 0 ≤ f u
  one : 0 < f 1
  le : ∃ C ≥ 0, ∀ᶠ z in comap Z.pos atTop, ∀ (s : Finset Γ) (k : Γ → ℕ), (∀ γ ∈ s, f (τ γ ^ k γ * z⁻¹) ≠ 0) →
    ∑ γ ∈ s, Z.pos (τ γ) * (f (τ γ ^ k γ * z⁻¹) - C / √(Z.exp z)) ≤ m * Z.exp z + C * √(Z.exp z)

variable (τ) in
/-- Predicate for weil inequality used in `Orbits.Crossings.hasOrbitSumBound_of_isCompact`. -/
def HasOrbitSumBound (K : Set Z) : Prop := ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ s : Finset Γ, (∀ γ ∈ s, ∃ k : ℕ, τ γ ^ k * z⁻¹ ∈ K) →
  ∑ γ ∈ s, Z.pos (τ γ) ≤ C * Z.exp z

theorem sum_le_split {s : Finset Γ} {g : Γ → ℝ} {a b : ℝ} (P : Γ → Prop)
    (h : ∀ t ⊆ s, (∀ γ ∈ t, P γ) → ∑ γ ∈ t, g γ ≤ a) (k : ∀ t ⊆ s, (∀ γ ∈ t, ¬P γ) → ∑ γ ∈ t, g γ ≤ b) : ∑ γ ∈ s, g γ ≤ a + b := by
  classical
  rw [← sum_filter_add_sum_filter_not s P]
  exact add_le_add (h _ (filter_subset ..) (by simp)) (k _ (filter_subset ..) (by simp))

theorem sum_windows {ℓ : Γ → ℝ} {S : Set Γ} {a : ℝ} (ha : 0 < a) (low : ∀ L, ∃ C, ∀ s : Finset Γ, (∀ γ ∈ s, ℓ γ ≤ L) → ∑ γ ∈ s, ℓ γ ≤ C)
    (h : ∃ C, ∀ᶠ t in atTop, ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ∈ Set.Icc t (t + 1)) → ∑ γ ∈ s, ℓ γ ≤ C * Real.exp (a * t)) :
    ∃ C ≥ 0, ∀ L ≥ 0, ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ≤ L) → ∑ γ ∈ s, ℓ γ ≤ C * Real.exp (a * L) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨t, h⟩ := eventually_atTop.1 h
  obtain ⟨B, low⟩ := low (max 0 (t + 1))
  have e : 0 < Real.exp a - 1 := by simpa
  obtain ⟨D, D₀, BD, CD⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop B).and (eventually_ge_atTop (C / (Real.exp a - 1))))).exists
  rw [div_le_iff₀ e] at CD
  have small (n : ℕ) : B ≤ D * Real.exp (a * n) := BD.trans (le_mul_of_one_le_right D₀ (Real.one_le_exp (by positivity)))
  have key (n : ℕ) : ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ≤ n) → ∑ γ ∈ s, ℓ γ ≤ D * Real.exp (a * n) := by
    induction n with
    | zero => exact fun s _ l => (low s fun γ m => (l γ m).trans (by simp)).trans (small _)
    | succ n ih =>
      intro s hs l
      push_cast at l
      obtain c | c := le_total (n : ℝ) t
      · exact (low s fun γ m => le_max_of_le_right (by linarith [l γ m])).trans (small _)
      refine (sum_le_split (ℓ · ≤ n) (fun u hu => ih u fun _ m => hs (hu m)) fun u hu k =>
        h n c u (fun _ m => hs (hu m)) fun γ m => ⟨le_of_not_ge (k γ m), l γ (hu m)⟩).trans ?_
      push_cast; rw [mul_add, mul_one, Real.exp_add]; nlinarith [Real.exp_pos (a * n)]
  refine ⟨D * Real.exp a, by positivity, fun L L₀ s hs l => (key ⌈L⌉₊ s hs fun γ m => (l γ m).trans (Nat.le_ceil _)).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]; gcongr; nlinarith [Nat.ceil_lt_add_one L₀]

theorem card_of_sum {ℓ : Γ → ℝ} {S : Set Γ} {a : ℝ} (ha : 0 < a)
    (h : ∃ C ≥ 0, ∀ L ≥ 0, ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ≤ L) → ∑ γ ∈ s, ℓ γ ≤ C * Real.exp (a * L)) :
    ∃ C, ∀ L ≥ 0, ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ∈ Set.Icc 1 L) → #s * L ≤ C * Real.exp (a * L) := by
  obtain ⟨C, C₀, h⟩ := h
  refine ⟨2 / a * C + 2 * C, fun L L₀ s hs l => ?_⟩
  rw [← nsmul_eq_mul, ← sum_const, add_mul]
  refine sum_le_split (ℓ · ≤ L / 2) (fun t ht k => ?_) fun t ht k => ?_
  · have : L ≤ 2 / a * Real.exp (a * (L / 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith [Real.add_one_le_exp (a * (L / 2))]
    calc ∑ _ ∈ t, L ≤ L * ∑ γ ∈ t, ℓ γ := by rw [mul_sum]; exact sum_le_sum fun γ m => le_mul_of_one_le_right L₀ (l γ (ht m)).1
      _ ≤ L * (C * Real.exp (a * (L / 2))) := by gcongr; exact h _ (by linarith) t (fun _ m => hs (ht m)) k
      _ ≤ 2 / a * Real.exp (a * (L / 2)) * (C * Real.exp (a * (L / 2))) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
  · calc ∑ _ ∈ t, L ≤ 2 * ∑ γ ∈ t, ℓ γ := by rw [mul_sum]; exact sum_le_sum fun γ m => by linarith [not_le.1 (k γ m)]
      _ ≤ _ := by linarith [h L L₀ t (fun _ m => hs (ht m)) fun γ m => (l γ (ht m)).2]

/-- Predicate for weil inequality used in `Orbits.Sparse.mono`, `Orbits.Sparse.union`. -/
def Sparse (ℓ : Γ → ℝ) (S : Set Γ) : Prop :=
  ∃ C, ∀ L ≥ 0, ∀ s : Finset Γ, ↑s ⊆ S → (∀ γ ∈ s, ℓ γ ≤ L) → #s * L ≤ C * Real.exp (L / 2)

theorem Sparse.union {ℓ : Γ → ℝ} {S T : Set Γ} : Sparse ℓ S → Sparse ℓ T → Sparse ℓ (S ∪ T) := fun ⟨C, h⟩ ⟨D, k⟩ =>
  ⟨C + D, fun L L₀ s hs l => by
    rw [← nsmul_eq_mul, ← sum_const, add_mul]
    exact sum_le_split (· ∈ S) (fun t ht m => by simpa using h L L₀ t m fun γ m => l γ (ht m))
      fun t ht n => by simpa using k L L₀ t (fun γ m => (hs (ht m)).resolve_left (n γ m)) fun γ m => l γ (ht m)⟩

theorem Sparse.mono {ℓ : Γ → ℝ} {S T : Set Γ} (h : Sparse ℓ T) (l : S ⊆ T) : Sparse ℓ S :=
  h.imp fun _ h L L₀ s hs => h L L₀ s (hs.trans l)

theorem Sparse.of_finite {ℓ : Γ → ℝ} {S : Set Γ} (h : S.Finite) : Sparse ℓ S :=
  ⟨#h.toFinset * 2, fun L L₀ s hs _ => by
    rw [mul_assoc]; gcongr
    · simpa
    · linarith [Real.add_one_le_exp (L / 2)]⟩

theorem Sparse.sum_le {S : Set Γ} (h : Sparse (Z.pos <| τ ·) S) (c : Continuous f) (k : HasCompactSupport f) (n : ∀ u, 0 ≤ f u) :
    ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ s : Finset Γ, ↑s ⊆ S → ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ * z⁻¹) ≤ C * √(Z.exp z) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨b, hb⟩ := k.bddAbove_image Z.continuous_pos.continuousOn
  obtain ⟨u, hu⟩ := c.exists_forall_ge_of_hasCompactSupport k
  refine ⟨C * Real.exp (b / 2) * f u, (tendsto_comap.eventually_ge_atTop (-b)).mono fun z hz s hs => ?_⟩
  refine (sum_le_split (fun γ => f (τ γ * z⁻¹) = 0) (fun t _ e => sum_nonpos fun γ m => by simp [e γ m]) fun t ht e => ?_).trans_eq (zero_add _)
  have l γ (m : γ ∈ t) : Z.pos (τ γ) ≤ b + Z.pos z := by simpa using hb ⟨_, subset_tsupport _ (e γ m), rfl⟩
  calc _ ≤ ∑ _ ∈ t, (b + Z.pos z) * f u := sum_le_sum fun γ m => mul_le_mul (l γ m) (hu _) (n _) (by linarith)
    _ = #t * (b + Z.pos z) * f u := by simp [mul_assoc]
    _ ≤ C * Real.exp ((b + Z.pos z) / 2) * f u := mul_le_mul_of_nonneg_right (h _ (by linarith) t (fun _ m => hs (ht m)) l) (n u)
    _ = _ := by rw [add_div, Real.exp_add, Flow.exp, ← Real.exp_half]; ring

namespace Crossings
variable (h : Crossings τ f m)
include h

theorem hasOrbitSumBound_of_isCompact {K : Set Z} (c : IsCompact K) : HasOrbitSumBound τ K := by
  refine c.induction_on ⟨0, .of_forall fun z s e => by simpa using sum_nonpos fun γ m => by simpa using e γ m⟩
    (fun K K' l ⟨C, h⟩ => ⟨C, h.mono fun z h s e => h s fun γ m => (e γ m).imp fun _ m => l m⟩)
    (fun K K' ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, ?_⟩) fun a _ => ?_
  · filter_upwards [h, k] with z h k s e
    rw [add_mul]
    exact sum_le_split _ (fun t _ => h t) fun t ht n => k t fun γ m => (e γ (ht m)).imp fun j o => o.resolve_left fun i => n γ m ⟨j, i⟩
  obtain ⟨C, C₀, le⟩ := h.le
  have one := h.one
  refine ⟨{u | f 1 / 2 < f (u * a⁻¹)}, mem_nhdsWithin_of_mem_nhds <|
    (isOpen_lt continuous_const (h.continuous.comp (by fun_prop))).mem_nhds (by simpa), (m + C) * Z.exp a / (f 1 / 4), ?_⟩
  have small := ((Real.tendsto_sqrt_atTop.comp (tendsto_exp (Z := Z))).const_div_atTop C).eventually_le_const (u := f 1 / 4) (by positivity)
  filter_upwards [(tendsto_mul a).eventually (le.and (small.and (tendsto_exp.eventually_ge_atTop 1)))] with z ⟨le, small, big⟩ s e
  choose! k e using e
  replace e γ (m : γ ∈ s) : f 1 / 2 < f (τ γ ^ k γ * (a * z)⁻¹) := by simpa [mul_assoc] using e γ m
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_mul, mul_assoc, ← Z.exp_mul, add_mul]
  refine le_trans (sum_le_sum fun γ m => mul_le_mul_of_nonneg_left ?_ (h.pos γ).le)
    ((le s k fun γ m => by linarith [e γ m]).trans ?_)
  · dsimp at small; linarith [e γ m]
  · gcongr; exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem sum_pow_le : ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ (s : Finset Γ) (k : Γ → ℕ),
    ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ ^ k γ * z⁻¹) ≤ m * Z.exp z + C * √(Z.exp z) := by
  obtain ⟨C, C₀, le⟩ := h.le
  obtain ⟨D, few⟩ := h.hasOrbitSumBound_of_isCompact h.compact
  refine ⟨C + D * C, ?_⟩
  filter_upwards [le, few] with z le few s k
  refine (sum_le_split (fun γ => f (τ γ ^ k γ * z⁻¹) = 0) (fun t _ e => sum_nonpos fun γ m => by simp [e γ m]) fun t _ e => ?_).trans_eq (zero_add _)
  have a := le t k e
  have b := mul_le_mul_of_nonneg_right (few t fun γ m => ⟨_, subset_tsupport _ (e γ m)⟩) (a := C / √(Z.exp z)) (by positivity)
  have : D * Z.exp z * (C / √(Z.exp z)) = D * C * (Z.exp z / √(Z.exp z)) := by ring
  rw [Real.div_sqrt] at this
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at a
  linarith

theorem sum_le : ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ s : Finset Γ, ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ * z⁻¹) ≤ m * Z.exp z + C * √(Z.exp z) :=
  h.sum_pow_le.imp fun _ h => h.mono fun _ h s => by simpa using h s 1

theorem sum_short (L : ℝ) : ∃ C, ∀ s : Finset Γ, (∀ γ ∈ s, Z.pos (τ γ) ≤ L) → ∑ γ ∈ s, Z.pos (τ γ) ≤ C := by
  obtain ⟨C, few⟩ := h.hasOrbitSumBound_of_isCompact (Z.isCompact_setOf_pos_mem_Icc 0 L)
  obtain ⟨z, few, z₀⟩ := (tendsto_real.eventually (few.and (tendsto_comap.eventually_ge_atTop 0))).exists
  refine ⟨_, fun s l => few s fun γ m => ⟨⌈z / Z.pos (τ γ)⌉₊, ?_⟩⟩
  have p := h.pos γ
  rw [Z.pos_real] at z₀
  have a := (div_le_iff₀ p).1 (Nat.le_ceil (z / Z.pos (τ γ)))
  have b := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg z₀ p.le)) p
  rw [add_mul, div_mul_cancel₀ _ p.ne'] at b
  constructor <;> simp only [Z.pos_mul, Z.pos_pow, Z.pos_inv, Z.pos_real] <;> linarith [l γ m]

theorem card_le : ∃ C, ∀ L ≥ 0, ∀ s : Finset Γ, (∀ γ ∈ s, Z.pos (τ γ) ∈ Set.Icc 1 L) → #s * L ≤ C * Real.exp L := by
  obtain ⟨C, few⟩ := h.hasOrbitSumBound_of_isCompact (Z.isCompact_setOf_pos_mem_Icc 0 1)
  simpa using card_of_sum (S := .univ) one_pos <| sum_windows one_pos h.sum_short ⟨C, (tendsto_real.eventually few).mono fun t h s _ l => by
    simpa using h s fun γ m => ⟨1, by simpa [add_comm 1 t] using l γ m⟩⟩

end Crossings

variable {π : Primes Z}

theorem eq_of_powers (i : π.Independent) {p q : π.P} {z : Z} {k l : ℕ} (a : π.cls p = z ^ k) (b : π.cls q = z ^ l) : p = q :=
  i p q l k (Nat.pos_of_ne_zero fun e => by simpa [b, e] using π.pos_pos q) (by rw [a, b, pow_right_comm])

namespace Crossings
variable (h : Crossings τ f m) (i : π.Independent) (on : ∀ᶠ p in cofinite, ∃ γ, 1 < Z.pos (τ γ) ∧ ∃ k : ℕ, π.cls p = τ γ ^ k)
include h i on

theorem sparse : Sparse (Z.pos <| π.cls ·) {p | ¬∃ γ, 1 < Z.pos (τ γ) ∧ τ γ = π.cls p} := by
  classical
  obtain ⟨C, le⟩ := h.card_le
  refine ((Sparse.of_finite on).union (T := {p | ∃ γ, 1 < Z.pos (τ γ) ∧ ∃ k ≥ 2, π.cls p = τ γ ^ k}) ⟨2 * C, fun L L₀ s hs l => ?_⟩).mono fun p n => ?_
  · choose γ one k two e using fun p : s => hs p.2
    have inj : γ.Injective := fun p q a => Subtype.ext (eq_of_powers i (e p) (a ▸ e q))
    have := le (L / 2) (by linarith) (univ.map ⟨γ, inj⟩) <| forall_mem_map.2 fun p _ => by
      have a := l p p.2
      have : (2 : ℝ) ≤ k p := mod_cast two p
      simp only [e, Z.pos_pow] at a
      exact ⟨(one p).le, by dsimp; nlinarith [one p]⟩
    simp only [card_map, card_univ, Fintype.card_coe] at this
    linarith
  · refine or_iff_not_imp_left.2 fun m => ?_
    obtain ⟨γ, one, k, e⟩ := not_not.1 m
    refine ⟨γ, one, k, ?_, e⟩
    obtain _ | _ | k := k
    · simpa [e] using π.pos_pos p
    · exact (n ⟨γ, one, by simp [e]⟩).elim
    · omega

theorem primes_le : ∃ C, ∀ᶠ z in comap Z.pos atTop, ∑' p, Z.pos (π.cls p) * f (π.cls p * z⁻¹) ≤ m * Z.exp z + C * √(Z.exp z) := by
  obtain ⟨C, a⟩ := h.sum_le
  obtain ⟨D, b⟩ := (h.sparse i on).sum_le h.continuous h.compact h.nonneg
  refine ⟨C + D, ?_⟩
  filter_upwards [a, b] with z a b
  rw [add_mul, ← add_assoc]
  refine Real.tsum_le_of_sum_le (fun p => mul_nonneg (π.pos_pos p).le (h.nonneg _)) fun s => sum_le_split _ (fun t _ e => ?_) fun t _ => b t
  choose γ _ e using fun p : t => e p p.2
  have inj : γ.Injective := fun p q a => Subtype.ext (i p q 1 1 one_pos (by rw [← e, a, e]))
  have := a (univ.map ⟨γ, inj⟩)
  rw [← sum_coe_sort]
  simpa [e] using this

end Crossings
end GaussianFoundations.Orbits
