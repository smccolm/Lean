-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.Growth.CongruenceBundle
import GaussianModel.Foundations.Sheaves.Slopes.Product

noncomputable section
namespace GaussianFoundations.Probe.Growth
open Finset Lin.Sub Sheaf Filter Topology
variable {L : Lin} {α κ : Type*} [Fintype α]

/-- Construction for image used in `Probe.Growth.mem_tensors`, `Probe.Growth.exc_tensors_sup_le_pow`. -/
def tensors (s : Finset κ) (Y : α → κ → L.Sub Unit) (j : ℕ) : L.Sub Unit := univ.inf fun i => atLeast s (Y i) j

theorem mem_tensors (P : Class L) {s : Finset κ} {Y : α → κ → L.Sub Unit} (h : ∀ i, ∀ k ∈ s, P (Y i k)) (j : ℕ) : P (tensors s Y j) :=
  P.finsetInf fun i _ => P.atLeast (h i)

theorem exists_theta {δ : ℝ} (h : 0 < δ) : ∃ x θ : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 < θ ∧ θ ≤ 1 ∧ ∀ γ ≤ 1, x ^ (-θ) * (γ + x) ≤ γ + δ := by
  obtain ⟨x, x0, l⟩ := exists_between (lt_min one_pos h)
  rw [lt_min_iff] at l
  have c : Continuous fun θ : ℝ => x ^ (-θ) * (1 + x) := ((Real.continuous_const_rpow x0.ne').comp continuous_neg).mul continuous_const
  obtain ⟨θ, θ0, θ1, e⟩ := ((eventually_le_nhds one_pos).and
    ((c.tendsto 0).eventually_le_const (u := 1 + δ) (by simpa using l.2))).exists_gt
  have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos x0 l.1.le (neg_nonpos.2 θ0.le)
  exact ⟨x, θ, x0, l.1.le, θ0, θ1, fun γ h => by nlinarith⟩

theorem exists_eps {θ ρ : ℝ} (hθ : 0 < θ) (h : 0 < ρ) : ∀ᶠ ε in 𝓝 0, 8 * ε ≤ θ ∧ 2 * (8 * ε / θ) ^ (θ / 4) ≤ ρ := by
  have c : Continuous fun ε : ℝ => 2 * (8 * ε / θ) ^ (θ / 4) := by fun_prop (disch := positivity)
  filter_upwards [eventually_le_nhds (show 0 < θ / 8 by positivity),
    (c.tendsto 0).eventually_le_const (u := ρ) (by simpa [hθ.ne'] using h)] with ε a b using ⟨by linarith, b⟩

variable [World L] {S : κ → Set Site} {Y : α → κ → L.Sub Unit}

theorem exc_inf_tensors_le_card_mul_pow (hS : Pairwise fun k l => Disjoint (S k) (S l)) {X : κ → L.Sub Unit} (oX : ∀ k, On (S k) (X k))
    (oY : ∀ i k, On (S k) (Y i k)) (s : Finset κ) {x γ θ : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (hθ : 0 ≤ θ)
    (h : ∀ i, ∀ k ∈ s, exc (X k) (Y i k) ≤ γ) :
    exc (s.inf X) (tensors s Y ⌈θ * #s⌉₊) ≤ Fintype.card α * (x ^ (-θ) * (γ + x)) ^ #s := by
  simpa [tensors] using (excess_finsetInf_le_sum₇ univ ..).trans (sum_le_sum fun i _ => excess_atLeast_le hS oX (oY i) s h0 h1 hθ (h i))

variable [Sheaves L] {F G : L.Sheaf Unit} {P Q : L.Sub Unit} {a b : ℝ}

/-- `Bdl P ∧ Below (F ⊓ sheaf P) F a`, as used in `Probe.Growth.low_bot`, `Probe.Growth.Low.inf`. -/
def Low (F : L.Sheaf Unit) (P : L.Sub Unit) (a : ℝ) : Prop := Bdl P ∧ Below (F ⊓ sheaf P) F a

theorem low_bot (h : 0 ≤ a) : Low F ⊥ a := by simpa [Low] using (below_bot F).mono h
theorem low_step (F : L.Sheaf Unit) (a : ℝ) : Low F (sat (Step ⊥ F a)) a :=
  ⟨isBundle_sat _, (Step_saturated (bot_le (a := F)) a).symm ▸ below_Step bot_le a⟩

theorem Low.inf (h : Low F P a) (h' : Low F Q a) : Low F (P ⊓ Q) a :=
  ⟨Bdl.inf h.1 h'.1, by rw [sheaf_inf h.1 h'.1, inf_inf_distrib_left]; simpa using h.2.inf h'.2 inf_le_left inf_le_left⟩

theorem Low.mul {S : Set Site} (h : Low F P a) (h' : Low G Q b) (hF : Lies S F) (hP : On S P) (hG : Lies Sᶜ G) (hQ : On Sᶜ Q) :
    Low (F * G) (P ⊔ Q) (a + b) := by
  have p := lies_sheaf hP
  have q := lies_sheaf hQ
  have H := Below.quotProduct (Class.inf _ hF p) hF (Class.inf _ hG q) hG inf_le_left inf_le_left h.2 h'.2
  rw [← product_inf_sheaf_sup ⟨S, hF, hG⟩ ⟨S, hF, q⟩ ⟨S, p, hG⟩ ⟨S, hP, hQ⟩ h.1 h'.1] at H
  refine ⟨Bdl.sup h.1 h'.1, H.of_map (.pull (Equiv.punitProd Unit)) inf_le_left (map_le_iff.2 le_rfl) ?_⟩
  rw [Lin.Sub.comap_inf, ← sheaf_comap _ (Bdl.sup (Bdl.left h.1) (Bdl.right h'.1))]
  refine (inf_left_idem (F * G) _).trans ?_
  congr 2
  rw [← Lin.Sub.reindex, reindex_eq_map, Lin.Sub.map_sup, ← reindex_eq_map, ← reindex_eq_map]
  congr 1 <;> ext <;> simp [Unique.forall_iff]

variable (hS : Pairwise fun k l => Disjoint (S k) (S l))
include hS

theorem low_atLeast {F : κ → L.Sheaf Unit} {P : κ → L.Sub Unit} (hF : ∀ k, Lies (S k) (F k)) (hP : ∀ k, On (S k) (P k)) (ha : a ≤ 0)
    (h : ∀ k, Low (F k) (P k) a) (s : Finset κ) (r : ℕ) : Low (∏ k ∈ s, F k) (atLeast s P r) ((#s + 1 - r) * a) := by
  induction s using Finset.cons_induction generalizing r with
  | empty =>
    obtain _ | r := r
    · simp [Low]
    rw [atLeast_empty]; exact low_bot (mul_nonneg_of_nonpos_of_nonpos (by simp) ha)
  | cons k s n ih =>
    obtain _ | r := r
    · simp [Low]
    have l := lies_others hS hF n
    have o {r} := Class.atLeast _ (k := r) (on_others hS hP n)
    rw [prod_cons, atLeast_cons hS hP, card_cons]
    refine .inf ?_ ?_
    · convert (h k).mul (ih (r + 1)) (hF k) (hP k) l o using 1; push_cast; ring
    · simpa using (low_bot le_rfl).mul (ih r) (hF k) (by simp) l o

theorem exc_tensors_sup_le_pow {A : κ → L.Sub Unit} {J : α → L.Div} {θ ε : ℝ} (s : Finset κ) (oA : ∀ k, On (S k) (A k)) (bA : ∀ k, Bdl (A k))
    (oY : ∀ i k, On (S k) (Y i k)) (hY : ∀ i k, Neutral (Y i k)) (p : ∀ i, 0 ≤ J i) (d : Pairwise fun i i' => J i ⊓ J i' = 0)
    (pos : 0 < ∑ i, ddeg (J i)) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (ε0 : 0 < ε) (ε1 : 8 * ε ≤ θ)
    (hA : ∀ k ∈ s, ht (A k) ≤ ε * ∑ i, ddeg (J i))
    (con : ∀ k ∈ s, ∑ i, ddeg (J i) * distAt (J i) (A k) (Y i k) ≤ ε * ∑ i, ddeg (J i)) :
    exc (tensors s Y ⌈θ * #s⌉₊) (s.sup A) ≤ (2 * (8 * ε / θ) ^ (θ / 4)) ^ #s := by
  have : Nonempty α := by by_contra! h; simp at pos
  simp only [← map_sum] at pos hA con
  set t := ddeg (∑ i, J i) with e
  let P k := sat (Step ⊥ (record J (Y · k)) (-t + θ * t / 4))
  have oL k := lies_record (J := J) (oY · k)
  have oP k : On (S k) (P k) := Lies.on_sat (Lies.Step (by simp) (oL k) _)
  have three : ∀ k ∈ s, exc (P k) (A k) ≤ 8 * ε / θ := fun k m => (le_div_iff₀ θ0).2 <| le_of_mul_le_mul_left (by
    linarith [mul_exc_sat_step_record_le p (bA k) (fun i => (hY i k).1) (-t + θ * t / 4), hA k m, con k m]) pos
  have m0 : (0 : ℝ) ≤ #s := Nat.cast_nonneg _
  have hj : ⌈θ * #s⌉₊ ≤ #s := Nat.ceil_le.2 (mul_le_of_le_one_left m0 θ1)
  have hK := mem_tensors Neutral (s := s) (fun i k _ => hY i k) ⌈θ * #s⌉₊
  have low := low_atLeast hS oL oP (by nlinarith) (fun k => low_step _ (-t + θ * t / 4)) s ⌈θ / 4 * #s⌉₊
  have gap : (#s + 1 - ⌈θ / 4 * #s⌉₊) * (-t + θ * t / 4) < -ddeg ((#s - ⌈θ * #s⌉₊) • ∑ i, J i) := by
    rw [map_nsmul, ← e, nsmul_eq_mul, Nat.cast_sub hj]
    linarith [mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ θ / 4 * #s by positivity)) (show 0 < t - θ * t / 4 by nlinarith),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (θ * #s)) pos.le, show 0 ≤ θ * #s * t * (8 + θ) by positivity]
  have four := (le_sheaf_iff low.1).1 <| ((above_ideal_mul (nsmul_nonneg (sum_nonneg fun i _ => p i) _) hK).le_of_below low.2 gap
    inf_le_left bot_le bot_le (tensors_le_prod hS p oY hY d s hj)).trans inf_le_right
  rw [Sheaf.mul_def, sat_ideal_smul, sat_sheaf hK.1] at four
  refine (excess_mono₃ four le_rfl).trans ((exc_atLeast_sup_le_choose_mul_pow hS oP oA s three _).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
  exact mul_le_mul (mod_cast Nat.choose_le_two_pow ..)
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one θ0).2 ε1) (Nat.le_ceil _)) (by positivity) (by positivity)

end GaussianFoundations.Probe.Growth
