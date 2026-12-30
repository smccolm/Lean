-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Volumes.Compactness
import GaussianModel.Foundations.Cube.Volumes.RiemannSums
import GaussianModel.Foundations.Cube.Volumes.LatticeSquare

noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix Topology MeasureTheory Set GaussianFoundations.Cost

variable {K A A' s s' : Type} [Field K] [Ring A] [Ring A'] [DecidableEq s] [Fintype s] [DecidableEq s'] [Fintype s']
  {O O' : Subring (Lam A s)} {r w : MatFun (Lam A s)} {𝒞 : ComplexityMeasureFamily K} {Φ : Coeffs K A} {Φ' : Coeffs K A'} {j : ℕ}

omit [Fintype s] in
theorem IsRank.gap_add (h : IsRank O O' r) (Z Z') {a : ℝ} (ha : 0 ≤ a) (b) :
    gap r (symmDiff Z Z') (a + b) ≤ gap r Z a + gap r Z' b := by
  let f : Matrix Unit Unit (Lam A s) := .of fun _ _ => term 1 (Cost.swap Z) 0
  have h1 := h.row_union (mergeRow A Z a) (shift A s a • (f * mergeRow A Z' b)) (shift A s a • f) true false
    (by simp [f, mergeRow]) (by simp [f, mergeRow, Matrix.mul_apply])
  have h2 : r (mergeRow A (symmDiff Z Z') (a + b)) ≤ r (fromCols (mergeRow A Z a) (shift A s a • (f * mergeRow A Z' b))) :=
    h.le id (fun b => if b then .inr true else .inl false) (by simp [f, mergeRow, Matrix.mul_apply, swap_mul])
  rw [h.smul, h.smul] at h1
  grw [h.left f _ fun _ _ => h.orders.gate _, ← show 1 ≤ r f from h.one_le_rank_gate _] at h1
  have := mul_le_of_le_one_left (h.gap_nonneg Z' b) (Real.exp_le_one_iff.2 (neg_nonpos.2 ha))
  unfold gap at *; linarith

omit [Fintype s] in
theorem zoom_mergeRow (j r) (Z : Finset s) (a) : zoom j r (mergeRow A Z a) = gap r Z (τ j * a) / τ j := by
  simp [zoom_eq (full_mergeRow Z a), gap]

theorem zoom_tail {C} (hC : Tails 𝒞 C) (hr : r ∈ ranks₀ s 𝒞 Φ j) (x) {a} (ha : 0 ≤ a) :
    zoom j r (mergeRow A {x} a) ≤ C * Real.exp (-a) := by
  rw [zoom_mergeRow, div_le_iff₀ (τ_pos j), gap, sub_le_iff_le_add']
  exact (hr.2 _ _ _ _ _).trans (hC.2 Φ j x a ha)

omit [Fintype s] in
theorem insert_eq_symmDiff {x : s} {Z : Finset s} (h : x ∉ Z) : insert x Z = symmDiff {x} Z := by
  ext; simp [Finset.mem_symmDiff]; grind

variable (𝒞 Φ) in
theorem exists_under (Z : Finset s) : ∃ b, IntegrableOn b (Ioi 0) ∧ ∀ j, ∀ r ∈ ranks₀ s 𝒞 Φ j,
    Under b (fun a => zoom j r (mergeRow A Z a)) ∧ Under b (gap r Z) := by
  obtain ⟨C, hC⟩ := exists_tails 𝒞
  have : ∃ b, IntegrableOn b (Ioi 0) ∧ ∀ j, ∀ r ∈ ranks₀ s 𝒞 Φ j, ∀ a, 0 ≤ a → zoom j r (mergeRow A Z a) ≤ b a := by
    induction Z using Finset.induction with
    | empty =>
      exact ⟨fun _ => 0, by simp, fun j r h a ha => by simp [zoom_mergeRow, h.1.gap_empty (mul_nonneg (τ_pos j).le ha)]⟩
    | insert x Z hx ih =>
      obtain ⟨b, hb, H⟩ := ih
      refine ⟨fun a => C * Real.exp (-(2⁻¹ * a)) + b (2⁻¹ * a), ?_, fun j r h a ha => ?_⟩
      · rw [integrableOn_Ioi_comp_mul_left_iff (fun a => C * Real.exp (-a) + b a) 0 (by norm_num), mul_zero]
        exact ((integrableOn_exp_neg_Ioi 0).const_mul C).add hb
      have t := τ_pos j
      refine le_trans ?_ (add_le_add (zoom_tail hC h x (by positivity)) (H j r h _ (by positivity)))
      simp only [zoom_mergeRow, ← add_div, insert_eq_symmDiff hx]
      gcongr
      convert h.1.gap_add {x} Z (a := τ j * (2⁻¹ * a)) (by positivity) (τ j * (2⁻¹ * a)) using 2; ring
  obtain ⟨b, hb, H⟩ := this
  refine ⟨b, hb, fun j r h => ?_⟩
  have t := τ_pos j
  simp only [zoom_mergeRow] at H ⊢
  exact ⟨⟨fun x y l => div_le_div_of_nonneg_right (h.1.antitone_gap Z (by gcongr)) t.le,
    fun a => div_nonneg (h.1.gap_nonneg ..) t.le, H j r h⟩, h.1.antitone_gap Z, h.1.gap_nonneg Z, fun a ha =>
    (h.1.antitone_gap Z (mul_le_of_le_one_left ha (τ_le j))).trans <|
      (le_div_self (h.1.gap_nonneg ..) t (τ_le j)).trans (H j r h a ha)⟩

theorem integrable_gap (h : r ∈ ranks₀ s 𝒞 Φ j) (Z) : IntegrableOn (gap r Z) (Ioi 0) :=
  (exists_under 𝒞 Φ Z).elim fun _ H => (H.2 j r h).2.integrable H.1

theorem Δ_le_sum (h : r ∈ ranks₀ s 𝒞 Φ j) (Z) : Δ r Z ≤ ∑ x ∈ Z, Δ r {x} := by
  induction Z using Finset.induction with
  | empty => exact (setIntegral_eq_zero_of_forall_eq_zero fun a ha => h.1.gap_empty (le_of_lt ha)).le
  | insert x Z hx ih => grw [Finset.sum_insert hx, insert_eq_symmDiff hx, h.1.Δ_symmDiff, ih]

theorem transfer (h : r ∈ ranks₀ s 𝒞 Φ j) (hU : Φ.U = Φ'.U) (hN : Φ.N = Φ'.N) {Z : Finset s} (Z' : Finset s') (j')
    (e : Z.card * 4 ^ j' = Z'.card * 4 ^ j) {x} (hx : x < Δ r Z) : ∃ r' ∈ ranks₀ s' 𝒞 Φ' j', x < Δ r' Z' := by
  obtain ⟨b, hb, H⟩ := exists_under 𝒞 Φ Z
  obtain ⟨b', hb', H'⟩ := exists_under 𝒞 Φ' Z'
  obtain ⟨t, ht, N, R⟩ := exists_riemann (hb.sup hb') (half_pos (sub_pos.2 hx))
  obtain ⟨r', h', m⟩ := exists_rank₀ 𝒞 Φ' j' (blockDiagonal fun n : Fin N => mergeRow A' Z' (n * t))
  have : r (blockDiagonal fun n : Fin N => mergeRow A Z (n * t)) ≤ r' (blockDiagonal fun n : Fin N => mergeRow A' Z' (n * t)) := by
    rw [m]; refine (h.2 _ _ _ _ _).trans ?_
    apply 𝒞.same <;> assumption
  rw [h.1.sum, h'.1.sum] at this
  have : t * ∑ n : Fin N, gap r Z (n * t) ≤ t * ∑ n : Fin N, gap r' Z' (n * t) := by
    simp only [gap, Finset.sum_sub_distrib]; grw [this]
  have a := abs_lt.1 (R _ ((H j r h).2.mono fun _ _ => le_sup_left))
  have b := abs_lt.1 (R _ ((H' j' r' h').2.mono fun _ _ => le_sup_right))
  exact ⟨r', h', by unfold Δ at *; linarith [a.1, b.2]⟩

/-- `∫ a in Ioi 0, w (mergeRow A Z a)`, as used in `Cube.CubeVolumes.δ_le`, `Cube.CubeVolumes.δ_zoom`. -/
def δ (w : MatFun (Lam A s)) (Z : Finset s) : ℝ := ∫ a in Ioi 0, w (mergeRow A Z a)

omit [Fintype s] in
theorem δ_zoom (j) (r : MatFun (Lam A s)) (Z) : δ (zoom j r) Z = 4 ^ j * Δ r Z := by
  simp only [δ, zoom_mergeRow, integral_div, integral_comp_mul_left_Ioi (gap r Z) 0 (τ_pos j), mul_zero]
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; simp [τ, Δ]; ring

variable (𝒞 Φ) in
/-- `{x | ∃ j, ∃ r ∈ ranks₀ Unit 𝒞 Φ j, x = 4 ^ j * Δ r {()}}`, as used in `Cube.CubeVolumes.ratios_pos`, `Cube.CubeVolumes.bddAbove_ratios`. -/
def ratios : Set ℝ := {x | ∃ j, ∃ r ∈ ranks₀ Unit 𝒞 Φ j, x = 4 ^ j * Δ r {()}}

theorem bddAbove_ratios : BddAbove (ratios 𝒞 Φ) := by
  obtain ⟨b, hb, H⟩ := exists_under 𝒞 Φ {()}
  refine ⟨∫ a in Ioi 0, b a, ?_⟩
  rintro _ ⟨j, r, h, rfl⟩
  rw [← δ_zoom]
  exact setIntegral_mono_on ((H j r h).1.integrable hb) hb measurableSet_Ioi fun a ha => (H j r h).1.2.2 a (le_of_lt ha)

theorem Δ_le (h : r ∈ ranks₀ s 𝒞 Φ j) (hU : Φ.U = Φ'.U) (hN : Φ.N = Φ'.N) (Z) :
    4 ^ j * Δ r Z ≤ sSup (ratios 𝒞 Φ') * Z.card := by
  grw [Δ_le_sum h]
  rw [Finset.mul_sum, mul_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => not_lt.1 fun l => ?_
  obtain ⟨r', h', l⟩ := transfer h hU hN {()} j (by simp) ((div_lt_iff₀' (by positivity)).2 l)
  exact (le_csSup bddAbove_ratios ⟨j, r', h', rfl⟩).not_gt ((div_lt_iff₀' (by positivity)).1 l)

variable (𝒞 Φ) in
theorem ratios_pos : 0 < sSup (ratios 𝒞 Φ) := by
  obtain ⟨L, n, γ, l⟩ := 𝒞.lower Φ
  obtain ⟨r, h, e⟩ := exists_rank₀ 𝒞 Φ 0 (.of fun (_ : Unit) i => term 1 (γ i) 0)
  obtain ⟨x, hx⟩ : ∃ x, 1 + 0 < r (mergeRow A {x} 0) := by
    by_contra! H
    obtain ⟨c, hc⟩ := allGates_le A (Fin L)
    have := h.1.le (m := .of fun (_ : Unit) i => term 1 (γ i) 0) (m' := allGates A (Fin L)) id γ fun _ _ => rfl
    linarith [hc h.1 H]
  have : 0 < Δ r {x} := by
    rw [Δ, setIntegral_pos_iff_support_of_nonneg_ae (.of_forall (h.1.gap_nonneg _)) (integrable_gap h _)]
    refine lt_of_lt_of_le (b := volume (Ioo 0 (Real.log (r (mergeRow A {x} 0)))))
      (by simpa using Real.log_pos (by linarith)) (measure_mono fun a ha => ⟨(sub_pos.2 ?_).ne', ha.1⟩)
    refine lt_of_lt_of_le (b := r (shift A (Fin L) a • mergeRow A {x} 0)) ?_ (h.1.le_of_cols <| Bool.forall_bool.2
      ⟨⟨false, _, h.1.orders.shift ha.1.le, by simp [mergeRow]⟩, true, 1, one_mem _, by simp [mergeRow]⟩)
    rw [h.1.smul, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos a), mul_one]
    exact (Real.lt_log_iff_exp_lt (by linarith)).1 ha.2
  exact this.trans_le (by simpa using Δ_le h (Φ' := Φ) rfl rfl {x})

theorem eventually_long (hU : Φ'.U = Φ.U) (hN : Φ'.N = Φ.N) {l : ℕ} (hs : Fintype.card s = 4 ^ l) {x}
    (hx : x < sSup (ratios 𝒞 Φ')) : ∀ᶠ j in atTop, ∃ r ∈ ranks₀ s 𝒞 Φ j, x * 4 ^ l < 4 ^ j * Δ r .univ := by
  obtain ⟨r, h, -⟩ := exists_rank₀ 𝒞 Φ' 0 (mergeRow A' {()} 0)
  obtain ⟨_, ⟨j, r, h, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (s := ratios 𝒞 Φ') ⟨_, 0, r, h, rfl⟩ hx
  filter_upwards [eventually_ge_atTop (j + l)] with k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨r, h, hx⟩ := transfer h (Φ' := Φ') rfl rfl (.univ : Finset (Fin (4 ^ k))) (j + k) (by simp; ring)
    ((div_lt_iff₀' (by positivity)).2 hx)
  obtain ⟨y, -, hx⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => x / 4 ^ j / 4 ^ k)
    (lt_of_eq_of_lt (by simp; field_simp) (hx.trans_le (Δ_le_sum h _)))
  obtain ⟨r, h, hx⟩ := transfer h hU hN (.univ : Finset s) (j + l + k) (by simp [hs]; ring) hx
  exact ⟨r, h, lt_of_eq_of_lt (by field_simp; ring) (mul_lt_mul_of_pos_left hx (by positivity))⟩

variable (𝒞 Φ) in
theorem δ_continuous (Z : Finset s) : ContinuousOn (δ · Z) (volumes₀ s 𝒞 Φ) ∧
    (∀ w ∈ volumes₀ s 𝒞 Φ, IntegrableOn (fun a => w (mergeRow A Z a)) (Ioi 0)) ∧
    ∀ {w} {r : ℕ → MatFun (Lam A s)}, (∀ j, r j ∈ ranks₀ s 𝒞 Φ j) →
      Tendsto (fun j => zoom j (r j)) (hyperfilter ℕ) (𝓝 w) →
      Tendsto (fun j => 4 ^ j * Δ (r j) Z) (hyperfilter ℕ) (𝓝 (δ w Z)) := by
  obtain ⟨b, hb, H⟩ := exists_under 𝒞 Φ Z
  have c : Continuous fun (w : MatFun (Lam A s)) a => w (mergeRow A Z a) := continuous_pi fun _ => continuous_at _
  have cl := (isClosed_under (b := b)).preimage c
  have co : ContinuousOn (δ · Z) _ := (continuousOn_integral hb).comp c.continuousOn (mapsTo_preimage _ _)
  have sub := closure_minimal (s := limits s 𝒞 Φ (zero K) fun _ => 1)
    (fun w ⟨r, hr, l⟩ => cl.mem_of_tendsto l (.of_forall fun j => (H j _ (hr j)).1)) cl
  refine ⟨co.mono sub, fun w hw => Under.integrable (sub hw) hb, fun {w r} hr l => ?_⟩
  exact ((co w (sub (subset_closure ⟨r, hr, l⟩))).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨l, .of_forall fun j => (H j _ (hr j)).1⟩)).congr fun j => δ_zoom ..

theorem δ_le (hU : Φ.U = Φ'.U) (hN : Φ.N = Φ'.N) (hw : w ∈ volumes₀ s 𝒞 Φ) (Z) :
    δ w Z ≤ sSup (ratios 𝒞 Φ') * Z.card :=
  le_on_closure (s := limits s 𝒞 Φ (zero K) fun _ => 1)
    (f := (δ · Z)) (fun _ ⟨_, hr, l⟩ =>
    le_of_tendsto' ((δ_continuous 𝒞 Φ Z).2.2 hr l) fun j => Δ_le (hr j) hU hN Z)
    (δ_continuous 𝒞 Φ Z).1 continuousOn_const hw

theorem δ_symmDiff (hw : w ∈ volumes₀ s 𝒞 Φ) (Z Z') : δ w (symmDiff Z Z') ≤ δ w Z + δ w Z' := by
  have c := δ_continuous (s := s) 𝒞 Φ
  refine le_on_closure (s := limits s 𝒞 Φ (zero K) fun _ => 1)
    (f := (δ · (symmDiff Z Z'))) (g := fun w => δ w Z + δ w Z') (fun _ ⟨r, hr, l⟩ => ?_)
    (c _).1 ((c _).1.add (c _).1) hw
  refine le_of_tendsto_of_tendsto' ((c _).2.2 hr l) (((c _).2.2 hr l).add ((c _).2.2 hr l)) fun j => ?_
  grw [(hr j).1.Δ_symmDiff, mul_add]

theorem exists_long (hU : Φ'.U = Φ.U) (hN : Φ'.N = Φ.N) {l : ℕ} (hs : Fintype.card s = 4 ^ l) :
    ∃ w ∈ volumes₀ s 𝒞 Φ, sSup (ratios 𝒞 Φ') * Fintype.card s ≤ δ w .univ := by
  have S := scales₀ s 𝒞 Φ
  obtain ⟨w, hw, -⟩ := S.exists_max (mergeRow A ∅ 0)
  obtain ⟨w, hw, m⟩ := S.isCompact.exists_isMaxOn ⟨w, hw⟩ (δ_continuous 𝒞 Φ .univ).1
  refine ⟨w, hw, ?_⟩
  rw [hs, ← le_div_iff₀ (by positivity)]
  refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (eventually_long hU hN hs hx)
  have (j : ℕ) : ∃ r ∈ ranks₀ s 𝒞 Φ j, J ≤ j → x * 4 ^ l < 4 ^ j * Δ r .univ := by
    by_cases h : J ≤ j
    · exact (hJ j h).imp fun _ => .imp_right fun h _ => h
    · exact (exists_rank₀ 𝒞 Φ j (mergeRow A (∅ : Finset s) 0)).imp fun _ => .imp_right fun _ h' => (h h').elim
  choose r hr big using this
  obtain ⟨w', hw', L⟩ := S.exists_limit hr
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (ge_of_tendsto ((δ_continuous 𝒞 Φ .univ).2.2 hr L) ?_) (m hw')
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop J)] with j hj
  simpa using (big j hj).le

theorem volume_tail {C} (hC : Tails 𝒞 C) (hw : w ∈ volumes₀ s 𝒞 Φ) (x) {a} (ha : 0 ≤ a) :
    w (mergeRow A {x} a) ≤ C * Real.exp (-a) :=
  le_on_closure (s := limits s 𝒞 Φ (zero K) fun _ => 1)
    (f := fun w : MatFun (Lam A s) => w (mergeRow A {x} a)) (fun w ⟨_, hr, l⟩ =>
    le_of_tendsto' (((continuous_at _).tendsto w).comp l) fun j => zoom_tail hC (hr j) x ha)
    (continuous_at _).continuousOn continuousOn_const hw

end GaussianFoundations.Cube.CubeVolumes
