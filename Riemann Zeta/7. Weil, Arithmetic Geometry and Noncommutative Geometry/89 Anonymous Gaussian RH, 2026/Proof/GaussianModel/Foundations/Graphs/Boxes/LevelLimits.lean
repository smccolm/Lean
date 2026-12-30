import GaussianModel.Foundations.Graphs.Boxes.ThinBoxBounds

noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Metric
open scoped ENNReal
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ}

theorem fatou {α : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated] {S : Set ℝ} {P : α → Set ℝ} {c : ℝ≥0∞}
    (b : ∀ᶠ n in l, volume (P n) ≤ c) (h : ∀ᵐ t, t ∈ S → ∀ᶠ n in l, t ∈ P n) : volume S ≤ c := by
  obtain ⟨U, hU⟩ := l.exists_antitone_basis
  refine (measure_mono_ae (t := ⋃ i, {t | ∀ n ∈ U i, t ∈ P n}) (h.mono fun t h m => mem_iUnion.2 (hU.mem_iff.1 (h m)))).trans ?_
  rw [Monotone.measure_iUnion (s := fun i => {t | ∀ n ∈ U i, t ∈ P n}) fun i j l t h n m => h n (hU.2 l m)]
  refine iSup_le fun i => ?_
  obtain ⟨n, l, m⟩ := (b.and (hU.mem i)).exists
  exact le_trans (measure_mono fun t h => h n m) l

theorem markov {m : ℕ} {e : ℕ → ℝ} {ε κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) (e0 : ∀ k < m, 0 ≤ e (k + 1)) (s : ∑ k ∈ .range m, e (k + 1) ≤ m * ε) :
    volume {t ∈ Ico (0 : ℝ) 1 | κ ≤ e ⌈(1 - t) * m⌉₊} ≤ .ofReal (ε / κ) := by
  have p : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let B := {k ∈ Finset.range m | κ ≤ e (k + 1)}
  refine (measure_mono (t := ⋃ k ∈ B, Icc (1 - (k + 1) / m : ℝ) (1 - k / m)) fun t h => ?_).trans ((measure_biUnion_finset_le ..).trans ?_)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (mul_pos (sub_pos.2 h.1.2) p))
    have l : k + 1 ≤ m := hk ▸ Nat.ceil_le.2 (by nlinarith [h.1.1])
    have := (Nat.ceil_eq_iff k.add_one_ne_zero).1 hk
    rw [← div_lt_iff₀ p, ← le_div_iff₀ p] at this
    push_cast at this
    exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 l, hk ▸ h.2⟩, by constructor <;> linarith⟩
  have := (B.card_nsmul_le_sum _ κ fun k h => (Finset.mem_filter.1 h).2).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun k h _ => e0 k (Finset.mem_range.1 h)).trans s)
  simp only [Real.volume_Icc, sub_sub_sub_cancel_left, ← sub_div, add_sub_cancel_left, Finset.sum_const, ← ENNReal.ofReal_nsmul]
  rw [nsmul_eq_mul] at *
  exact ENNReal.ofReal_le_ofReal (by rw [mul_one_div, div_le_div_iff₀ p hκ]; linarith)

theorem Rules.thin_of_levels (R : Rules Λ) (F : IsEven (ell Λ)) {q : ℝ → Z → ℝ} {ω : ℝ → ℝ} {t₂ t₃ c H : ℝ} (lt : t₂ < t₃) (hc : 0 < c) (hH : 0 < H)
    (ω0 : ∀ b > 0, 0 ≤ ω b) (mono : MonotoneOn ω (Ioi 0))
    (hq : ∀ᵐ t, t ∈ Ioo t₂ t₃ → IsProfile (q t) ∧ ContinuousAt (q t) 1 ∧ c ≤ q t 1 ∧ q t 1 ≤ H)
    (mean : ∀ b > 0, ∀ o > ω b, ∀ᶠ r in 𝓝[>] 0, ∀ κ > 0,
      volume {t ∈ Ioo t₂ t₃ | ∃ a ∈ Icc 0 H, ind (ball 1 r) a ≤ q t ∧ κ < Λ (q t) (ind (ball 1 r) a) (ind (ball 1 r) b)} ≤
        .ofReal (volume.real (ball (1 : Z) r) * H * (volume.real (ball (1 : Z) r) * b * o) / κ)) :
    ∃ C > 0, ∀ b > 0, ell Λ 1 1 b ≤ C * b * ω (C * b) := by
  have d := sub_pos.2 lt
  have key b (hb : 0 < b) o (ho : ω (H * b) < o) : c ^ 2 * ell Λ 1 1 b ≤ H * (H * b) * o / (t₃ - t₂) := by
    have hb' := mul_pos hH hb
    have o0 := (ω0 _ hb').trans_lt ho
    by_contra! n
    obtain ⟨κ, l, u⟩ := exists_between n
    have hκ : 0 < κ := lt_trans (by positivity) l
    have v : ∀ᶠ r in 𝓝[>] 0, 0 < volume.real (ball (1 : Z) r) :=
      eventually_nhdsWithin_of_forall fun r h => ENNReal.toReal_pos (measure_ball_pos _ _ h).ne' (Piece.ball ..).finite
    have := fatou (l := 𝓝[>] 0) (S := Ioo t₂ t₃) (c := .ofReal (H * (H * b) * o / κ))
      (P := fun r => {t ∈ Ioo t₂ t₃ | ∃ a ∈ Icc 0 H, ind (ball 1 r) a ≤ q t ∧
        κ * (volume.real (ball (1 : Z) r) * volume.real (ball (1 : Z) r)) < Λ (q t) (ind (ball 1 r) a) (ind (ball 1 r) (H * b))})
      (((mean _ hb' o ho).and v).mono fun r ⟨h, v⟩ => (h _ (by positivity)).trans_eq (by congr 1; field_simp)) (hq.mono fun t h m => by
        obtain ⟨P, k, lo, hi⟩ := h m
        have p := hc.trans_le lo
        have : κ < ell Λ (q t 1) (q t 1) (H * b) := by
          have E := F.smul p zero_le_one zero_le_one hb.le
          have := F.nonneg zero_le_one zero_le_one hb.le
          rw [mul_one] at E
          refine u.trans_le (le_trans ?_ (F.mono (b := q t 1 * b) p.le p.le (by positivity) le_rfl (by gcongr)))
          rw [E]; gcongr
        obtain ⟨a, big, ha⟩ := (((((F.comp continuous_const continuous_id continuous_const).tendsto (q t 1)).eventually_const_lt this).filter_mono
          nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT p)).exists
        filter_upwards [v, (R.tendsto_small P k 1 ha.1.le hb'.le).eventually_const_lt (u := κ) (by simpa using big),
          (eventually_ball_subset (k.eventually_const_lt ha.2)).filter_mono nhdsWithin_le_nhds] with r v l s
        rw [mul_one, lt_div_iff₀ (mul_pos v v)] at l
        exact ⟨m, a, ⟨ha.1.le, ha.2.le.trans hi⟩, indicator_le' (fun σ m => le_of_lt (s m)) fun σ _ => P.1 σ, l⟩)
    rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_comm₀ d hκ] at this
    exact this.not_gt l
  refine ⟨max H (H ^ 2 / (c ^ 2 * (t₃ - t₂))), by positivity, fun b hb => ?_⟩
  have := ω0 _ (mul_pos hH hb)
  calc _ ≤ H * (H * b) * ω (H * b) / (t₃ - t₂) / c ^ 2 := (le_div_iff₀' (by positivity)).2 <|
        ge_of_tendsto (x := 𝓝[>] ω (H * b)) (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _).div_const _) (eventually_nhdsWithin_of_forall (key b hb))
    _ = H ^ 2 / (c ^ 2 * (t₃ - t₂)) * b * ω (H * b) := by field_simp
    _ ≤ _ := by gcongr; exacts [le_max_right .., mono (mul_pos hH hb) (mem_Ioi.2 (by positivity)) (by gcongr; simp)]

end GaussianFoundations.Boxes
