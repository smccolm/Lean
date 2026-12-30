import GaussianModel.Foundations.PlanarCrossing.Defs

namespace GaussianFoundations.Seed

open Finset

variable {ι κ : Type*} {ε ε' : ℝ} {𝓕 𝓕' : Finset (ι → ℤ)} {v w : ι → ℝ}
variable {K L : Type*} [Field K] [Field L]

lemma Near.of_small (h : ∀ i, |v i| ≤ ε) : Near ε 𝓕 v := ⟨0, zero_mem _, by simpa using h⟩

lemma Near.of_mem (hε : 0 ≤ ε) {F : ι → ℤ} (h : F ∈ 𝓕) : Near ε 𝓕 (ofInt ℝ F) :=
  ⟨_, Submodule.subset_span ⟨F, h, rfl⟩, fun _ => by simpa using hε⟩

lemma Near.mono (h : Near ε 𝓕 v) (hε : ε ≤ ε') (h𝓕 : 𝓕 ⊆ 𝓕') : Near ε' 𝓕' v := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, Submodule.span_mono (Set.image_mono h𝓕) hu, fun i => (h i).trans hε⟩

lemma Near.add (h : Near ε 𝓕 v) (h' : Near ε' 𝓕 w) : Near (ε + ε') 𝓕 (v + w) := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨u', hu', h'⟩ := h'
  refine ⟨u + u', add_mem hu hu', fun i => ?_⟩
  simp only [Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h i) (h' i))

lemma Near.smul (h : Near ε 𝓕 v) (c : ℝ) : Near (|c| * ε) 𝓕 (c • v) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨c • u, Submodule.smul_mem _ _ hu, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  gcongr; exact h i

lemma near_iff : Near ε 𝓕 v ↔ ∃ c : (ι → ℤ) → ℝ, ∀ i, |v i - ∑ F ∈ 𝓕, c F * F i| ≤ ε := by
  simp only [Near, Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, h⟩; exact ⟨c, by simpa using h⟩
  · rintro ⟨c, h⟩; exact ⟨_, ⟨c, rfl⟩, by simpa using h⟩

lemma Near.mem {Z : ι → ℤ} (h : Near ε 𝓕 (ofInt ℝ Z)) : ofInt K Z ∈ nearSpan K ε 𝓕 :=
  Submodule.subset_span ⟨Z, h, rfl⟩

lemma mem_nearSpan (hε : 0 ≤ ε) {F : ι → ℤ} (h : F ∈ 𝓕) : ofInt K F ∈ nearSpan K ε 𝓕 := (Near.of_mem hε h).mem

lemma span_le_nearSpan (hε : 0 ≤ ε) : Submodule.span K (ofInt K '' (𝓕 : Set (ι → ℤ))) ≤ nearSpan K ε 𝓕 :=
  Submodule.span_mono (Set.image_mono fun _ => Near.of_mem hε)

lemma nearSpan_mono (hε : ε ≤ ε') (h𝓕 : 𝓕 ⊆ 𝓕') : nearSpan K ε 𝓕 ≤ nearSpan K ε' 𝓕' :=
  Submodule.span_mono (Set.image_mono fun _ h => Near.mono h hε h𝓕)

lemma nearSpan_comp (φ : K →+ L) {T : ι → K} (h : T ∈ nearSpan K ε 𝓕) : (fun i => φ (T i)) ∈ nearSpan L ε 𝓕 := by
  induction h using Submodule.span_induction generalizing φ with
  | mem _ h =>
    obtain ⟨Z, hZ, rfl⟩ := h
    convert Submodule.smul_mem _ (φ 1) (Near.mem (K := L) hZ) using 2 with i
    simpa [mul_comm] using φ.map_zsmul (Z i) 1
  | zero => simp only [Pi.zero_apply, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => simp only [Pi.add_apply, map_add]; exact add_mem (hx φ) (hy φ)
  | smul a x _ hx => exact hx (φ.comp (AddMonoidHom.mulLeft a))

lemma ratCast_mem_nearSpan [CharZero K] {T : ι → ℚ} :
    (fun i => (T i : K)) ∈ nearSpan K ε 𝓕 ↔ T ∈ nearSpan ℚ ε 𝓕 := by
  refine ⟨fun h => ?_, nearSpan_comp (Rat.castHom K).toAddMonoidHom⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  convert nearSpan_comp φ.toAddMonoidHom h with i
  have := φ.map_smul (T i) 1
  simpa [hφ, Rat.smul_def] using this.symm

lemma ofInt_mem_nearSpan [CharZero K] {T : ι → ℤ} : ofInt K T ∈ nearSpan K ε 𝓕 ↔ ofInt ℚ T ∈ nearSpan ℚ ε 𝓕 := by
  rw [← ratCast_mem_nearSpan (K := K)]; simp only [ofInt_apply, Rat.cast_intCast]; rfl

lemma Rounds.mono (h : Rounds ε 𝓕 v) (hε : ε ≤ ε') (h𝓕 : 𝓕 ⊆ 𝓕') : Rounds ε' 𝓕' v :=
  fun μ => (h μ).imp fun _ h => h.mono hε h𝓕

lemma Rounds.smul (h : Rounds ε 𝓕 v) (c : ℝ) : Rounds ε 𝓕 (c • v) := fun μ => by rw [smul_smul]; exact h _

lemma Rounds.add (h : Rounds ε 𝓕 v) (h' : Rounds ε' 𝓕 w) : Rounds (ε + ε') 𝓕 (v + w) := fun μ => by
  obtain ⟨Z, h⟩ := h μ
  obtain ⟨Z', h'⟩ := h' μ
  refine ⟨Z + Z', ?_⟩
  convert h.add h' using 1
  ext i; simp; ring

lemma Rounds.sum {s : Finset κ} {f : κ → ι → ℝ} (h : ∀ k ∈ s, Rounds ε 𝓕 (f k)) :
    Rounds (s.card * ε) 𝓕 (∑ k ∈ s, f k) := by
  induction s using Finset.cons_induction with
  | empty => exact fun μ => ⟨0, .of_small (by simp)⟩
  | cons a s ha ih =>
    rw [forall_mem_cons] at h
    rw [sum_cons, card_cons]
    exact (h.1.add (ih h.2)).mono (by push_cast; linarith) subset_rfl

lemma Near.rounds {Z : ι → ℤ} (hε : 0 ≤ ε) (h : Near ε 𝓕 (ofInt ℝ Z)) : Rounds ε 𝓕 (ofInt ℝ Z) := fun μ => by
  refine ⟨⌊μ⌋ • Z, ?_⟩
  convert (h.smul (Int.fract μ)).mono (mul_le_of_le_one_left hε ?_) subset_rfl using 1
  · ext i; simp [-Int.self_sub_floor, Int.fract]; ring
  · rw [Int.abs_fract]; exact (Int.fract_lt_one μ).le

theorem rounds_of_mem [Fintype ι] (hε : 0 ≤ ε) (h : v ∈ nearSpan ℝ ε 𝓕) : Rounds (Fintype.card ι * ε) 𝓕 v := by
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent ℝ (ofInt ℝ '' {Z | Near ε 𝓕 (ofInt ℝ Z)})
  lift b to Finset (ι → ℝ) using hl.setFinite
  rw [nearSpan, ← hs, Submodule.mem_span_finset] at h
  obtain ⟨c, -, rfl⟩ := h
  refine (Rounds.sum (ε := ε) fun u hu => ?_).mono ?_ subset_rfl
  · obtain ⟨Z, hZ, rfl⟩ := hb hu; exact (Near.rounds hε hZ).smul _
  · gcongr; simpa using LinearIndependent.finset_card_le_finrank hl

theorem ofInt_mem_of_rounds [Finite ι] (hε : 0 < ε) {T : ι → ℤ} (h : Rounds ε 𝓕 (ofInt ℝ T)) :
    ofInt K T ∈ nearSpan K (3 * ε) 𝓕 := by
  have key (j : ℕ) : ∀ Z : ι → ℤ, Near ε 𝓕 ((2⁻¹ : ℝ) ^ j • ofInt ℝ T - ofInt ℝ Z) →
      ofInt K T - (2 : K) ^ j • ofInt K Z ∈ nearSpan K (3 * ε) 𝓕 := by
    induction j with
    | zero =>
      intro Z hZ
      have : Near ε 𝓕 (ofInt ℝ (T - Z)) := by convert hZ using 1; ext; simp
      convert (this.mono (ε' := 3 * ε) (by linarith) subset_rfl).mem (K := K) using 1; ext; simp
    | succ j ih =>
      intro Z' hZ'
      obtain ⟨Z, hZ⟩ := h (2⁻¹ ^ j)
      have : Near (3 * ε) 𝓕 (ofInt ℝ (Z - 2 • Z')) := by
        convert (hZ'.smul 2).add (hZ.smul (-1)) using 1
        · norm_num; ring
        · ext; simp [-inv_pow]; ring
      convert add_mem (ih Z hZ) (Submodule.smul_mem _ (2 ^ j : K) this.mem) using 1
      ext; simp; ring
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |(T i : ℝ)|
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (M / ε) one_lt_two
  convert key j 0 (.of_small fun i => ?_) using 1
  · ext; simp
  · rw [div_lt_iff₀ hε] at hj
    simpa [inv_mul_le_iff₀] using (hM i).trans hj.le

theorem mem_of_rounds [Finite ι] (hε : 0 < ε) {T : ι → ℚ} (h : Rounds ε 𝓕 fun i => T i) :
    T ∈ nearSpan ℚ (3 * ε) 𝓕 := by
  obtain ⟨⟨d, hd⟩, hZ⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) T
  choose Z hZ using hZ
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hZ (i) : (Z i : ℚ) = d * T i := by simpa using hZ i
  have : Rounds ε 𝓕 (ofInt ℝ Z) := by
    convert h.smul d using 1; ext i; simp; exact_mod_cast hZ i
  convert Submodule.smul_mem _ (d⁻¹ : ℚ) (ofInt_mem_of_rounds hε this) using 1
  ext i; simp [hZ, hd]

theorem nearSpan_le_of_rounds [Finite ι] (hε : 0 < ε) (hε' : 0 ≤ ε') (h : ∀ F ∈ 𝓕, Rounds ε' 𝓕' (ofInt ℝ F)) :
    nearSpan K ε 𝓕 ≤ nearSpan K (3 * (ε + 𝓕.card * ε')) 𝓕' := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨c, hc⟩ := near_iff.1 hZ
  refine ofInt_mem_of_rounds (by positivity) fun μ => ?_
  obtain ⟨Y, hY⟩ := Rounds.sum (fun F hF => (h F hF).smul (c F)) (Int.fract μ)
  refine ⟨⌊μ⌋ • Z + Y, ?_⟩
  convert (((Near.of_small hc).smul (Int.fract μ)).mono (mul_le_of_le_one_left hε.le ?_) subset_rfl).add hY using 1
  · ext i; simp [-Int.self_sub_floor, Int.fract]; ring
  · rw [Int.abs_fract]; exact (Int.fract_lt_one μ).le

theorem nearSpan_trans [Fintype ι] [CharZero K] (hε : 0 < ε) (hε' : 0 ≤ ε')
    (h : ∀ F ∈ 𝓕, ofInt K F ∈ nearSpan K ε' 𝓕') :
    nearSpan K ε 𝓕 ≤ nearSpan K (3 * (ε + 𝓕.card * (Fintype.card ι * ε'))) 𝓕' :=
  nearSpan_le_of_rounds hε (by positivity) fun F hF =>
    rounds_of_mem hε' (ofInt_mem_nearSpan.2 (ofInt_mem_nearSpan.1 (h F hF)))

theorem nearSpan_eq_small (hε : 0 ≤ ε) {m : ℝ} (hm : ∀ F ∈ 𝓕, ∀ i, |(F i : ℝ)| ≤ m) : nearSpan K ε 𝓕 =
    Submodule.span K (ofInt K '' {Z | Near ε 𝓕 (ofInt ℝ Z) ∧ ∀ i, |(Z i : ℝ)| ≤ ε + 𝓕.card * m}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono fun _ h => h.1))
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨c, hc⟩ := near_iff.1 hZ
  let Y : ι → ℤ := fun i => Z i - ∑ F ∈ 𝓕, ⌊c F⌋ * F i
  have hY (i) : |Y i - ∑ F ∈ 𝓕, Int.fract (c F) * F i| ≤ ε := by
    convert hc i using 2; simp [-Int.self_sub_floor, Y, Int.fract, sub_mul]
  rw [show ofInt K Z = ofInt K Y + ∑ F ∈ 𝓕, (⌊c F⌋ : K) • ofInt K F by ext; simp [Y]]
  refine add_mem (Submodule.subset_span ⟨Y, ⟨near_iff.2 ⟨_, hY⟩, fun i => ?_⟩, rfl⟩)
    (sum_mem fun F hF => Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, ⟨.of_mem hε hF, fun i => ?_⟩, rfl⟩))
  · have : |∑ F ∈ 𝓕, Int.fract (c F) * F i| ≤ 𝓕.card * m := by
      rw [← nsmul_eq_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun F hF => ?_)
      rw [abs_mul, Int.abs_fract]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (hm F hF i)
    linarith [(abs_sub_abs_le_abs_sub _ _).trans (hY i)]
  · have : (1 : ℝ) ≤ 𝓕.card := by exact_mod_cast card_pos.2 ⟨F, hF⟩
    nlinarith [hm F hF i, abs_nonneg (F i : ℝ)]

theorem nearSpan_map [Fintype ι] (hε : 0 ≤ ε) (A : κ → ι → ℤ) {m : ℝ} (hA : ∀ k, ∑ i, |(A k i : ℝ)| ≤ m)
    {𝓖 : Finset (κ → ℤ)}
    (h𝓖 : ∀ F ∈ 𝓕, ofInt ℝ (fun k => ∑ i, A k i * F i) ∈ Submodule.span ℝ (ofInt ℝ '' (𝓖 : Set (κ → ℤ))))
    {T : ι → K} (hT : T ∈ nearSpan K ε 𝓕) : (fun k => ∑ i, A k i * T i) ∈ nearSpan K (m * ε) 𝓖 := by
  refine (Submodule.span_le (p := (nearSpan K (m * ε) 𝓖).comap
    (Matrix.mulVecLin (Matrix.of fun k i => (A k i : K))))).2 ?_ hT
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨c, hc⟩ := near_iff.1 hZ
  have : Near (m * ε) 𝓖 (ofInt ℝ fun k => ∑ i, A k i * Z i) := by
    refine ⟨_, sum_mem fun F hF => Submodule.smul_mem _ (c F) (h𝓖 F hF), fun k => ?_⟩
    calc _ = |∑ i, A k i * (Z i - ∑ F ∈ 𝓕, c F * F i)| := by
          congr 1; simp [mul_sub, mul_sum, sum_comm (s := 𝓕), mul_left_comm]
      _ ≤ ∑ i, |(A k i : ℝ)| * ε := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun i _ => by rw [abs_mul]; gcongr; exact hc i)
      _ ≤ _ := by rw [← sum_mul]; gcongr; exact hA k
  rw [SetLike.mem_coe, Submodule.mem_comap]
  convert this.mem (K := K) using 1
  ext; simp [Matrix.mulVec, dotProduct]

theorem nearSpan_reindex (f : κ → ι) {𝓖 : Finset (κ → ℤ)} (h𝓖 : ∀ F ∈ 𝓕, F ∘ f ∈ 𝓖) {T : ι → K}
    (hT : T ∈ nearSpan K ε 𝓕) : T ∘ f ∈ nearSpan K ε 𝓖 := by
  refine (Submodule.span_le (p := (nearSpan K ε 𝓖).comap (LinearMap.funLeft K K f))).2 ?_ hT
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨c, hc⟩ := near_iff.1 hZ
  exact Near.mem (Z := Z ∘ f) ⟨_, sum_mem fun F hF => Submodule.smul_mem _ (c F)
    (Submodule.subset_span ⟨_, h𝓖 F hF, rfl⟩), fun k => by simpa using hc (f k)⟩

theorem nearSpan_tensor {𝓖 : Finset (κ → ℤ)} {𝓗 : Finset (ι × κ → ℤ)} {m m' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hm : ∀ F ∈ 𝓕, ∀ i, |(F i : ℝ)| ≤ m) (hm' : ∀ G ∈ 𝓖, ∀ k, |(G k : ℝ)| ≤ m')
    (h𝓗 : ∀ F ∈ 𝓕, ∀ G ∈ 𝓖, (fun p : ι × κ => F p.1 * G p.2) ∈ 𝓗) {S : ι → K} {T : κ → K}
    (hS : S ∈ nearSpan K ε 𝓕) (hT : T ∈ nearSpan K ε' 𝓖) :
    (fun p : ι × κ => S p.1 * T p.2) ∈ nearSpan K (ε * (𝓖.card * m') + ε' * (𝓕.card * m) + 3 * ε * ε') 𝓗 := by
  rw [nearSpan_eq_small hε hm] at hS
  rw [nearSpan_eq_small hε' hm'] at hT
  let B : (ι → K) →ₗ[K] (κ → K) →ₗ[K] ι × κ → K :=
    (LinearMap.mul K (ι × κ → K)).compl₁₂ (LinearMap.funLeft K K Prod.fst) (LinearMap.funLeft K K Prod.snd)
  have := Submodule.apply_mem_map₂ B hS hT
  rw [Submodule.map₂_span_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨Y, ⟨hY, bY⟩, rfl⟩, _, ⟨Z, ⟨hZ, bZ⟩, rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := near_iff.1 hY
  obtain ⟨d, hd⟩ := near_iff.1 hZ
  refine Submodule.subset_span ⟨fun p => Y p.1 * Z p.2, ⟨_, sum_mem fun F hF => sum_mem fun G hG =>
    Submodule.smul_mem _ (c F * d G) (Submodule.subset_span ⟨_, h𝓗 F hF G hG, rfl⟩), fun ⟨i, k⟩ => ?_⟩,
    by ext; simp [B, LinearMap.funLeft]⟩
  have e : ∑ F ∈ 𝓕, ∑ G ∈ 𝓖, c F * d G * (F i * G k) = (∑ F ∈ 𝓕, c F * F i) * ∑ G ∈ 𝓖, d G * G k := by
    simp only [sum_mul_sum, mul_mul_mul_comm]
  simp only [ofInt_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, e] at hc hd ⊢
  specialize hc i; specialize hd k
  generalize ∑ F ∈ 𝓕, c F * F i = u at *
  generalize ∑ G ∈ 𝓖, d G * G k = u' at *
  rw [show Y i * Z k - u * u' = (Y i - u) * Z k + (Z k - u') * Y i + -((Y i - u) * (Z k - u')) by ring]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_neg, abs_mul]
  linarith [mul_le_mul hc (bZ k) (abs_nonneg _) hε, mul_le_mul hd (bY i) (abs_nonneg _) hε',
    mul_le_mul hc hd (abs_nonneg _) hε]

end GaussianFoundations.Seed
