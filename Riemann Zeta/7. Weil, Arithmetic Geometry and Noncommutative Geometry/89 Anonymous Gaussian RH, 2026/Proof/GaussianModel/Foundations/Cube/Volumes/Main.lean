import GaussianModel.Foundations.Cube.Volumes.SwapDisplacement

noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix Topology MeasureTheory Set GaussianFoundations.Cost

variable {K A s P : Type} [Field K] [Ring A] [DecidableEq s] [Fintype s] [Fintype P]
  {𝒞 : ComplexityMeasureFamily K} {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {ε : ℝ} {x : MatFun (Lam A s)}

variable (s 𝒞) in
theorem scales (hv : Φ.Covers v) (p) (hε : 0 < ε) : Scales s 𝒞 Φ (v p) ε fun j => τ j * ε :=
  ⟨hv.bounded p, hε, fun j => mul_pos (τ_pos j) hε, fun j a b h => by rwa [mul_div_mul_left _ _ (τ_pos j).ne'],
    fun j => cost_one_le_constant 𝒞 Φ hv j p (mul_pos (τ_pos j) hε)⟩

theorem exists_places (hv : Φ.Covers v) (hε : 0 < ε) (hx : x ∈ volumes₀ s 𝒞 Φ) :
    ∃ w : P → MatFun (Lam A s), (∀ p, w p ∈ volumes s 𝒞 Φ (v p) fun j => τ j * ε) ∧
      ∀ m : Mx (Lam A s), Full m.m → Fintype.card P * x m.m ≤ ∑ p, w p m.m := by
  have S (p) := scales s 𝒞 hv p hε
  obtain ⟨w, hw, h⟩ := minimax (isCompact_univ_pi fun p => (S p).isCompact)
    (convex_pi fun _ _ => convex_volumes _ _ _ _)
    (univ_pi_nonempty_iff.2 fun p => ((S p).exists_max (mergeRow A ∅ 0)).imp fun _ => And.left)
    (fun (m : {m : Mx (Lam A s) // Full m.m}) w => ∑ p, w p m.1.m - Fintype.card P * x m.1.m)
    (fun m => (continuous_finsetSum _ fun p _ => (continuous_at _).comp (continuous_apply p)).sub continuous_const)
    (fun m a b t => by
      change ∑ p, ((1 - t) * a p m.1.m + t * b p m.1.m) - _ = _
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring)
    (fun m n => ⟨⟨⟨fromBlocks m.1.m 0 0 n.1.m⟩, full_add m.2 n.2⟩, fun w hw => by
      simp only [fun p => ((S p).isVolume (hw p trivial)).add _ _ m.2 n.2,
        ((scales₀ s 𝒞 Φ).isVolume hx).add _ _ m.2 n.2, Finset.sum_add_distrib]; ring⟩)
    fun ⟨m, hm⟩ => by
      choose w hw l _ using fun p => (S p).exists_max m.m
      obtain ⟨y, -, l₀, le⟩ := (scales₀ s 𝒞 Φ).exists_max m.m
      refine ⟨w, fun p _ => hw p, sub_nonneg.2 ?_⟩
      grw [le x hx]
      refine le_of_tendsto_of_tendsto' (l₀.const_mul _) (tendsto_finsetSum _ fun p _ => l p) fun j => ?_
      simp only [zoom_eq hm, ← Finset.sum_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (τ_pos j).le
      simpa [mul_sub] using 𝒞.product Φ s j v _ (m.m.map (magnusAuxiliaryRingMap (τ j))) hv (mul_pos (τ_pos j) hε)
  exact ⟨w, fun p => hw p trivial, fun m hm => sub_nonneg.1 (h ⟨m, hm⟩)⟩

theorem exists_above {v} (S : Scales s 𝒞 Φ v ε fun j => τ j * ε) (hx : x ∈ volumes s 𝒞 Φ v fun j => τ j * ε) :
    ∃ y ∈ volumes₀ s 𝒞 Φ, ∀ (m : Mx (Lam A s)) (b : m.ι → ℝ), Full m.m → (∀ i, 0 ≤ b i) →
      (∀ i k, m.m i k ∈ sized s Φ v (b i)) → x m.m ≤ y m.m + ε * ∑ i, b i := by
  have S₀ := scales₀ s 𝒞 Φ
  obtain ⟨y, hy, h⟩ := minimax S₀.isCompact (convex_volumes _ _ _ _)
    ((S₀.exists_max (mergeRow A ∅ 0)).imp fun _ => And.left)
    (fun (m : Σ m : Mx (Lam A s), {b : m.ι → ℝ // Full m.m ∧ (∀ i, 0 ≤ b i) ∧ ∀ i k, m.m i k ∈ sized s Φ v (b i)}) y =>
      y m.1.m + ε * ∑ i, m.2.1 i - x m.1.m)
    (fun m => ((continuous_at _).add continuous_const).sub continuous_const)
    (fun m a b t => by simp only [combo_apply]; ring)
    (fun ⟨m, b, hm, b0, hb⟩ ⟨n, c, hn, c0, hc⟩ => ⟨⟨⟨fromBlocks m.m 0 0 n.m⟩, Sum.elim b c, full_add hm hn,
      by simp [b0, c0], by simp [hb, hc]⟩, fun y hy => by
      simp [(S.isVolume hx).add _ _ hm hn, (S₀.isVolume hy).add _ _ hm hn]; ring⟩)
    fun ⟨m, b, hm, b0, hb⟩ => by
      obtain ⟨w, -, l, le⟩ := S.exists_max m.m
      obtain ⟨y, hy, l₀, -⟩ := S₀.exists_max (.of fun i k => shift A s (-(ε * b i)) * m.m i k)
      refine ⟨y, hy, sub_nonneg.2 <| ((le x hx).trans (le_of_tendsto_of_tendsto' l l₀ fun j => ?_)).trans ?_⟩
      · rw [zoom_eq hm, zoom_eq (full_rows hm _)]
        refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (τ_pos j).le
        convert 𝒞.compare Φ s j v _ (m.m.map (magnusAuxiliaryRingMap (τ j))) b S.bounded (S.pos' j) b0
          fun i k => magnification_mem_sized _ (hb i k) using 2
        exact Matrix.ext (by simp [mul_assoc])
      · simp [(S₀.isVolume hy).rows _ _ hm, Finset.mul_sum]
  exact ⟨y, hy, fun m b hm b0 hb => sub_nonneg.1 (h ⟨m, b, hm, b0, hb⟩)⟩

theorem exists_volAt (hv : Φ.Covers v) (hx : x ∈ volumes₀ s 𝒞 Φ)
    (short : ∀ y : P → MatFun (Lam A s), (∀ p, y p ∈ volumes₀ s 𝒞 Φ) →
      (∀ m : Mx (Lam A s), Full m.m → (∀ i k, m.m i k ∈ shorts A s) → Fintype.card P * x m.m ≤ ∑ p, y p m.m) →
      ∀ p (m : Mx (Lam A s)), Full m.m → (∀ i k, m.m i k ∈ shorts A s) → y p m.m = x m.m)
    (all : ∀ y : P → MatFun (Lam A s), (∀ p, y p ∈ volumes₀ s 𝒞 Φ) →
      (∀ m : Mx (Lam A s), Full m.m → Fintype.card P * x m.m ≤ ∑ p, y p m.m) →
      ∀ p (m : Mx (Lam A s)), Full m.m → y p m.m = x m.m)
    {C D} (hC : Tails 𝒞 C) (hD : ∀ Z, δ x Z = D * Z.card) : Nonempty (Volumes s Φ v C D) := by
  classical
  choose! w hw mean using fun ε (hε : 0 < ε) => exists_places hv hε hx
  choose! y hy above using fun ε (hε : 0 < ε) p => exists_above (scales s 𝒞 hv p hε) (hw ε hε p)
  refine ⟨x, fun p ε => w ε p, (scales₀ s 𝒞 Φ).isVolume hx, fun p ε hε => (scales s 𝒞 hv p hε).isVolume (hw ε hε p),
    fun z a => volume_tail hC hx z, hD, fun m ε hε => mean ε hε ⟨m⟩, fun m p ε hε hm hs => ?_, fun m p hm => ?_⟩
  · have le (p) (m : Mx (Lam A s)) (hm : Full m.m) (hs : ∀ i k, m.m i k ∈ shorts A s) : w ε p m.m ≤ y ε p m.m := by
      simpa using above ε hε p m 0 hm (fun _ => le_rfl) fun i k => short_sized (hs i k)
    have := short (y ε) (hy ε hε) fun m hm hs => (mean ε hε m hm).trans (Finset.sum_le_sum fun p _ => le p m hm hs)
    exact eq_of_mean (fun p => (le p ⟨m⟩ hm hs).trans (this p ⟨m⟩ hm hs).le) (mean ε hε ⟨m⟩ hm) p
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have pos : ∀ᶠ ε in (U : Filter ℝ), 0 < ε := hU self_mem_nhdsWithin
  choose z hz l using fun p => (scales₀ s 𝒞 Φ).isCompact.ultrafilter_le_nhds' (U.map (y · p))
    (Ultrafilter.mem_map.2 (pos.mono fun ε hε => hy ε hε p))
  have up (m : Mx (Lam A s)) (hm : Full m.m) (p) :
      ∃ u : ℝ → ℝ, Tendsto u U (𝓝 (z p m.m)) ∧ ∀ ε > 0, w ε p m.m ≤ u ε := by
    obtain ⟨b, b0, hb⟩ := ((eventually_ge_atTop 0).and
      (eventually_all.2 fun i => eventually_all.2 fun k => eventually_sized (hv.bounded p) (m.m i k))).exists
    refine ⟨_, ?_, fun ε hε => above ε hε p m (fun _ => b) hm (fun _ => b0) hb⟩
    have l : Tendsto (y · p) U (𝓝 (z p)) := l p
    simpa using (((continuous_at m.m).tendsto _).comp l).add
      ((tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds)).mul_const (∑ _ : m.ι, b))
  choose u lu le using up
  have eq := all z hz fun m hm => ge_of_tendsto (tendsto_finsetSum _ fun p _ => lu m hm p)
    (pos.mono fun ε hε => (mean ε hε m hm).trans (Finset.sum_le_sum fun p _ => le m hm p ε hε))
  have lu (p) : Tendsto (u ⟨m⟩ hm p) U (𝓝 (x m)) := eq p ⟨m⟩ hm ▸ lu ⟨m⟩ hm p
  have low := (lu p).sub ((tendsto_finsetSum .univ fun p _ => lu p).sub_const (Fintype.card P * x m))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_self, sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low (lu p) (pos.mono fun ε hε => ?_) (pos.mono (le ⟨m⟩ hm p))
  have := Finset.single_le_sum (fun p _ => sub_nonneg.2 (le ⟨m⟩ hm p ε hε)) (Finset.mem_univ p)
  rw [Finset.sum_sub_distrib] at this
  linarith [mean ε hε ⟨m⟩ hm]

theorem exists_volumes {A' : Type} [Ring A'] {Φ' : Coeffs K A'} (hU : Φ.U = Φ'.U) (hN : Φ.N = Φ'.N)
    (hv : Φ.Covers v) {l : ℕ} (hs : Fintype.card s = 4 ^ l) {C} (hC : Tails 𝒞 C) :
    Nonempty (Volumes s Φ v C (sSup (ratios 𝒞 Φ'))) := by
  have cV := (scales₀ s 𝒞 Φ).isCompact
  obtain ⟨co, int, -⟩ := δ_continuous 𝒞 Φ (.univ : Finset s)
  let V := volumes₀ s 𝒞 Φ ∩ (δ · .univ) ⁻¹' Ici (sSup (ratios 𝒞 Φ') * Fintype.card s)
  have c : IsCompact V := cV.of_isClosed_subset (co.preimage_isClosed_of_isClosed cV.isClosed isClosed_Ici) inter_subset_left
  let I := {m : Mx (Lam A s) // Full m.m ∧ ∀ i k, m.m i k ∈ shorts A s}
  obtain ⟨x₁, h₁, e₁⟩ := exists_extreme P c (exists_long hU.symm hN.symm hs) (fun (m : I) w => w m.1.m)
    fun _ => continuous_at _
  obtain ⟨x, ⟨⟨hx, long⟩, same⟩, e⟩ := exists_extreme P (V := V ∩ ⋂ m : I, {w | w m.1.m = x₁ m.1.m})
    (c.inter_right (isClosed_iInter fun _ => isClosed_eq (continuous_at _) continuous_const))
    ⟨x₁, h₁, mem_iInter.2 fun _ => rfl⟩ (fun (m : {m : Mx (Lam A s) // Full m.m}) w => w m.1.m) fun _ => continuous_at _
  replace same (m : I) : x m.1.m = x₁ m.1.m := mem_iInter.1 same m
  replace long : _ ≤ δ x .univ := long
  have short (y : P → MatFun (Lam A s)) (hy : ∀ p, y p ∈ volumes₀ s 𝒞 Φ)
      (h : ∀ m : I, Fintype.card P * x m.1.m ≤ ∑ p, y p m.1.m) : ∀ p (m : I), y p m.1.m = x₁ m.1.m := by
    refine e₁ y (fun p => ⟨hy p, (eq_of_mean (fun p => δ_le hU hN (hy p) .univ) ?_ p).ge⟩) fun m => same m ▸ h m
    grw [Finset.card_univ, long]
    unfold δ
    rw [← integral_const_mul, ← integral_finsetSum _ fun p _ => int _ (hy p)]
    exact integral_mono ((int x hx).const_mul _) (integrable_finsetSum _ fun p _ => int _ (hy p)) fun a =>
      h ⟨⟨mergeRow A .univ a⟩, full_mergeRow _ _, fun _ => Bool.forall_bool.2 ⟨one_mem _, Subring.subset_closure ⟨_, _, rfl⟩⟩⟩
  refine exists_volAt hv hx (fun y hy h p m a b => (short y hy (fun m => h _ m.2.1 m.2.2) p ⟨m, a, b⟩).trans
    (same ⟨m, a, b⟩).symm) (fun y hy h p m hm => e y (fun p => ?_) (fun m => h _ m.2) p ⟨m, hm⟩) hC fun Z => ?_
  · have := short y hy (fun m => h _ m.2.1) p
    refine ⟨⟨hy p, long.trans_eq (congrArg _ (funext fun a => ?_))⟩, mem_iInter.2 this⟩
    let m : I := ⟨⟨mergeRow A .univ a⟩, full_mergeRow _ _, fun _ =>
      Bool.forall_bool.2 ⟨one_mem _, Subring.subset_closure ⟨_, _, rfl⟩⟩⟩
    exact (same m).trans (this m).symm
  · have := δ_symmDiff hx Z Zᶜ
    rw [symmDiff_compl_self, Finset.top_eq_univ] at this
    rw [← Z.card_add_card_compl, Nat.cast_add] at long
    linarith [δ_le hU hN hx Z, δ_le hU hN hx Zᶜ]

end CubeVolumes

open CubeVolumes GaussianFoundations.Cost in
theorem hasVolumes {K : Type} [Field K] (𝒞 : ComplexityMeasureFamily K) : HasVolumes K := by
  intro U N
  obtain ⟨C, hC⟩ := exists_tails 𝒞
  by_cases h : ∃ (A : Type) (_ : Ring A) (Φ : Coeffs K A), Φ.U = U ∧ Φ.N = N
  · obtain ⟨A', _, Φ', rfl, rfl⟩ := h
    exact ⟨C, _, ratios_pos 𝒞 Φ', fun A _ Φ s _ _ P _ v hU hN hv ⟨l, hs⟩ => exists_volumes hU hN hv hs hC⟩
  · exact ⟨C, 1, one_pos, fun A _ Φ s _ _ P _ v hU hN => (h ⟨A, _, Φ, hU, hN⟩).elim⟩

end GaussianFoundations.Cube
