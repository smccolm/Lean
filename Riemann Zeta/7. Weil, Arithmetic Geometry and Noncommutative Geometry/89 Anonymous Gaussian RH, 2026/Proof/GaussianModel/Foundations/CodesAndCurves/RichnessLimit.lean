-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.CellsAndCentres
import GaussianModel.Foundations.Limit.Basic
import GaussianModel.Foundations.Sites.Supports

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Set
variable {Z : Flow} {ι α : Type} [Finite ι] {K : Set Z} {L' : Lin} [World L']

section
variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} [∀ n, World (L n)] {c C : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 L c L') {A Y : ∀ n, Z → (L n).Sub Unit}
  {A' : Z → L'.Sub Unit} {C' : ℝ}

theorem Shape.exists_limit {b : Shape Z} (h : ∀ n, b.Fits (C n * c n) (A n)) (t : Tendsto C 𝒰 (𝓝 C')) :
    ∃ A' : Z → L'.Sub Unit, (∀ z, Λ.To (A · z) (A' z)) ∧ b.Fits C' A' := by
  have l z n : ht (A n z) / c n ≤ C n * Z.exp z := (div_le_iff₀ (Λ.pos n)).2 (((h n).ht_le z).trans_eq (by ring))
  choose A' H using fun z => Λ.exists_lim (X := (A · z)) (.of_ht_le <|
    ((t.mul_const (Z.exp z)).eventually_le_const (lt_add_one _)).mono fun n e => ⟨(h n).bdl z, (l z n).trans e⟩)
  have B z := (H z).ht_le_of_tendsto (.of_forall fun n => ⟨(h n).bdl z, l z n⟩) (t.mul_const _)
  refine ⟨A', H, fun z => (on_iff b.countable).2 fun g hg => ?_, fun z => ?_, fun z z' => ?_, fun z => (B z).1, fun z => (B z).2⟩
  · exact ((Λ.to_perm g (H z)).congr (.of_forall fun n => On.fixed ((h n).on z) hg)).unique (H z)
  · exact tendsto_nhds_unique (H z).tendsto_rk (by simp [(h _).rk_eq])
  · exact tendsto_nhds_unique ((H z).tendsto_dist (H z')) (by simp [(h _).dist_eq])

theorem Shape.fits_limit {b : Shape Z} (h : ∀ n, b.Fits (C' * c n) (A n)) (H : ∀ z, Λ.To (A · z) (A' z)) : b.Fits C' A' := by
  obtain ⟨B, hB, f⟩ := b.exists_limit Λ h tendsto_const_nhds
  rwa [funext fun z => (H z).unique (hB z)]

theorem tendsto_lenDist {X Y : ∀ n, (L n).Sub ι} {X' Y'} (hX : Λ.To X X') (hY : Λ.To Y Y') {V : L'.Div} (p : 0 ≤ V) :
    Tendsto (fun n => lenDist (Λ.term n V) (X n) (Y n) / c n) 𝒰 (𝓝 (lenDist V X' Y')) := by
  by_cases e : ddeg V = 0
  · have p := Λ.div_nonneg_iff.1 p
    rw [lenDist, e, zero_mul]
    refine squeeze_zero (fun n => div_nonneg (lenDist_nonneg (p n) ..) (Λ.pos n).le)
      (fun n => div_le_div_of_nonneg_right (lenDist_le (p n) ..) (Λ.pos n).le) ?_
    simpa [e, mul_div_right_comm] using (Λ.tendsto_divisorDegree V).mul (hX.tendsto_dist hY)
  · simpa [lenDist, mul_div_right_comm] using (Λ.tendsto_divisorDegree V).mul (hX.tendsto_distAt hY e)

theorem Window.exists_limit (J : ∀ n, Window (L n) K) : ∃ J' : Window L' K, ∀ n S, Λ.term n (J'.part S) = c n • (J n).part S := by
  have p n S : 0 ≤ c n • (J n).part S := smul_nonneg (Λ.pos n).le ((J n).nonneg S)
  choose V h using fun S => Λ.exists_div (fun n => c n • (J n).part S) (C := 1) (.of_forall fun n => by
    rw [abs_of_nonneg (p n S)]; simpa [(Λ.pos n).ne', (J n).divisorDegree_part_univ] using divisor_degree_mono ((J n).mono (subset_univ S)))
  exact ⟨⟨V, fun S => Λ.div_nonneg_iff.2 fun n => h S n ▸ p n S, fun d => Λ.div_ext fun n => by simp [h, (J n).union d],
    fun d => Λ.div_ext fun n => by simpa [h] using smul_inf_smul (Λ.pos n).le (Λ.pos n).le ((J n).inf d),
    Λ.div_ext fun n => by simp [h, (J n).compl],
    tendsto_nhds_unique (Λ.tendsto_divisorDegree _) (by simp [h, (J _).divisorDegree_part_univ, (Λ.pos _).ne'])⟩, fun n S => h S n⟩

theorem exists_limit {b : Bounds Z} (hA : ∀ z, Λ.To (A · z) (A' z)) (hY : ∀ n, b.Fits (C n * c n) (Y n)) (t : Tendsto C 𝒰 (𝓝 0))
    (J : ∀ n, Window (L n) b.offsets)
    (H : ∀ ε > 0, ∀ z, ∀ η > ε, ∀ᶠ n in 𝒰, (J n).Crosses (b.depth ε * Z.exp z * c n) (A n z) (fun σ => Y n (z * σ)) η) :
    ∃ p : Probe b A', (∀ z, Λ.To (Y · z) (p.Y z)) ∧ ∀ n S, Λ.term n (p.part S) = c n • (J n).part S := by
  obtain ⟨Y', hY', f⟩ := b.exists_limit Λ hY t
  obtain ⟨J', hJ⟩ := Window.exists_limit Λ J
  refine ⟨⟨J', Y', f, fun {ε} e z q s r hr => ?_⟩, hY', hJ⟩
  have u := mul_pos (b.depth_pos e) (Z.exp_pos z)
  refine ge_of_tendsto (f := fun η => b.depth ε * Z.exp z * (η + r * ddeg (J'.part (q ⁻¹' s)))) (x := 𝓝[>] ε)
    (Continuous.continuousWithinAt (by fun_prop)) (eventually_nhdsWithin_of_forall fun η hη => ?_)
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum s fun τ _ => tendsto_lenDist Λ (hA z) (hY' _) (smul_nonneg u.le (J'.nonneg _)))
    ((((Λ.tendsto_divisorDegree _).const_mul r).const_add η).const_mul _) ((H ε e z η hη).mono fun n h => ?_)
  simp only [map_smul, hJ, smul_smul, ← Finset.sum_div, div_le_iff₀ (Λ.pos n)]
  refine (h q s r (by simpa only [f.dist_eq, (hY n).dist_eq] using hr)).trans_eq ?_
  simp [(Λ.pos n).ne']; ring

theorem Window.separate_limit {J : α → ∀ n, Window (L n) K} {J' : α → Window L' K}
    (h : ∀ i n S, Λ.term n ((J' i).part S) = c n • (J i n).part S)
    (d : Pairwise fun i j => ∀ᶠ n in 𝒰, ddeg ((J i n).part univ ⊓ (J j n).part univ) = 0) : Separate fun i => (J' i).part univ := by
  refine ⟨fun i => (J' i).nonneg _, fun i j e => tendsto_nhds_unique (Λ.tendsto_divisorDegree _) (tendsto_const_nhds.congr' ((d e).mono fun n e => ?_))⟩
  simp [h, smul_inf (Λ.pos n).le, e]

theorem Rich.limit {b : Bounds Z} {P : ∀ n, Class (L n)} (h : ∀ n, Rich b (P n) (A n)) {ξ : ℕ → ℝ} (hc : ∀ n, c n = Real.exp (ξ n))
    (H : ∀ z, Λ.To (fun n => A n (z * Z.real (ξ n))) (A' z)) : Rich b (Λ.cls P) A' := by
  refine ⟨b.fits_limit Λ (A := fun n z => A n (z * Z.real (ξ n))) (fun n => by simpa [hc] using (h n).translate (Z.real (ξ n))) H, ?_⟩
  choose p hP sep using fun n => (h n).probes
  choose p' hY hJ using fun i => exists_limit Λ (b := b) (A := fun n z => A n (z * Z.real (ξ n))) H
    (Y := fun n z => (p n i).Y (z * Z.real (ξ n))) (fun n => by simpa using (p n i).fits.translate₀ _) tendsto_const_nhds
    (fun n => (p n i).toWindow) fun ε e z η l => .of_forall fun n => by
      simpa [hc, mul_assoc, Z.real_comm] using ((p n i).crosses e (z * Z.real (ξ n))).mono (mul_pos (b.depth_pos e) (Z.exp_pos _)).le l.le
  exact ⟨p', fun i z => ⟨_, hY i z, fun n => hP ..⟩, Window.separate_limit Λ hJ fun i j e => .of_forall fun n => (sep n).inf e⟩

end

variable {L : Lin} [World L] {b : Bounds Z} {A : Z → L.Sub Unit} {P Q : Class L} (φ : Ext L L')

theorem Rich.mono (h : Rich b P A) (l : P ≤ Q) : Rich b Q A := ⟨h.1, h.probes.imp fun _ h => ⟨fun i z => l (h.1 i z), h.2⟩⟩
theorem Rich.neutral (h : Rich b P A) : Rich b Neutral A := ⟨h.1, h.probes.imp fun p h => ⟨fun i => (p i).fits.neutral, h.2⟩⟩

theorem ext_div_inf (V V' : L.Div) : φ.div (V ⊓ V') = φ.div V ⊓ φ.div V' :=
  neg_injective (by rw [← map_neg, neg_inf, neg_inf, φ.div_sup, map_neg, map_neg])

theorem ext_div_nonneg {V : L.Div} (h : 0 ≤ V) : 0 ≤ φ.div V := by rw [← sup_eq_left.2 h, φ.div_sup, map_zero]; exact le_sup_right

theorem ext_distAt (V : L.Div) (X Y : L.Sub ι) : distAt (φ.div V) (φ X) (φ Y) = distAt V X Y := by
  simp only [distAt, lenAt, ← φ.vol_eq, φ.divisorDegree_div, φ.rk_eq, φ.map_map, φ.map_prod]
  congr; ext1 (i | i) <;> simp

theorem Shape.Fits.map {b : Shape Z} {C : ℝ} (h : b.Fits C A) : b.Fits C fun z => φ (A z) :=
  ⟨fun z => (on_iff b.countable).2 fun g hg => by rw [← φ.map_perm, On.fixed (h.on z) hg], fun z => (φ.rk_eq _).trans (h.rk_eq z),
    fun z z' => (φ.dist_eq ..).trans (h.dist_eq z z'), fun z => φ.bdl_iff.2 (h.bdl z), fun z => (φ.ht_eq (h.bdl z)).trans_le (h.ht_le z)⟩

/-- Construction for richness limit used in `Probe.extend`. -/
def Window.map (J : Window L K) : Window L' K where
  part S := φ.div (J.part S)
  nonneg S := ext_div_nonneg φ (J.nonneg S)
  union h := by rw [J.union h, map_add]
  inf h := by rw [← ext_div_inf, J.inf h, map_zero]
  compl := by rw [J.compl, map_zero]
  divisorDegree_part_univ := by rw [φ.divisorDegree_div, J.divisorDegree_part_univ]

/-- Construction for richness limit in terms of `Flow`, `Lin`. -/
protected def extend (p : Probe b A) : Probe b fun z => φ (A z) :=
  ⟨p.toWindow.map φ, fun z => φ (p.Y z), p.fits.map φ, fun e z q s r => by
    simpa only [Window.map, lenDist, ← map_smul, ext_distAt, φ.divisorDegree_div, φ.dist_eq] using p.crosses e z q s r⟩

theorem Rich.map (h : Rich b P A) {Q : Class L'} (l : ∀ X : L.Sub Unit, P X → Q (φ X)) : Rich b Q fun z => φ (A z) :=
  have ⟨p, hP, sep⟩ := h.probes
  ⟨h.1.map φ, fun i => (p i).extend φ, fun i z => l _ (hP i z), fun _ => Window.nonneg _ _, fun i j e => by
    simpa only [Probe.extend, Window.map, ← ext_div_inf, φ.divisorDegree_div] using sep.inf e⟩

end GaussianFoundations.Probe
