-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.BoxSymmetries
import GaussianModel.Foundations.Graphs.Boxes.SliceFormulas
import GaussianModel.Foundations.Graphs.Boxes.Sorting
import GaussianModel.Foundations.Graphs.Boxes.LevelLimits
import GaussianModel.Foundations.Graphs.Boxes.BumpSymmetry
import GaussianModel.Foundations.Graphs.Basic
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Quantile

noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology Set Metric
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {y : c.Point}
  {T : Set Site} {g : ℕ → Equiv.Perm Site} {t : ℝ} {φ' φ : Z → ℝ}

variable (c) in
omit [RegularDivisors L] in
theorem exists_code_copies : ∃ (T : Set Site) (g : ℕ → Equiv.Perm Site), Copies c.σ.sites T g ∧ On T c.B := by
  obtain ⟨T, l, n, o⟩ := On.exists_countable c.off_B
  obtain ⟨g, C, -⟩ := exists_copies ℕ c.σ.countable n n (subset_compl_iff_disjoint_left.1 l)
  exact ⟨T, g, C, o⟩

omit [RegularDivisors L] in
theorem lies_meet (o : On T c.B) (y : c.Point) (z z') : Lies T (y.meet z z') :=
  (Lies T).sup (lies_sheaf (c.on_tr z o)) (lies_sheaf (y.on (c.on_tr z' o)))

section
variable (C : Copies c.σ.sites T g) (o : On T c.B)
include C o

omit [RegularDivisors L] in
theorem presents_meet (z z' : Z) (m r) : Presents (fun y : c.Point => copies g (y.meet z z') m r) (fun y => copies g (y.meet z' z) m r)
    fun k => copies g (sheaf ((c.σ.Γ k (sheaf (c.tr z c.B))).map (out k 1)) ⊔ (sheaf (c.tr z' c.B)).pow (Fin k)) m r := by
  have h i z : Letter c (perm (g i) (c.tr z c.B)) :=
    ⟨Constants.expr_perm _ (c.expr_tr z c.expr_B), On.compl (On.image (c.on_tr z o) _) (C.shared i)⟩
  refine Presents.sorted (F := fun i y => move (g i) (y.meet z z')) (F' := fun i y => move (g i) (y.meet z' z))
    (G := fun i k => move (g i) (sheaf ((c.σ.Γ k (sheaf (c.tr z c.B))).map (out k 1)) ⊔ (sheaf (c.tr z' c.B)).pow (Fin k))) (fun i => ?_) m r
  convert ((Presents.second (h i z)).sup_inf (.first (h i z'))).1 using 1 <;> funext x
  · simp [Curve.Point.meet]
  · simp [Curve.Point.meet, sup_comm]
  · rw [Pi.sup_apply, ← move_sheaf (g i) (c.tr z c.B), c.σ.Γ_move _ _ (C.fix i)]; simp

omit [RegularDivisors L] in
theorem tendsTo_meet (f : y.Fine) (l : c.S.t₁ < t) {z z' : Z} {J} (e : y.graph (fun σ => Z.exp z * c.S.q t (z * σ * z'⁻¹)) =ᵐ[volume] J) :
    TendsTo (fun m => copies g (y.meet z z') m ⌈(1 - t - Vanishing.margin m) * m⌉₊) J :=
  have h := Vanishing.tendsTo_sorted (separate_copies C (lies_meet o y z z')) ((f.corank_meet_le z z').trans_lt l)
  have e := (f.quantile_meet l z z').trans e
  ⟨h.1.congr e, h.2.trans_eq e, h.3, by simpa only [lenMod_congr e] using h.4, integral_congr_ae e ▸ h.5⟩

theorem volume_levels : ∀ᶠ y : c.Point in c.generic, ∀ φ' φ, IsProfile φ' → IsProfile φ → ∀ κ > 0,
    volume {t ∈ Ioo c.S.t₁ c.S.γ | ∃ χ, IsProfile χ ∧ χ ≤ φ' ∧ χ ≤ c.S.q t ∧ κ < y.Λ (c.S.q t) χ φ} ≤
      .ofReal (excMod (y.graph φ) c.B (y c.B) * (∫ σ, φ' σ) / κ) := by
  filter_upwards [c.fine, Presents.lower fun n : ℕ × ℕ => presents_meet C o 1 1 n.1 n.2] with y f low φ' φ p' p κ hκ
  have r' := f.regular p'
  have oV k := c.σ.vanLaws.on k (y.graph φ)
  have nV k := neutral_van (c := c) k (y.graph φ)
  have lies := lies_meet o y 1 1
  let X k := (c.σ.Γ k (sheaf c.B)).map (out k 1)
  let e k := slack (y.graph φ') g (y.meet 1 1) (c.σ.van k (y.graph φ)) (X k)
  have sum k m : ∑ i ∈ .range m, e k m (i + 1) ≤ m * (excMod (y.graph φ) c.B (y c.B) * ∫ σ, φ' σ) := by
    refine (sum_slack_le C (oV k) lies (nV k).1 r'.integrable r'.nonneg (N := c.σ.van k (y.graph φ) ⊔ (y c.B).pow _)
      (Bdl.map (c.finiteHeight_of_const (c.σ.const_Γ ..))) (Bdl.sup (nV k).1 (Bdl.pow (y.isBundle_point_apply _))) ?_ m).trans ?_
    · rw [sheaf_sup (nV k) (Neutral.pow (y.neutral _)), sheaf_pow (y.isBundle_point_apply _)]; gcongr; simp [Curve.Point.meet]
    have := p'.integral_nonneg
    grw [deg_graph f p', ← exc_sections_le_excMod (f.regular p) (Constants.regular_of_expr c.expr_B) (c.isBundle_of_expr c.expr_B) c.off_B (y.const _) (y.on c.off_B) k,
      ← excess_map_le₃ (out k 1) (c.σ.Γ k _), Lin.Sub.map_sup]
    gcongr
    exacts [map_le_iff.2 (left_le_comap_out ..), map_le_iff.2 fun x m => by simpa [out] using m]
  refine fatou (l := atTop) (P := fun m : ℕ => (· + Vanishing.margin m) ⁻¹' {t ∈ Ico 0 1 | ∀ᶠ k in atTop, κ ≤ e k m ⌈(1 - t) * m⌉₊})
    ((eventually_gt_atTop 0).mono fun m hm => (measure_preimage_add_right ..).trans_le <| fatou (l := atTop)
      (.of_forall fun k => markov hm hκ (fun i l => slack_nonneg C (oV k) r'.integrable l _) (sum k m)) (.of_forall fun t h => h.2.mono fun k l => ⟨h.1, l⟩))
    (.of_forall fun t ⟨ht, χ, q, l', l, big⟩ => ?_)
  have P := c.S.isProfile_q ht.1
  have r := f.regular q
  have hε := half_pos (sub_pos.2 big)
  filter_upwards [low (fun m => (m, ⌈(1 - t - Vanishing.margin m) * m⌉₊)) (c.graph (c.S.q t))
      ((c.fine.and (c.coe_graph P)).mono fun y h => tendsTo_meet C o h.1 ht.1 (by simpa using h.2.symm)) _ (y.graph φ) r (isPure_graph ..) _ hε,
    ((tendsTo_meet C o f ht.1 (z := 1) (z' := 1) (J := y.graph (c.S.q t)) (by simp)).lenMod.const_mul (∫ v, y.graph φ v)).eventually_le_const
      ((mul_zero _).trans_lt hε),
    (Vanishing.tendsto_margin.const_add t).eventually (Ico_mem_nhds (a := 1) (b := 0) (by linarith [c.S.t₁_pos, ht.1]) (by linarith [c.S.γ_le_one, ht.2]))]
    with m low small mem
  refine ⟨mem, low.mono fun k low => ?_⟩
  simp only [← sub_sub, c.tr_one, ← Λ_eq_boxLen f p] at low ⊢
  have hi : ⌈(1 - t - Vanishing.margin m) * m⌉₊ ≤ m := Nat.ceil_le.2 (mul_le_of_le_one_left m.cast_nonneg (by linarith [mem.1]))
  generalize ⌈(1 - t - Vanishing.margin m) * m⌉₊ = i at *
  have a := le_slack C (oV k) lies (nV k).1 r'.integrable r.integrable r.nonneg (y.graph_mono l') hi (X k)
  have b : copies g (sheaf (X k) ⊔ (sheaf c.B).pow (Fin k)) m i ≤ copies g (sheaf (X k) ⊔ (y.meet 1 1).pow (Fin k)) m i :=
    sorted_mono (fun _ _ => by gcongr; simp [Curve.Point.meet]) i
  have d := mul_le_mul (exc_van_le_integral (k := k) (f.regular p) ⊤) (lenMod_mono_left (f.regular P).integrable (.of_forall (y.graph_mono l))
    (copies g (y.meet 1 1) m i)) (lenMod_nonneg ..) (deg_nonneg (f.regular p))
  have b := lenMod_mono r.integrable (sup_le_sup_right b (sheaf (c.σ.van k (y.graph φ))))
  simp only [e, X] at a b ⊢
  linarith

end

theorem Settled.symmetric (s : Settled y) (l : c.S.t₁ < t) : Symmetric y.Λ (c.S.q t) := by
  obtain ⟨T, g, C, o⟩ := exists_code_copies c
  have P := c.S.isProfile_q l
  let q z z' σ := Z.exp z * c.S.q t (z * σ * z'⁻¹)
  have Q z z' : IsProfile (q z z') := (P.shift z').pullback z
  have lim z z' := (c.fine.and (c.coe_graph (Q z z'))).mono fun y h => tendsTo_meet C o h.1 l h.2.symm
  have le z z' {φ' φ} (p' : IsProfile φ') (p : IsProfile φ) : y.Λ (q z z') φ' φ ≤ y.Λ (q z' z) φ φ' := by
    obtain ⟨y', e, f, x⟩ := (s.2.and (c.fine.and (Presents.exchange (fun m => presents_meet C o z z' m _) (lim z z') (lim z' z)))).exists
    rw [← e _ _ _ (Q ..) p' p, ← e _ _ _ (Q ..) p p', Λ_eq_boxLen f p, Λ_eq_boxLen f p']
    exact x _ _ (f.regular p') (f.regular p) (isPure_graph ..)
  refine ⟨P, fun z φ' φ p' p => ?_⟩
  unfold Flow.shift Flow.pullback
  simpa [q] using (le 1 z p' p).antisymm (le z 1 p p')

theorem Settled.isEven (s : Settled y) : IsEven (ell y.Λ) := s.rules.isEven_of_q fun _ m => s.symmetric m.1

variable (c) in
theorem thin : ∀ᶠ y : c.Point in c.generic, ∃ C > 0, ∀ b > 0, ell y.Λ 1 1 b ≤ C * b * c.modulus c.B 1 (C * b) := by
  obtain ⟨T, g, C, o⟩ := exists_code_copies c
  obtain ⟨t₂, l₁, l⟩ := exists_between c.S.t₁_lt
  obtain ⟨t₃, l₂, l₃⟩ := exists_between l
  have A := c.alg_of_expr c.expr_B
  filter_upwards [eventually_generic_settled c, volume_levels C o, c.excMod_graph A A] with y s V E
  refine s.rules.thin_of_levels s.isEven (q := c.S.q) l₂ (c.S.q_one_pos (l₁.trans l₂) l₃) (c.S.q_one_pos l₁ l) (fun b h => c.modulus_nonneg A 1 h.le)
    (c.monotoneOn_modulus A 1) ((ae_continuousAt_q c.S 1).mono fun t h m => have l := l₁.trans m.1
      ⟨c.S.isProfile_q l, h l, c.S.q_anti l m.2.le 1, c.S.q_anti l₁ m.1.le 1⟩) fun b hb ω big => ?_
  have near := (Continuous.tendsto (f := fun σ => c.modulus c.B 1 b + dist (c.tr σ c.B) c.B / 2) (by fun_prop) 1).eventually_le_const (u := ω) (by simpa)
  filter_upwards [(eventually_ball_subset near).filter_mono nhdsWithin_le_nhds] with r near κ hκ
  have B := Piece.ball (1 : Z) r
  have H := c.S.q_nonneg t₂ 1
  refine le_trans (measure_mono ?_) ((V _ _ (B.ind H) (B.ind hb.le) κ hκ).trans ?_)
  · exact fun t ⟨m, a, h, k⟩ => ⟨⟨l₁.trans m.1, m.2.trans l₃⟩, _, B.ind h.1, ind_mono h.2, k⟩
  have E := E _ (B.ind hb.le) 1 1
  simp only [c.tr_one, Flow.exp_one, one_mul, div_one, inv_one, mul_one] at E
  rw [B.integral, mul_comm, E, mul_assoc _ b, ← B.integral (a := b * ω)]
  gcongr .ofReal (_ * ?_ / _)
  refine integral_mono_of_nonneg (.of_forall fun σ => integral_nonneg (c.drift_nonneg A (c.alg_tr _ A)))
    (B.ind (mul_nonneg hb.le ((c.modulus_nonneg A 1 hb.le).trans big.le))).2 (.of_forall fun σ => ?_)
  by_cases m : σ ∈ ball 1 r
  · simpa only [ind_of_mem m, one_mul, Curve.modulus, div_le_iff₀' hb] using (c.modulus_mul_le A 1 σ hb).trans (near m)
  · simp [ind, indicator_of_notMem m]

end GaussianFoundations.Boxes
