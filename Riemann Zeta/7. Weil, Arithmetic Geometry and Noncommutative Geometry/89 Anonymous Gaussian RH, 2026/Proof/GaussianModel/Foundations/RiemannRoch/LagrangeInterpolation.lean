-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Resolutions

noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
variable {ι : Type} [Finite ι] {ε v w x : ℝ} (Ω : Tower) {d : ℕ → Finset ℕ}

/-- `.range ((Ω.P n).count w)`, as used in `RiemannRochFamily.Tower.seg_anti`, `RiemannRochFamily.Tower.wide_seg`. -/
def seg (w : ℝ) (n : ℕ) : Finset ℕ := .range ((Ω.P n).count w)

/-- `.Ico ((Ω.P n).count w) ((Ω.P n).count x)`, as used in `RiemannRochFamily.Tower.arc_subset`, `RiemannRochFamily.Tower.tendsto_arc`. -/
def arc (w x : ℝ) (n : ℕ) : Finset ℕ := .Ico ((Ω.P n).count w) ((Ω.P n).count x)

/-- Predicate for lagrange interpolation used in `RiemannRochFamily.Tower.Wide.le`, `RiemannRochFamily.Tower.wide_seg`. -/
def Wide (d : ℕ → Finset ℕ) (w : ℝ) : Prop := Tendsto (fun n => Ω.s n - (d n).card * Ω.D n) 𝓤ₙ (𝓝 w)

theorem count_anti (l : x ≤ w) (n) : (Ω.P n).count w ≤ (Ω.P n).count x := by have := Ω.D_pos n; unfold Stage.count; gcongr
theorem seg_union (l : x ≤ w) (n) : Ω.seg w n ∪ Ω.arc w x n = Ω.seg x n := by have := Ω.count_anti l n; ext; simp [seg, arc]; omega
theorem seg_anti (l : x ≤ w) (n) : Ω.seg w n ⊆ Ω.seg x n := Ω.seg_union l n ▸ Finset.subset_union_left
theorem arc_subset (n) : Ω.arc w x n ⊆ Ω.seg x n := by intro; simp [seg, arc]
theorem seg_disjoint (l : v ≤ w) (n) : Disjoint (Ω.seg w n) (Ω.arc v x n) := by
  have := Ω.count_anti l n; simp [Finset.disjoint_left, seg, arc]; omega

theorem wide_seg (w) : Ω.Wide (Ω.seg w) w := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using Ω.tendsto_D.const_add w) ?_ (.of_forall fun n => ?_)
  · filter_upwards [Ω.tendsto_s.eventually_ge_atTop w] with n l
    rw [seg, Finset.card_range, Stage.count]
    linarith [(le_div_iff₀ (Ω.D_pos n)).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 l) (Ω.D_pos n).le))]
  · rw [seg, Finset.card_range, Stage.count]
    linarith [(div_lt_iff₀ (Ω.D_pos n)).1 (Nat.lt_floor_add_one ((Ω.s n - w) / Ω.D n))]

theorem tendsto_arc (l : x ≤ w) : Tendsto (fun n => (Ω.arc w x n).card * Ω.D n) 𝓤ₙ (𝓝 (w - x)) :=
  (Tendsto.sub (Ω.wide_seg w) (Ω.wide_seg x)).congr fun n => by simp [seg, arc, Nat.cast_sub (Ω.count_anti l n)]; ring

theorem wide_union (l : x ≤ v) (l' : v ≤ w) : Ω.Wide (fun n => Ω.seg w n ∪ Ω.arc v x n) (w - (v - x)) :=
  (Tendsto.sub (Ω.wide_seg w) (Ω.tendsto_arc l)).congr fun n => by rw [Finset.card_union_of_disjoint (Ω.seg_disjoint l' n)]; push_cast; ring

/-- Construction for lagrange interpolation used in `RiemannRochFamily.Tower.on_cuts`, `RiemannRochFamily.Tower.val_cuts`. -/
def cuts (d : ℕ → Finset ℕ) : Ω.Seq Unit := fun n => (d n).inf (Ω.P n).K

/-- Construction for lagrange interpolation used in `RiemannRochFamily.Tower.on_plus`, `RiemannRochFamily.Tower.slopes_plus`. -/
def plus (d : ℕ → Finset ℕ) : Ω.Seq Unit := fun n => step ⊥ ((d n).inf (Ω.P n).I) (Ω.c n * (stageTolerance n - (d n).card * Ω.D n))

theorem isBundle_finset_inf (n) (d : Finset ℕ) : Bdl (d.inf (Ω.P n).I) := Bdl.finsetInf fun i _ => (Ω.P n).isBundle_I i
theorem slopes_inf (n) (d : Finset ℕ) : SlopesLe 0 (d.inf (Ω.P n).I) ⊤ (Ω.c n * Ω.M n) := by
  simpa using SlopesLe.finsetInf (s := d) (fun i _ => (Ω.P n).slopes_I i) fun i _ => isSubbundlePair_top ((Ω.P n).isBundle_I i)
theorem slopes_pow (n) (d : Finset ℕ) : SlopesLe 0 ((d.inf (Ω.P n).I).pow ι) ⊤ (Ω.c n * (2 * Ω.M n)) :=
  pow_top (L := Ω.L n) (κ := ι) ▸ (alike_pow ι (isSubbundlePair_top (Ω.isBundle_finset_inf n d))).le ((Ω.slopes_inf n d).mono (by nlinarith [Ω.c_pos n, Ω.M_pos n]))
theorem subq_plus_inf (n) : IsSubbundlePair (Ω.plus d n) ((d n).inf (Ω.P n).I) := subquotient_step_right (isSubbundlePair_bot (Ω.isBundle_finset_inf ..)) _
theorem on_plus {n S} (h : On S ((d n).inf (Ω.P n).I)) : On S (Ω.plus d n) := on_step (isSubbundlePair_bot (Ω.isBundle_finset_inf ..)) (by simp) h _
theorem slopes_plus (n) : SlopesLe 0 (Ω.plus d n) ((d n).inf (Ω.P n).I) (Ω.c n * (stageTolerance n - (d n).card * Ω.D n)) :=
  slopesLe_step (isSubbundlePair_bot (Ω.isBundle_finset_inf ..)) _

theorem neutral_cuts (d n) : Neutral (Ω.cuts d n) := Neutral.finsetInf fun i _ => (Ω.P n).neutral_K i
theorem on_cuts (d n) : On Ω.S (Ω.cuts d n) := Class.finsetInf _ fun i _ => Ω.on_K n i
theorem K₀_le_cuts (d n) : (Ω.P n).K₀ ≤ Ω.cuts d n := Finset.le_inf fun i _ => (Ω.P n).K₀_le i
theorem cod_K₀ (n) : Ω.cod (Ω.P n).K₀ ≤ Ω.s n + stageTolerance n := by rw [cod, div_le_iff₀' (Ω.u_pos n)]; simpa using (Ω.P n).rk_K₀

theorem cod_cuts_le {n} (l : (d n).card * Ω.D n ≤ 2 * Ω.s n) : Ω.cod (Ω.cuts d n) ≤ (d n).card * Ω.D n + 2 * stageTolerance n := by
  grw [← gap_top, cuts, gap_finsetInf, Finset.sum_le_card_nsmul _ _ _ fun i _ => (Ω.gap_top _).le.trans (Ω.cod_K n i), nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right l (div_nonneg (tolerance_pos₂ n).le (Ω.s_pos n).le)
  rw [mul_assoc 2, mul_div_cancel₀ _ (Ω.s_pos n).ne'] at this; linarith

variable {Ω} {X : Ω.Seq ι}

theorem Wide.le (t : Ω.Wide d w) : ∀ᶠ n in 𝓤ₙ, (d n).card * Ω.D n ≤ 2 * Ω.s n := by
  filter_upwards [Tendsto.eventually_const_le (sub_one_lt w) t, Ω.tendsto_s.eventually_ge_atTop (1 - w)] with n _ _; linarith

section
variable (l : ∀ᶠ n in 𝓤ₙ, (d n).card * Ω.D n ≤ 2 * Ω.s n)
include l

theorem val_cuts : Ω.Val (Ω.cuts d) fun n => (d n).inf (Ω.P n).I := Val.finsetInf Ω.val_K l

theorem Val.le_cod (h : Ω.Val X fun n => ((d n).inf (Ω.P n).I).pow ι) (p : 0 < ε) :
    ∀ᶠ n in 𝓤ₙ, Nat.card ι * min ((d n).card * Ω.D n) (Ω.s n) ≤ Ω.cod (X n) + ε := by
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (8 * Nat.card ι + 1 : ℝ)
  choose e sub card using fun n => Infinite.exists_superset_card_eq (d n) _ (le_max_left _ (Ω.seg (-3 * δ) n).card)
  have ev : ∀ᶠ n in 𝓤ₙ, (e n).card * Ω.D n ≤ 2 * Ω.s n ∧ (e n \ d n).card * Ω.D n ≤ 2 * Ω.s n ∧ stageTolerance n - (e n).card * Ω.D n ≤ -Ω.s n - δ ∧
      (e n \ d n).card * Ω.D n + min ((d n).card * Ω.D n) (Ω.s n) + 4 * stageTolerance n ≤ Ω.s n + 8 * δ := by
    filter_upwards [l, Ω.wide_seg (-3 * δ) (Icc_mem_nhds (a := -4 * δ) (b := -2 * δ) (by linarith) (by linarith)),
      tendsto_tolerance.eventually_le_const p, Ω.tendsto_s.eventually_ge_atTop (4 * δ)] with n l ⟨a, b⟩ t s
    have z : 0 ≤ (d n).card * Ω.D n := mul_nonneg (by simp) (Ω.D_pos n).le
    rw [Finset.cast_card_sdiff (sub n), sub_mul, card, Nat.cast_max, max_mul_of_nonneg _ _ (Ω.D_pos n).le]
    dsimp only at a b
    generalize (d n).card * Ω.D n = x, (Ω.seg (-3 * δ) n).card * Ω.D n = y at *
    clear card sub h small; grind
  simp only [eventually_and] at ev
  have v := (h.inf ((val_cuts ev.2.1).pow ι)).mono (G' := fun n => ((e n).inf (Ω.P n).I).pow ι) (fun n => Class.pow _ ((Ω.along e).off n))
    fun n => by rw [← pow_inf, ← Finset.inf_union, Finset.union_sdiff_of_subset (sub n)]
  have v := v.of_slopes (fun n => (Ω.subq_plus_inf n).pow ι) (fun n => Class.pow _ (Ω.on_plus ((Ω.along e).off n))) p
    (fun n => Ω.slopes_pow n _)
    (ev.2.2.1.mono fun n l => (alike_pow ι (Ω.subq_plus_inf n)).le ((Ω.slopes_plus n).mono (mul_le_mul_of_nonneg_left l (Ω.c_pos n).le)))
  filter_upwards [ev.1, ev.2.1, ev.2.2.2, v.negl.small 0 p] with n a b c ρ
  have k := Ω.le_cod (Q := ⊥) (H := Ω.s n - stageTolerance n) (v.neutral n) (by simpa using v.indep n) (by simpa using (Ω.P n).le_hull)
  simp only [pow_bot, sup_bot_eq, rk_pow] at k
  have g := (Ω.gap_eq_inf (X n) ((Ω.cuts (fun n => e n \ d n) n).pow ι)).symm.trans (Ω.gap_eq_sup ..)
  rw [cod_pow] at g
  have r : Ω.s n * rk (Ω.plus e n) ≤ stageTolerance n := (Ω.P n).block _ a
  linear_combination k + g + ρ + small.le + Ω.cod_nonneg (X n ⊔ (Ω.cuts (fun n => e n \ d n) n).pow ι) + (Nat.card ι : ℝ) *
    (Ω.cod_cuts_le (d := fun n => e n \ d n) b + c + r +
      mul_nonneg (rk_nonneg (Ω.plus e n)) (tolerance_pos₂ n).le)

theorem cod_cuts_le_min : ∀ᶠ n in 𝓤ₙ, Ω.cod (Ω.cuts d n) ≤ min ((d n).card * Ω.D n) (Ω.s n) + 2 * stageTolerance n := l.mono fun n l => by
  rw [← min_add_add_right]; exact le_min (Ω.cod_cuts_le l) (by linarith [Ω.cod_anti (Ω.K₀_le_cuts d n), Ω.cod_K₀ n, tolerance_pos₂ n])

theorem tendsto_cod_cuts : Tendsto (fun n => Ω.cod (Ω.cuts d n) - min ((d n).card * Ω.D n) (Ω.s n)) 𝓤ₙ (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  filter_upwards [cod_cuts_le_min l, ((val_cuts l).pow Unit).le_cod l (half_pos p), tendsto_tolerance.eventually_lt_const (half_pos p)] with n a b c
  simp only [Nat.card_unique, Nat.cast_one, pow_unit] at b
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem Val.near_cuts (h : Ω.Val X fun n => ((d n).inf (Ω.P n).I).pow ι) : Ω.Near X fun n => (Ω.cuts d n).pow ι := by
  refine tendsto_zero (fun _ => Ω.gap_nonneg ..) fun ε p => ?_
  filter_upwards [((h.sup ((val_cuts l).pow ι)).mono h.off (by simp)).le_cod l (half_pos p),
    ((tendsto_cod_cuts l).const_mul (Nat.card ι : ℝ)).eventually_le_const (u := ε / 2) (by linarith)] with n a b
  rw [gap_eq_sup, cod_pow]; linarith

end

theorem Wide.cod (t : Ω.Wide d w) : Tendsto (fun n => Ω.s n - Ω.cod (Ω.cuts d n)) 𝓤ₙ (𝓝 (max w 0)) :=
  sub_zero (max w 0) ▸ ((Tendsto.max t (tendsto_const_nhds (x := 0))).sub (tendsto_cod_cuts t.le)).congr fun n => by grind

theorem Wide.gap (t : Ω.Wide d w) : Tendsto (fun n => Ω.gap (Ω.cuts d n) (Ω.P n).K₀) 𝓤ₙ (𝓝 (max w 0)) := by
  have : Tendsto (fun n => Ω.s n - Ω.cod (Ω.P n).K₀) 𝓤ₙ (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_tolerance.neg) (by simpa using (Ω.wide_seg 0).cod)
      (fun n => by dsimp only; linarith [Ω.cod_K₀ n]) fun n => sub_le_sub_left (Ω.cod_anti (Ω.K₀_le_cuts (Ω.seg 0) n)) _
  simpa [gap_eq_inf, Ω.K₀_le_cuts] using t.cod.sub this

theorem Wide.near (t : Ω.Wide d w) (l : w ≤ 0) : Ω.Near (Ω.cuts d) fun n => (Ω.P n).K₀ := by simpa [Near, l] using t.gap

variable (Ω)

/-- `Ω.cuts (Ω.seg w)`, as used in `RiemannRochFamily.Tower.basis_le`, `RiemannRochFamily.Tower.near_span`. -/
abbrev SegmentCutSequence (w : ℝ) : Ω.Seq Unit := Ω.cuts (Ω.seg w)

theorem Tn_le_Tn_of_le (l : x ≤ w) (n) : Ω.SegmentCutSequence x n ≤ Ω.SegmentCutSequence w n := Finset.inf_mono (Ω.seg_anti l n)

/-- Construction for lagrange interpolation used in `RiemannRochFamily.Tower.basis_le`, `RiemannRochFamily.Tower.cod_basis`. -/
def basis (j : ℕ) : Ω.Seq Unit := Ω.cuts fun n => Ω.seg (j + 1) n ∪ Ω.arc j 0 n

theorem E_eq (n) : (Ω.P n).E = Ω.cuts (Ω.arc 0 (-1)) n := rfl
theorem basis_le (j : ℕ) (n) : Ω.basis j n ≤ Ω.SegmentCutSequence (j + 1) n := by simp only [basis, cuts, Finset.inf_union, inf_le_left]

theorem cod_basis (j) : Tendsto (fun n => Ω.s n - Ω.cod (Ω.basis j n)) 𝓤ₙ (𝓝 1) := by
  simpa [basis] using (Ω.wide_union (w := j + 1) j.cast_nonneg (by simp)).cod

theorem cod_E : Tendsto (fun n => Ω.cod (Ω.P n).E) 𝓤ₙ (𝓝 1) := by
  have t := Ω.tendsto_arc (x := -1) (w := 0) (by simp)
  refine Tendsto.congr' ?_ (by simpa using (tendsto_cod_cuts (degree_le t)).add t)
  filter_upwards [t.eventually_le_const (u := 2) (by simp), Ω.tendsto_s.eventually_ge_atTop 2] with n a b
  simp [E_eq, a.trans b]

theorem basis_inf_E (j : ℕ) (n) : Ω.basis j n ⊓ (Ω.P n).E = Ω.cuts (fun n => Ω.seg (j + 1) n ∪ Ω.arc j (-1) n) n := by
  simp only [basis, E_eq, cuts, ← Finset.inf_union, Finset.union_assoc, arc]
  rw [Finset.Ico_union_Ico_eq_Ico (Ω.count_anti (by simp) n) (Ω.count_anti (by simp) n)]

theorem near_inf_E (j) : Ω.Near (fun n => Ω.basis j n ⊓ (Ω.P n).E) fun n => (Ω.P n).K₀ := by
  simp only [basis_inf_E]; exact (Ω.wide_union (le_trans (by simp) j.cast_nonneg) (by simp)).near (by simp)

theorem near_sup_E (j) : Ω.Near (fun _ => ⊤) fun n => Ω.basis j n ⊔ (Ω.P n).E := by
  have := (Ω.cod_E.sub (Ω.cod_basis j)).add (Ω.wide_union (x := -1) (w := j + 1) (le_trans (by simp) j.cast_nonneg) (by simp)).cod
  simp only [← basis_inf_E, sub_neg_eq_add, sub_self, max_self, add_zero] at this
  exact this.congr fun n => by rw [gap_top]; linarith [Ω.gap_eq_sup (Ω.basis j n) (Ω.P n).E, Ω.gap_eq_inf (Ω.basis j n) (Ω.P n).E]

theorem near_span (k : ℕ) : Ω.Near (Ω.SegmentCutSequence k) fun n => (Finset.range k).sup (Ω.basis · n) ⊔ (Ω.P n).K₀ := by
  induction k with
  | zero => simpa using (Ω.wide_seg 0).near le_rfl
  | succ k ih =>
    refine .trans ?_ (((Near.refl (Ω.basis k)).sup ih).mono (fun _ => le_rfl) fun n => by rw [Finset.range_add_one, Finset.sup_insert, sup_assoc])
    have := (((Ω.wide_seg (k + 1)).cod.sub (Ω.wide_seg k).cod).sub (Ω.cod_basis k)).add (Ω.wide_seg 0).cod
    rw [show max (k + 1 : ℝ) 0 - max (k : ℝ) 0 - 1 + max 0 0 = 0 by rw [max_eq_left (by positivity)]; simp] at this
    refine this.congr fun n => ?_
    have e : Ω.basis k n ⊓ Ω.SegmentCutSequence k n = Ω.SegmentCutSequence 0 n := by
      simp only [basis, cuts, ← Finset.inf_union]
      rw [Finset.union_right_comm, Finset.union_eq_right.2 (Ω.seg_anti (by simp) n), Ω.seg_union (by simp)]
    rw [gap_eq_inf, Nat.cast_succ, inf_of_le_right (sup_le (Ω.basis_le k n) (Ω.Tn_le_Tn_of_le (by simp) n))]
    linarith [Ω.gap_eq_sup (Ω.basis k n) (Ω.SegmentCutSequence k n), e ▸ Ω.gap_eq_inf (Ω.basis k n) (Ω.SegmentCutSequence k n)]

end GaussianFoundations.RiemannRochFamily.Tower
