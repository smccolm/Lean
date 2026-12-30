-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Volumes.MaximumOfRanks

noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix Topology GaussianFoundations.Cost

variable {K A s ι κ : Type} [Field K] [Ring A] [DecidableEq s] [Fintype ι] [Fintype κ]

theorem continuous_at {Λ : Type} (m : Matrix ι κ Λ) : Continuous fun w : MatFun Λ => w m :=
  (continuous_apply m).comp <| (continuous_apply _).comp <| (continuous_apply _).comp <|
    (continuous_apply κ).comp <|
      continuous_apply (A := fun ι : Type => ∀ ⦃κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι κ Λ → ℝ) ι

theorem τ_le (j) : τ j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem tendsto_τ : Tendsto τ (hyperfilter ℕ) (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop.mono_left Nat.hyperfilter_le_atTop

theorem tendsto_slope (d : ℝ) : Tendsto (fun j => (1 - Real.exp (-(τ j * d))) / τ j) (hyperfilter ℕ) (𝓝 d) := by
  have := (((hasDerivAt_mul_const (x := 0) d).neg.exp).const_sub 1).tendsto_slope_zero_right.comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_τ, .of_forall τ_pos⟩)
  simpa [Function.comp_def, div_eq_inv_mul] using this

open Classical in
/-- Construction for compactness used in `Cube.CubeVolumes.zoom_eq`, `Cube.CubeVolumes.zoom_mono`. -/
def zoom (j : ℕ) (r : MatFun (Lam A s)) : MatFun (Lam A s) := fun ι _ _ _ m =>
  if Full m then (r (m.map (magnusAuxiliaryRingMap (τ j))) - Fintype.card ι) / τ j else 0

theorem zoom_eq {m : Matrix ι κ (Lam A s)} (h : Full m) (j r) :
    zoom j r m = (r (m.map (magnusAuxiliaryRingMap (τ j))) - Fintype.card ι) / τ j := ite_eq_left h

theorem zoom_mono (j) {r r' : MatFun (Lam A s)} (h : r ≤ r') (m : Matrix ι κ (Lam A s)) :
    zoom j r m ≤ zoom j r' m := by
  have := τ_pos j
  unfold zoom; split_ifs
  · gcongr; exact h _ _ _ _ _
  · rfl

theorem full_rows {m : Matrix ι κ (Lam A s)} (h : Full m) (d : ι → ℝ) :
    Full (.of fun i k => shift A s (d i) * m i k) := by
  classical
  obtain ⟨a, ha, e⟩ := full_iff.1 h
  refine full_iff.2 ⟨a * diagonal fun i => shift A s (-d i), fun k i => ?_, ?_⟩
  · rw [mul_diagonal]; exact mul_mem (ha _ _) (Subring.subset_closure ⟨1, 1, 1, _, rfl⟩)
  · rw [show (of fun i k => shift A s (d i) * m i k) = (diagonal fun i => shift A s (d i)) * m from
      Matrix.ext (by simp), Matrix.mul_assoc, ← Matrix.mul_assoc m, e]
    simp [← shift_add]

variable [Fintype s] (𝒞 : ComplexityMeasureFamily K) (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) (ε : ℝ) (e : ℕ → ℝ)

variable (s) in
/-- Conditions for compactness with fields including `bounded`, `pos`, `pos'`, `small`. See `Cube.CubeVolumes.scales₀`. -/
structure Scales : Prop where
  bounded : Φ.Bounded v
  pos : 0 < ε
  pos' (j) : 0 < e j
  small (j a b) : Φ.Small v a (b / ε) → Φ.Small v a (τ j * b / e j)
  one (j) : 1 ≤ 𝒞.cost Φ s j v (e j) (1 : Matrix Unit Unit (Lam A s))

variable (s) in
/-- Construction for compactness used in `Cube.CubeVolumes.Scales.isVolume_of_limit`, `Cube.CubeVolumes.volumes`. -/
def limits : Set (MatFun (Lam A s)) := {w | ∃ r : ℕ → MatFun (Lam A s), (∀ j, r j ∈ ranks s 𝒞 Φ j v (e j)) ∧
  Tendsto (fun j => zoom j (r j)) (hyperfilter ℕ) (𝓝 w)}

variable (s) in
/-- `closure (limits s 𝒞 Φ v e)`, as used in `Cube.CubeVolumes.convex_volumes`, `Cube.CubeVolumes.Scales.isVolume`. -/
def volumes : Set (MatFun (Lam A s)) := closure (limits s 𝒞 Φ v e)

variable (s) in
/-- Construction for compactness used in `Cube.CubeVolumes.δ_le`, `Cube.CubeVolumes.δ_symmDiff`. -/
abbrev volumes₀ := volumes s 𝒞 Φ (zero K) fun _ => 1

variable (s) in
theorem scales₀ : Scales s 𝒞 Φ (zero K) 1 fun _ => 1 :=
  ⟨bounded_zero Φ, one_pos, fun _ => one_pos, fun j a b h => by simpa using small_zero_mul h (τ_pos j).le,
    cost_one_le_maxRank_one 𝒞 Φ⟩

theorem convex_volumes : Convex ℝ (volumes s 𝒞 Φ v e) := by
  refine Convex.closure ?_
  rintro x ⟨r, hr, l⟩ y ⟨r', hr', l'⟩ a b ha hb h
  refine ⟨fun j => a • r j + b • r' j, fun j => convex_ranks _ _ _ _ _ (hr j) (hr' j) ha hb h,
    ((l.const_smul a).add (l'.const_smul b)).congr fun j => ?_⟩
  funext ι κ _ _ m
  obtain rfl : b = 1 - a := by linarith
  simp only [combo_apply, zoom]; split_ifs <;> ring

namespace Scales
variable {𝒞 Φ v ε e} (H : Scales s 𝒞 Φ v ε e)
include H

theorem gates_le : ∃ B ≥ 0, ∀ j, ∀ r ∈ ranks s 𝒞 Φ j v (e j), r (allGates A s) ≤ 1 + B * τ j := by
  obtain ⟨n, hn⟩ := allGates_le A s
  obtain ⟨C, -, hC⟩ := exists_tails 𝒞
  refine ⟨|n * C|, abs_nonneg _, fun j r h => (hn (δ := C * τ j) h.1 fun x => (h.2 _ _ _ _ _).trans ?_).trans ?_⟩
  · refine (𝒞.compare Φ s j v _ _ 0 H.bounded (H.pos' j) (fun _ => le_rfl) fun _ b => short_sized ?_).trans ?_
    · cases b
      exacts [one_mem _, Subring.subset_closure ⟨_, _, rfl⟩]
    · simpa [mergeRow] using hC Φ j x 0 le_rfl
  · have := τ_pos j
    rw [← mul_assoc]; gcongr; exact le_abs_self _

theorem between [DecidableEq ι] {m : Matrix ι κ (Lam A s)} (h : Full m) :
    ∃ c, ∀ j, Between (Φ.intLoc s v (e j)) (τ j * c) (m.map (magnusAuxiliaryRingMap (τ j))) :=
  ((orders H.bounded H.pos).between h).imp fun _ h j => h.magnusAuxiliaryRingMap fun _ => magnification_mem_intLoc (H.small j)

theorem exists_box : ∃ a b, ∀ j, ∀ r ∈ ranks s 𝒞 Φ j v (e j), zoom j r ∈ Set.Icc a b := by
  classical
  obtain ⟨B, B0, hB⟩ := H.gates_le
  have (m : Mx (Lam A s)) : ∃ a b, ∀ j, ∀ r ∈ ranks s 𝒞 Φ j v (e j), a ≤ zoom j r m.m ∧ zoom j r m.m ≤ b := by
    by_cases h : Full m.m; swap
    · exact ⟨0, 0, by simp [zoom, h]⟩
    obtain ⟨c, hc⟩ := H.between h
    refine ⟨Fintype.card m.ι * -c, Fintype.card m.ι * (Real.exp c * (1 + B) + B), fun j r hr => ?_⟩
    have t0 := τ_pos j; have t1 := τ_le j
    obtain ⟨l, u⟩ := (hr.1.bounds (hc j) (d := 0) fun _ => le_rfl).1
    rw [zoom_eq h, le_div_iff₀ t0, div_le_iff₀ t0]
    constructor
    · grw [← l, ← Real.add_one_le_exp]; linarith
    · have := convexOn_exp.2 (Set.mem_univ c) (Set.mem_univ 0) t0.le (sub_nonneg.2 t1) (by ring)
      have : Real.exp (τ j * c) ≤ τ j * Real.exp c + 1 := by simp at this; linarith
      grw [u, hB j r hr, this]
      have : 0 ≤ Fintype.card m.ι * Real.exp c * B * τ j := by positivity
      nlinarith
  choose a b h using this
  exact ⟨fun _ _ _ _ m => a ⟨m⟩, fun _ _ _ _ m => b ⟨m⟩, fun j r hr =>
    ⟨fun _ _ _ _ m => (h ⟨m⟩ j r hr).1, fun _ _ _ _ m => (h ⟨m⟩ j r hr).2⟩⟩

theorem isCompact : IsCompact (volumes s 𝒞 Φ v e) := by
  obtain ⟨a, b, h⟩ := H.exists_box
  exact (isCompact_Icc (a := a) (b := b)).closure_of_subset fun w ⟨r, hr, l⟩ =>
    isClosed_Icc.mem_of_tendsto l (.of_forall fun j => h j _ (hr j))

theorem exists_limit {r : ℕ → MatFun (Lam A s)} (hr : ∀ j, r j ∈ ranks s 𝒞 Φ j v (e j)) :
    ∃ w ∈ volumes s 𝒞 Φ v e, Tendsto (fun j => zoom j (r j)) (hyperfilter ℕ) (𝓝 w) := by
  obtain ⟨a, b, h⟩ := H.exists_box
  obtain ⟨w, -, l⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map fun j => zoom j (r j)) (Ultrafilter.mem_map.2 (univ_mem' fun j => h j _ (hr j)))
  exact ⟨w, subset_closure ⟨r, hr, l⟩, l⟩

theorem exists_max (m : Matrix ι κ (Lam A s)) : ∃ w ∈ volumes s 𝒞 Φ v e,
    Tendsto (fun j => zoom j (𝒞.cost Φ s j v (e j)) m) (hyperfilter ℕ) (𝓝 (w m)) ∧
      ∀ w' ∈ volumes s 𝒞 Φ v e, w' m ≤ w m := by
  choose r hr eq using fun j => exists_isRank (𝒞.isComplexityMeasure₂Cost Φ s j v _ H.bounded (H.pos' j))
    (orders H.bounded (H.pos' j)) (H.one j) (m.map (magnusAuxiliaryRingMap (τ j)))
  obtain ⟨w, hw, l⟩ := H.exists_limit hr
  have l : Tendsto (fun j => zoom j (𝒞.cost Φ s j v (e j)) m) (hyperfilter ℕ) (𝓝 (w m)) :=
    (((continuous_at m).tendsto w).comp l).congr fun j => by simp [zoom, eq]
  refine ⟨w, hw, l, le_on_closure (f := fun w : MatFun (Lam A s) => w m) (fun w' ⟨r, hr, l'⟩ => ?_)
    (continuous_at m).continuousOn continuousOn_const⟩
  exact le_of_tendsto_of_tendsto' (((continuous_at m).tendsto w').comp l') l fun j => zoom_mono j (hr j).2 m

theorem isVolume_of_limit {w} (hw : w ∈ limits s 𝒞 Φ v e) : IsVolume (Φ.int s v ε) (Φ.intLoc s v ε) w := by
  obtain ⟨r, hr, l⟩ := hw
  have L {ι κ : Type} [Fintype ι] [Fintype κ] {m : Matrix ι κ (Lam A s)} (h : Full m) :
      Tendsto (fun j => (r j (m.map (magnusAuxiliaryRingMap (τ j))) - Fintype.card ι) / τ j) (hyperfilter ℕ) (𝓝 (w m)) :=
    (((continuous_at m).tendsto w).comp l).congr fun j => zoom_eq h ..
  have rows {ι κ : Type} [Fintype ι] [Fintype κ] {m : Matrix ι κ (Lam A s)} (h : Full m) (d : ι → ℝ)
      (hd : ∀ i, 0 ≤ d i) : w m - w (.of fun i k => shift A s (d i) * m i k) = ∑ i, d i := by
    classical
    obtain ⟨B, -, hB⟩ := H.gates_le
    obtain ⟨c, hc⟩ := H.between h
    have b (j) := ((hr j).1.bounds (hc j) (d := fun i => τ j * d i) fun i => mul_nonneg (τ_pos j).le (hd i)).2
    have eq (j) : (of fun i k => shift A s (d i) * m i k).map (magnusAuxiliaryRingMap (τ j)) =
      of fun i k => shift A s (τ j * d i) * m.map (magnusAuxiliaryRingMap (τ j)) i k := Matrix.ext (by simp)
    have S := tendsto_finsetSum .univ fun i _ => tendsto_slope (d i)
    have l1 := (tendsto_τ.mul_const c).neg.rexp.mul S
    have l2 := ((tendsto_τ.mul_const c).rexp.mul ((tendsto_τ.const_mul B).const_add 1)).mul S
    simp only [zero_mul, mul_zero, add_zero, neg_zero, Real.exp_zero, one_mul, ← Finset.sum_div,
      ← mul_div_assoc] at l1 l2
    refine tendsto_nhds_unique ((L h).sub (L (full_rows h d)))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le l1 l2 (fun j => ?_) fun j => ?_) <;>
      simp only [← sub_div, sub_sub_sub_cancel_right, eq] <;> refine div_le_div_of_nonneg_right ?_ (τ_pos j).le
    · exact (b j).1
    · refine (b j).2.trans ?_
      gcongr
      · exact Finset.sum_nonneg fun i _ => by simpa using mul_nonneg (τ_pos j).le (hd i)
      · exact hB j _ (hr j)
  refine ⟨?_, fun f m c hf h h' => ?_, fun m a ha h h' => ?_, fun a x b ha hb h => ?_, fun a b ha hb => ?_,
    fun d m h => ?_⟩
  · exact tendsto_nhds_unique (L full_one) (by simp [(hr _).1.one])
  · refine le_of_tendsto_of_tendsto' (L h') (L h) fun j => div_le_div_of_nonneg_right ?_ (τ_pos j).le
    rw [Matrix.map_mul, c]
    exact sub_le_sub_right ((hr j).1.left _ _ fun _ _ => magnification_mem_int (H.small j) (hf _ _)) _
  · refine le_of_tendsto_of_tendsto' (L h') (L h) fun j => div_le_div_of_nonneg_right ?_ (τ_pos j).le
    rw [Matrix.map_mul]
    exact sub_le_sub_right ((hr j).1.right _ _ fun _ _ => magnification_mem_intLoc (H.small j) (ha _ _)) _
  · refine le_of_tendsto_of_tendsto' ((L ha).add (L hb)) (L h) fun j => ?_
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (τ_pos j).le
    rw [fromBlocks_map, Matrix.map_zero _ (map_zero _)]
    grw [← (hr j).1.tri]; simp; linarith
  · refine tendsto_nhds_unique (L (full_add ha hb)) (((L ha).add (L hb)).congr fun j => ?_)
    simp [fromBlocks_map, (hr j).1.add]; ring
  · obtain ⟨c, c0, hc⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (-d i))).exists
    have h1 := rows h (fun i => c + d i) fun i => by linarith [hc i]
    have h2 := rows (full_rows h d) (fun _ => c) fun _ => c0
    simp only [of_apply, ← mul_assoc, ← shift_add] at h2
    rw [Finset.sum_add_distrib] at h1; linarith

theorem isVolume {w} (hw : w ∈ volumes s 𝒞 Φ v e) : IsVolume (Φ.int s v ε) (Φ.intLoc s v ε) w := by
  have key {p : MatFun (Lam A s) → Prop} (c : IsClosed {w | p w})
      (h : ∀ w, IsVolume (Φ.int s v ε) (Φ.intLoc s v ε) w → p w) : p w :=
    closure_minimal (fun w hw => h w (H.isVolume_of_limit hw)) c hw
  exact ⟨key (isClosed_eq (continuous_at _) continuous_const) fun _ h => h.one,
    fun f m a b c d => key (isClosed_le (continuous_at _) (continuous_at _)) fun _ h => h.left f m a b c d,
    fun f m a b c => key (isClosed_le (continuous_at _) (continuous_at _)) fun _ h => h.right f m a b c,
    fun f x m a b c => key (isClosed_le ((continuous_at _).add (continuous_at _)) (continuous_at _))
      fun _ h => h.tri f x m a b c,
    fun f m a b => key (isClosed_eq (continuous_at _) ((continuous_at _).add (continuous_at _))) fun _ h => h.add f m a b,
    fun d m a => key (isClosed_eq (continuous_at _) ((continuous_at _).sub continuous_const)) fun _ h => h.rows d m a⟩

end Scales
end GaussianFoundations.Cube.CubeVolumes
