-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.Ideals

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement Filter Topology
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {W W' : C} {ι κ P : Type} [Finite ι] [Finite κ] {L : Lin} [Ranked L]

/-- Structure for degrees from charts with fields `spec`, `rk_eq`. See `Bridge.Chart.hasDeg`. -/
structure Chart (L : Lin) [Ranked L] (W : C) extends Hom (lin W) L where
  spec : Spectator W
  rk_eq {ι : Type} [Finite ι] (X : SumSubobject W ι) : rk (toFun X) = rnk X

instance : CoeFun (Chart L W) fun _ => ∀ {ι : Type} [Finite ι], SumSubobject W ι → L.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩
attribute [simp] Chart.rk_eq

variable (τ : Twists C P) {D E : ι → DivisorGroup P} {N M : DivisorGroup P} {X Z B : SumSubobject W ι}

namespace Chart
variable (c : Chart L W)

/-- Predicate for degrees from charts used in `Bridge.Chart.HasDeg.mono`, `Bridge.Atlas.exists_le`. -/
def ExtendsBySpectator (c' : Chart L W') : Prop :=
  ∃ (S : C) (f : S ⊗ W ⟶ W'), Spectator S ∧ IsIso f ∧ ∀ {ι : Type} [Finite ι] (X : SumSubobject W ι), c' (push f (up S X)) = c X

theorem sat_iff : Sat X B ↔ X ≤ B ∧ ∀ Z ≤ B, c Z ≤ c X → Z ≤ X :=
  ⟨fun s => ⟨s.le, fun Z l h => s.le_of_null l (by rw [← c.rk_eq, ← c.rk_eq, c.map_sup, sup_eq_left.2 h])⟩, fun h => ⟨h.1, fun Z l l' r => by
    rw [l.antisymm (h.2 Z l' (eq_of_le_of_rk_le (c.mono l) (by simp [r])).ge)]⟩⟩

theorem le_of_sat (s : Sat X B) (l : Z ≤ B) (h : c Z ≤ c X) : Z ≤ X := (c.sat_iff.1 s).2 Z l h

theorem map_act (h : 0 ≤ N) : c (act (ideal τ N) X) = c X :=
  eq_of_le_of_rk_le (c.mono (act_le ..)) (by simp [subobjectRank_act c.spec.bundle, size_ideal τ h])

theorem chart_ambient_eq_top (h : ∀ i, D i ≤ N) : c (amb W τ D N) = ⊤ := by
  simp only [amb, lat, box, c.map_inter, c.map_comap, c.map_act τ (sub_nonneg.2 (h _))]; ext; simp

theorem exists_sat (h : ∀ i, D i ≤ N) (Z : SumSubobject W ι) : ∃ X, Sat X (amb W τ D N) ∧ c X = c Z := by
  obtain ⟨X, l, r, s⟩ := Bridge.exists_sat (inf_le_right : Z ⊓ amb W τ D N ≤ _)
  exact ⟨X, s, by rw [← eq_of_le_of_rk_le (c.mono l) (by simp only [c.rk_eq, r, le_rfl]), c.map_inf, c.chart_ambient_eq_top τ h, inf_top_eq]⟩

theorem sat_inf_ker (c : Chart L W) (s : Sat X B) (f : Mat ι κ) : Sat (X ⊓ ker f) B := c.sat_iff.2 ⟨inf_le_left.trans s.le, fun Z l h => by
  rw [c.map_inf, le_inf_iff] at h
  exact le_inf (c.le_of_sat s l h.1) (map_le_iff.1 (c.le_of_sat (sat_bot c.spec.bundle ⊤) le_top (by rw [c.map_map, map_le_iff, ← c.map_comap]; exact h.2)))⟩

/-- Predicate for degrees from charts used in `Bridge.Chart.hasDeg`, `Bridge.Chart.HasDeg.mono`. -/
def HasDeg (D : ι → DivisorGroup P) (Y : L.Sub ι) (d : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∃ X, Sat X (amb W τ D N) ∧ c X = Y ∧ d = dgr X + rnk X * dd N

theorem hasDeg (h : ∀ i, D i ≤ N) (s : Sat X (amb W τ D N)) : c.HasDeg τ D (c X) (dgr X + rnk X * dd N) :=
  (eventually_ge_atTop N).mono fun M l => ⟨_, act_ideal_ambient (W := W) τ h l ▸ s.act c.spec.bundle _, c.map_act τ (sub_nonneg.2 l), by
    simp [subobjectRank_act c.spec.bundle, degree_act₂ c.spec.bundle, size_ideal τ (sub_nonneg.2 l)]; ring⟩

variable {c τ} {c' : Chart L W'} {Y : L.Sub ι} {d d' : ℝ}

theorem HasDeg.unique (h : c.HasDeg τ D Y d) (k : c.HasDeg τ D Y d') : d = d' := by
  obtain ⟨N, ⟨X, s, rfl, rfl⟩, Z, s', e, rfl⟩ := (h.and k).exists
  rw [(c.le_of_sat s s'.le e.le).antisymm (c.le_of_sat s' s.le e.ge)]

theorem HasDeg.mono (h : c.HasDeg τ D Y d) (l : c.ExtendsBySpectator c') : c'.HasDeg τ D Y d := by
  obtain ⟨S, f, sp, _, e⟩ := l
  refine Eventually.mono h fun N ⟨X, s, h, k⟩ => ⟨_, ?_, (e X).trans h, by simp [subobjectRank_up sp c.spec.bundle, degree_up₂ sp c.spec.bundle, k]⟩
  rw [amb, ← push_lat f, ← up_lat]; exact (s.times sp.bundle c.spec.bundle ⊤).push f

end Chart

variable (C L) in
/-- Structure for degrees from charts with fields `Mem`, `directed`, `cover`. See `Bridge.Atlas.cover₂`. -/
structure Atlas where
  /-- Field of `Atlas` used by `Bridge.Atlas.cover₂`, `Bridge.Atlas.exists_le`. -/
  Mem {W : C} : Chart L W → Prop
  directed {W W' : C} {c : Chart L W} {c' : Chart L W'} : Mem c → Mem c' → ∃ (V : C) (d : Chart L V), Mem d ∧ c.ExtendsBySpectator d ∧ c'.ExtendsBySpectator d
  cover {ι : Type} [Finite ι] (Y : L.Sub ι) : ∃ (W : C) (c : Chart L W) (X : SumSubobject W ι), Mem c ∧ c X = Y

namespace Atlas
variable (𝒜 : Atlas C L) {c : Chart L W}

omit [SymmetricCategory C] [Rules C] in
theorem exists_le (m : 𝒜.Mem c) (Y : L.Sub ι) : ∃ (V : C) (d : Chart L V) (X : SumSubobject V ι), 𝒜.Mem d ∧ c.ExtendsBySpectator d ∧ d X = Y := by
  obtain ⟨_, c', X, m', rfl⟩ := 𝒜.cover Y
  obtain ⟨V, d, m, l, _, _, -, -, e⟩ := 𝒜.directed m m'
  exact ⟨V, d, _, m, l, e X⟩

theorem cover₂ (Y : L.Sub ι) (Y' : L.Sub κ) {E : κ → DivisorGroup P} (h : ∀ i, D i ≤ N) (k : ∀ i, E i ≤ N) : ∃ (W : C) (c : Chart L W), 𝒜.Mem c ∧
    (∃ X, Sat X (amb W τ D N) ∧ c X = Y) ∧ ∃ X, Sat X (amb W τ E N) ∧ c X = Y' := by
  obtain ⟨_, c, X, m, rfl⟩ := 𝒜.cover Y
  obtain ⟨V, d, X', m, ⟨_, _, -, -, e⟩, rfl⟩ := 𝒜.exists_le m Y'
  exact ⟨V, d, m, e X ▸ d.exists_sat τ h _, d.exists_sat τ k _⟩

theorem cover_sat (Y : L.Sub ι) (h : ∀ i, D i ≤ N) : ∃ (W : C) (c : Chart L W), 𝒜.Mem c ∧ ∃ X, Sat X (amb W τ D N) ∧ c X = Y := by
  obtain ⟨W, c, m, h, -⟩ := 𝒜.cover₂ τ Y Y h h; exact ⟨W, c, m, h⟩

/-- Construction for degrees from charts used in `Bridge.Atlas.chartDegree_add`, `Bridge.Atlas.deg_eq`. -/
def chartDegree (D : ι → DivisorGroup P) (Y : L.Sub ι) : ℝ := Classical.epsilon fun d => ∃ (W : C) (c : Chart L W), 𝒜.Mem c ∧ c.HasDeg τ D Y d

theorem atlasDegree_chart_of_sat (m : 𝒜.Mem c) (h : ∀ i, D i ≤ N) (s : Sat X (amb W τ D N)) : 𝒜.chartDegree τ D (c X) = dgr X + rnk X * dd N := by
  obtain ⟨_, c', m', k⟩ := Classical.epsilon_spec (p := fun d => ∃ (W : C) (c' : Chart L W), 𝒜.Mem c' ∧ c'.HasDeg τ D (c X) d)
    ⟨_, W, c, m, c.hasDeg τ h s⟩
  obtain ⟨_, d, -, l, l'⟩ := 𝒜.directed m m'
  exact (k.mono l').unique ((c.hasDeg τ h s).mono l)

theorem atlasDegree_zero_chart_of_sat (m : 𝒜.Mem c) (s : Sat X ⊤) : 𝒜.chartDegree τ (fun _ => 0) (c X) = dgr X := by
  simpa using 𝒜.atlasDegree_chart_of_sat τ m (fun _ : ι => le_refl 0) (X := X) (by rwa [ambient_self_eq_top])

theorem le_atlasDegree_chart (m : 𝒜.Mem c) (h : ∀ i, D i ≤ N) (l : X ≤ amb W τ D N) : dgr X + rnk X * dd N ≤ 𝒜.chartDegree τ D (c X) := by
  obtain ⟨Z, l, r, s⟩ := exists_sat l
  rw [eq_of_le_of_rk_le (c.mono l) (by simp [r]), 𝒜.atlasDegree_chart_of_sat τ m h s, r]; linarith [dgr_le_of_le_of_rnk_le l r.le]

theorem atlasDegree_zero_nonpos (Y : L.Sub ι) : 𝒜.chartDegree τ (fun _ => 0) Y ≤ 0 := by
  obtain ⟨W, c, m, X, s, rfl⟩ := 𝒜.cover_sat τ Y fun _ => le_refl 0
  rw [𝒜.atlasDegree_zero_chart_of_sat τ m (by simpa using s)]; exact dgr_nonpos_of_isConstant c.spec.const X

theorem atlasDegree_zero_chart_eq_zero (m : 𝒜.Mem c) (h : dgr X = 0) : 𝒜.chartDegree τ (fun _ => 0) (c X) = 0 :=
  (𝒜.atlasDegree_zero_nonpos τ _).antisymm (by simpa [h] using 𝒜.le_atlasDegree_chart τ m (fun _ : ι => le_refl 0) (X := X))

theorem chartDegree_add (D : ι → DivisorGroup P) (M) (Y : L.Sub ι) : 𝒜.chartDegree τ (fun i => D i + M) Y = 𝒜.chartDegree τ D Y + rk Y * dd M := by
  obtain ⟨N, h⟩ := exists_bound D
  obtain ⟨W, c, m, X, s, rfl⟩ := 𝒜.cover_sat τ Y h
  rw [𝒜.atlasDegree_chart_of_sat τ m h s, 𝒜.atlasDegree_chart_of_sat τ m (N := N + M) (by simpa using h) (by simpa [amb] using s)]; simp; ring

theorem atlasDegree_prod (D : ι → DivisorGroup P) (E : κ → DivisorGroup P) (Y Y') : 𝒜.chartDegree τ (Sum.elim D E) (.prod Y Y') = 𝒜.chartDegree τ D Y + 𝒜.chartDegree τ E Y' := by
  obtain ⟨N, b⟩ := exists_bound (Sum.elim D E)
  have h i : D i ≤ N := b (.inl i)
  have k i : E i ≤ N := b (.inr i)
  obtain ⟨W, c, m, ⟨X, s, rfl⟩, X', s', rfl⟩ := 𝒜.cover₂ τ Y Y' h k
  rw [← c.map_prod, 𝒜.atlasDegree_chart_of_sat τ m h s, 𝒜.atlasDegree_chart_of_sat τ m k s', 𝒜.atlasDegree_chart_of_sat τ m b]
  · simp; ring
  rw [ambient_sum_elim]
  exact c.sat_iff.2 ⟨prod_mono s.le s'.le, fun Z l e => le_inf
    (map_le_iff.1 (c.le_of_sat s (by simpa using map_mono .fst l) (by simpa using map_mono .fst e)))
    (map_le_iff.1 (c.le_of_sat s' (by simpa using map_mono .snd l) (by simpa using map_mono .snd e)))⟩

theorem atlasDegree_le_ker_add_map {f : Mat ι κ} {E} (i : f.Integral D E) (Y : L.Sub ι) : 𝒜.chartDegree τ D Y ≤ 𝒜.chartDegree τ D (Y ⊓ ker f) + 𝒜.chartDegree τ E (Y.map f) := by
  obtain ⟨N, b⟩ := exists_bound (Sum.elim D E)
  have h i : D i ≤ N := b (.inl i)
  have k i : E i ≤ N := b (.inr i)
  obtain ⟨W, c, m, X, s, rfl⟩ := 𝒜.cover_sat τ Y h
  have a := 𝒜.le_atlasDegree_chart τ m k (map_le_iff.2 (s.le.trans (ambient_le_comap_of_integral τ i k)))
  have e := 𝒜.atlasDegree_chart_of_sat τ m h (c.sat_inf_ker s f)
  simp only [c.map_map, c.map_inf, c.map_comap, c.map_bot] at a e
  rw [𝒜.atlasDegree_chart_of_sat τ m h s, ← size_exact rank f, ← size_exact degree f]; linarith

theorem atlasDegree_diagonal (N M : DivisorGroup P) :
    𝒜.chartDegree τ (Sum.elim (fun _ => N) fun _ => M) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = dd (N ⊓ M) := by
  obtain ⟨W, c, -, m, -⟩ := 𝒜.cover (⊤ : L.Sub Unit)
  obtain ⟨K, h, k⟩ := exists_ge_ge N M
  let T (N) : SumSubobject W Unit := act (ideal τ (K - N)) ⊤
  have t {N} (l : N ≤ K) : dgr (T N) + rnk (T N) * dd K = dd N := by
    simp [T, subobjectRank_act c.spec.bundle, degree_act₂ c.spec.bundle, size_ideal τ (sub_nonneg.2 l), c.spec.rank, c.spec.degree]
  have s : T N ⊔ T M = T (N ⊔ M) := by simp only [T, ← sup_act, ← ideal_inf τ (sub_nonneg.2 h) (sub_nonneg.2 k), sub_sup]
  let D : Unit ⊕ Unit → DivisorGroup P := Sum.elim (fun _ => N) fun _ => M
  have b : ∀ i, D i ≤ K := by simp [D, h, k]
  have e χ [Adds χ] : size χ (amb W τ D K ⊓ ker (.fst - .snd)) = size χ (T N) + size χ (T M) - size χ (T (N ⊔ M)) := by
    rw [← size_modular, s, add_sub_cancel_left]
    refine size_map χ (f := .pair 1 1) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm (map_le_iff.2 fun x h => ?_) fun x h => ?_)
    · exact ⟨mem_box.2 (by rintro (_ | _) <;> simp only [Mat.pair_app, Mat.one_app]; exacts [h.1, h.2]), by simp⟩
    · have e : x (.inl ()) = x (.inr ()) := by simpa [sub_eq_zero] using congrFun h.2 ()
      exact ⟨fun _ => x (.inl ()), ⟨mem_box.1 h.1 (.inl ()), e ▸ mem_box.1 h.1 (.inr ())⟩, by simp [funext_iff, e]⟩
  have a := 𝒜.atlasDegree_chart_of_sat τ m b (c.sat_inf_ker (c.sat_iff.2 ⟨le_rfl, fun _ l _ => l⟩) (.fst - .snd))
  simp only [c.map_inf, c.map_comap, c.map_bot, c.chart_ambient_eq_top τ b, top_inf_eq, e] at a
  have := congrArg dd (inf_add_sup N M)
  rw [map_add, map_add] at this
  linarith [t h, t k, t (sup_le h k)]

theorem atlasDegree_sub_mono (l : D ≤ E) {Y' Y : L.Sub ι} (l' : Y' ≤ Y) : 𝒜.chartDegree τ D Y - 𝒜.chartDegree τ D Y' ≤ 𝒜.chartDegree τ E Y - 𝒜.chartDegree τ E Y' := by
  obtain ⟨N, k⟩ := exists_bound E
  have h i := (l i).trans (k i)
  obtain ⟨W, c, m, ⟨X, s, rfl⟩, X', s', rfl⟩ := 𝒜.cover₂ τ Y Y' h k
  have b : amb W τ D N ≤ amb W τ E N := by simpa using ambient_le_comap_of_integral τ (W := W) (f := 1) (D := D) (fun i x h => by simpa using h i (l i)) k
  have a := 𝒜.le_atlasDegree_chart τ m k (sup_le (s.le.trans b) s'.le)
  have a' := 𝒜.le_atlasDegree_chart τ m h (inf_le_left.trans s.le : X ⊓ X' ≤ _)
  rw [c.map_sup, sup_eq_left.2 l'] at a; rw [c.map_inf, inf_eq_right.2 l'] at a'
  rw [𝒜.atlasDegree_chart_of_sat τ m h s, 𝒜.atlasDegree_chart_of_sat τ m k s']
  linarith [size_modular degree X X', congrArg (· * dd N) (size_modular rank X X')]

theorem continuous_vol (D : ι → DivisorGroup P) : Continuous fun Y : L.Sub ι => 𝒜.chartDegree τ D Y - 𝒜.chartDegree τ (fun _ => 0) Y := by
  obtain ⟨⟨N, h⟩, M, k⟩ := And.intro (exists_bound D) (Finite.exists_ge D)
  set v := fun Y : L.Sub ι => 𝒜.chartDegree τ D Y - 𝒜.chartDegree τ (fun _ => 0) Y
  have e := 𝒜.chartDegree_add τ fun _ : ι => 0
  simp only [zero_add] at e
  have key {Y' Y} (l : Y' ≤ Y) : dist (v Y) (v Y') ≤ (|dd N| + |dd M|) * (rk Y - rk Y') := by
    have a := 𝒜.atlasDegree_sub_mono τ h l; have b := 𝒜.atlasDegree_sub_mono τ k l
    simp only [e N, e M] at a b
    have r := sub_nonneg.2 (rk_mono l)
    rw [Real.dist_eq, abs_le]; constructor <;> simp only [v]
    · linarith [mul_nonneg r (show 0 ≤ |dd N| + |dd M| + dd M by grind)]
    · linarith [mul_nonneg r (show 0 ≤ |dd N| + |dd M| - dd N by grind)]
  refine (LipschitzWith.of_dist_le' (K := |dd N| + |dd M|) fun Y Y' => ?_).continuous
  rw [dist_eq_excess_add_excess Y, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y']
  linarith [dist_triangle_right (v Y) (v Y') (v (Y ⊓ Y')), key (inf_le_left : Y ⊓ Y' ≤ _), key (inf_le_right : Y ⊓ Y' ≤ _)]

theorem atlasDegree_le_add_dist (Y : L.Sub ι) {ε : ℝ} (p : 0 < ε) :
    ∃ a, ∀ Y', 𝒜.chartDegree τ (fun _ => 0) Y' ≤ 𝒜.chartDegree τ (fun _ => 0) Y + ε + a * dist Y' Y := by
  obtain ⟨W, c, m, X, s, rfl⟩ := 𝒜.cover_sat τ Y fun _ => le_refl 0
  rw [ambient_self_eq_top] at s
  have b := c.spec.bundle
  obtain ⟨⟨Q, h⟩, R, k⟩ := And.intro (exists_quot s.le) (exists_quot (bot_le (a := X)))
  have bQ := h.bundle_iff.2 s; have bR := k.bundle_iff.2 (sat_bot b _)
  obtain ⟨a, ⟨nQ, -⟩, -, nR⟩ := ((eventually_near bQ (half_pos p)).and (eventually_near bR (half_pos p))).exists
  refine ⟨a, fun Y' => ?_⟩
  obtain ⟨V, d, Z₀, m', ⟨S, f, sp, _, e⟩, rfl⟩ := 𝒜.exists_le m Y'
  obtain ⟨Z, s', e'⟩ := d.exists_sat τ (fun _ => le_refl 0) Z₀
  obtain ⟨Z, rfl⟩ : ∃ Z', push f Z' = Z := ⟨push (inv f) Z, by simp⟩
  rw [← e', 𝒜.atlasDegree_zero_chart_of_sat τ m s, 𝒜.atlasDegree_zero_chart_of_sat τ m' (by simpa using s'), ← e, dist_eq_rk, ← d.map_sup, ← d.map_inf, d.rk_eq, d.rk_eq,
    ← push_sup, show push f Z ⊓ push f (up S X) = push f _ from ((pushHom f).map_inf ..).symm]
  have h1 := ((isQuot_top S).times sp.bundle b h).near_iff.1 (sp.near bQ nQ) (Z ⊔ up S X) le_sup_right (le_top.trans (up_top sp b).ge)
  have h2 := ((isQuot_top S).times sp.bundle b k).near_iff.1 (sp.near bR nR) (Z ⊓ up S X) (by simp [times]) inf_le_right
  simp only [← up.eq_1, subobjectRank_up sp b, degree_up₂ sp b, size_push, k.size rank, k.size degree, size_bot] at h1 h2 ⊢
  linarith [size_modular degree Z (up S X), degree_up₂ sp b X]

/-- Construction for degrees from charts used in `Bridge.Atlas.deg_eq`, `Bridge.Atlas.lenAt_eq`. -/
@[reducible] def degrees : Degrees L where
  divisors := divisors P
  Bdl := ⟨fun _ => True, trivial, fun _ => id, id, id⟩
  ht Y := -𝒜.chartDegree τ (fun _ => 0) Y
  vol D Y := 𝒜.chartDegree τ D Y - 𝒜.chartDegree τ (fun _ => 0) Y
  dense := dense_univ
  closed r := isClosed_of_closure_subset fun Y h => ⟨trivial, le_of_forall_pos_le_add fun ε p => by
    obtain ⟨a, k⟩ := 𝒜.atlasDegree_le_add_dist τ Y p
    simpa using closure_minimal (t := {Y' | -𝒜.chartDegree τ (fun _ => 0) Y ≤ r + ε + a * dist Y' Y})
      (fun Y' h => by dsimp; linarith [k Y', h.2]) (isClosed_le (by fun_prop) (by fun_prop)) h⟩
  ht_nonneg _ := neg_nonneg.2 (𝒜.atlasDegree_zero_nonpos τ _)
  ht_top := by
    intro ι _
    obtain ⟨W, c, -, m, -⟩ := 𝒜.cover (⊤ : L.Sub Unit)
    simpa using 𝒜.atlasDegree_zero_chart_eq_zero τ m (X := (⊤ : SumSubobject W ι)) (by simp [c.spec.degree])
  ht_prod _ _ := by rw [← neg_add, ← atlasDegree_prod, Sum.elim_lam_const_lam_const]
  continuous_vol := 𝒜.continuous_vol τ
  vol_bot D := by
    obtain ⟨⟨W, c, -, m, -⟩, N, h⟩ := And.intro (𝒜.cover (⊤ : L.Sub Unit)) (exists_bound D)
    rw [← c.map_bot, 𝒜.atlasDegree_chart_of_sat τ m h (sat_bot c.spec.bundle _), 𝒜.atlasDegree_zero_chart_eq_zero τ m] <;> simp
  vol_zero _ := sub_self _
  vol_add D E Y := by rw [chartDegree_add, add_sub_right_comm]; rfl
  vol_prod D E Y Y' := by rw [← Sum.elim_lam_const_lam_const 0, atlasDegree_prod, atlasDegree_prod]; ring
  vol_diagonal D E := by rw [← Sum.elim_lam_const_lam_const 0, atlasDegree_diagonal, atlasDegree_diagonal, inf_idem, map_zero, sub_zero]; rfl
  exact i _ := by simpa using 𝒜.atlasDegree_le_ker_add_map τ i _

theorem deg_eq (D : ι → DivisorGroup P) (Y : L.Sub ι) : letI := 𝒜.degrees τ; deg (L := L) D Y = 𝒜.chartDegree τ D Y := by
  change _ - _ - -𝒜.chartDegree τ (fun _ => 0) Y = _; ring

end Atlas
end GaussianFoundations.Bridge
