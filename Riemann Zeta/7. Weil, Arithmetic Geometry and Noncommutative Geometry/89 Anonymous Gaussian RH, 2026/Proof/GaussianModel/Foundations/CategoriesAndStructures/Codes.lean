-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.StructureOfCategory
import GaussianModel.Foundations.CategoriesAndStructures.Defs
import GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {P ι κ : Type} [Finite ι] [Finite κ] {W W' : C} {L : Lin} (τ : Twists C P) {X Y B : SumSubobject W ι} {V : DivisorGroup P}

/-- `dgr ((X ⊔ T) ⊔ (Y ⊔ T)) - dgr ((X ⊔ T) ⊓ (Y ⊔ T))`, as used in `Bridge.gap_eq`, `Bridge.distance_eq_gap`. -/
def gap (T X Y : SumSubobject W ι) : ℝ := dgr ((X ⊔ T) ⊔ (Y ⊔ T)) - dgr ((X ⊔ T) ⊓ (Y ⊔ T))

theorem gap_eq (T X Y : SumSubobject W ι) : gap T X Y = 2 * dgr (X ⊔ Y ⊔ T) - dgr (X ⊔ T) - dgr (Y ⊔ T) := by
  rw [gap, sup_sup_distrib_right X Y]; linarith [size_modular degree (X ⊔ T) (Y ⊔ T)]

theorem distance_eq_gap (p : P) (Δ : ℝ) (X Y : Subobject W) : τ.distance p Δ X Y = gap (act (auxiliaryTransform (τ.O p Δ)) ⊤) (auxiliaryTransform X) (auxiliaryTransform Y) / Δ := by
  simp only [Twists.distance, gap, ← size_ofSubobject degree, (auxiliaryTransform (W := W)).map_sup, (auxiliaryTransform (W := W)).map_inf, ofSubobject_twist, (auxiliaryTransform (W := W)).map_top]

section
variable [Ranked L] (𝒜 : Atlas C L) {c : Chart L W}

theorem Chart.sat_inf (c : Chart L W) (s : Sat X ⊤) (t : Sat Y B) : Sat (X ⊓ Y) B := c.sat_iff.2 ⟨inf_le_right.trans t.le, fun _ l h =>
  le_inf (c.le_of_sat s le_top (h.trans (c.mono inf_le_left))) (c.le_of_sat t l (h.trans (c.mono inf_le_right)))⟩

theorem Chart.sat_comap (c : Chart L W) (s : Sat X ⊤) (f : Mat κ ι) : Sat (X.comap f) ⊤ :=
  c.sat_iff.2 ⟨le_top, fun _ _ h => map_le_iff.1 (c.le_of_sat s le_top (by simpa [map_le_iff] using h))⟩

theorem Atlas.vol_eq (m : 𝒜.Mem c) (s : Sat X ⊤) {D : ι → DivisorGroup P} (h : ∀ i, D i ≤ 0) :
    𝒜.chartDegree τ D (c X) - 𝒜.chartDegree τ (fun _ => 0) (c X) = dgr (amb W τ D 0) - dgr (X ⊔ amb W τ D 0) := by
  have := 𝒜.atlasDegree_chart_of_sat τ m h (c.sat_inf s (c.sat_iff.2 ⟨le_rfl, fun _ l _ => l⟩))
  rw [c.map_inf, c.chart_ambient_eq_top τ h, inf_top_eq, map_zero] at this
  linarith [𝒜.atlasDegree_zero_chart_of_sat τ m s, size_modular degree X (amb W τ D 0)]

theorem ambient_neg_eq_act_ideal (h : 0 ≤ V) : amb W τ (fun _ : ι => -V) 0 = act (ideal τ V) ⊤ := by
  simpa using (act_ideal_ambient τ (W := W) (fun _ : ι => le_refl (-V)) (neg_nonpos.2 h)).symm

theorem Atlas.lenAt_eq (m : 𝒜.Mem c) (s : Sat X ⊤) (h : 0 ≤ V) (f : Mat ι κ) : letI := 𝒜.degrees τ
    lenAt (L := L) V f (c X) = dgr (X.map f ⊔ act (ideal τ V) ⊤) - dgr (act (ideal τ V) ⊤ : SumSubobject W κ) := by
  have e : X.map (.pair 1 f) = X.comap .fst ⊓ ker (f.comp .fst - .snd) := le_antisymm (map_le_iff.2 fun x h => by simpa using h)
    fun x h => ⟨_, h.1, by simpa [funext_iff, sub_eq_zero] using (mem_inf.1 h).2⟩
  have := 𝒜.vol_eq τ m (e ▸ c.sat_inf_ker (c.sat_comap s .fst) _) (D := Sum.elim (fun _ => 0) fun _ => -V) (by simp [h])
  have k (T : SumSubobject W κ) : X.map (.pair (1 : Mat ι ι) f) ⊔ .prod ⊤ T = .prod ⊤ (X.map f ⊔ T) := by
    have := comap_map .snd (X.map (.pair (1 : Mat ι ι) f) ⊔ .prod ⊤ T)
    rw [comap_snd, Lin.Sub.ker, comap_snd, sup_assoc, ← prod_sup, Lin.Sub.map_sup, map_map, show Mat.snd.comp (.pair 1 f) = f by ext; simp] at this
    simpa using this.symm
  rw [ambient_sum_elim, ambient_self_eq_top, ambient_neg_eq_act_ideal τ h, k, size_prod, size_prod, c.map_map] at this
  exact (congrArg (-·) this).trans (by ring)

theorem Atlas.distAt_eq (m : 𝒜.Mem c) (s : Sat X ⊤) (t : Sat Y ⊤) (p : P) {Δ : ℝ} (h : 0 < Δ) :
    letI := 𝒜.degrees τ; distAt (L := L) (Δ • prime p : DivisorGroup P) (c X) (c Y) = gap (act (auxiliaryTransform (τ.O p Δ)) ⊤) X Y / Δ := by
  let _ := 𝒜.degrees τ
  have v : 0 ≤ Δ • prime p := fun q => mul_nonneg h.le (Finsupp.single_nonneg.2 zero_le_one q)
  have r {X : SumSubobject W ι} (s : Sat X ⊤) := 𝒜.vol_eq τ m s (D := fun _ => 0 + -(Δ • prime p)) (by simp [v])
  simp only [𝒜.chartDegree_add] at r
  simp only [zero_add, ambient_neg_eq_act_ideal τ v, ideal_prime τ p h, map_neg, map_smul, dd_prime_eq_one, smul_eq_mul] at r
  have d : ddeg (L := L) (Δ • prime p : DivisorGroup P) = Δ := (map_smul dd Δ (prime p)).trans (by simp)
  rw [distAt, d, ← c.map_prod, 𝒜.lenAt_eq τ m (X := .prod _ _) (c.sat_inf (c.sat_comap s _) (c.sat_comap t _)) v, ← Lin.Sub.sup_eq_map, ideal_prime τ p h, gap_eq]
  field_simp; linarith [r s, r t]

end

/-- Conditions for codes with fields `bdl`, `ht_eq`, `distAt_eq`. See `Bridge.exists_code`. -/
structure Realizes [World L] (δ : PrimeDivisors L P) (c : Chart L W) : Prop where
  bdl {ι : Type} [Finite ι] (X : SumSubobject W ι) : Bdl (c X)
  ht_eq {ι : Type} [Finite ι] {X : SumSubobject W ι} : Sat X ⊤ → ht (c X) = -dgr X
  distAt_eq {ι : Type} [Finite ι] {X Y : SumSubobject W ι} (p : P) {Δ : ℝ} : Sat X ⊤ → Sat Y ⊤ → 0 < Δ →
    distAt (Δ • δ.div p) (c X) (c Y) = gap (act (auxiliaryTransform (τ.O p Δ)) ⊤) X Y / Δ

/-- Construction for codes used in `Bridge.Atlas.exists_realizes`. -/
def Chart.comp {L' : Lin} [Ranked L] [Ranked L'] (c : Chart L W) (e : Emb L L') : Chart L' W :=
  ⟨e.toHom.comp c.toHom, c.spec, fun X => (e.rk_eq _).trans (c.rk_eq X)⟩

theorem Atlas.exists_realizes {L' : Lin} [Sited L] [World L'] (𝒜 : Atlas C L) : letI := 𝒜.degrees τ
    ∀ e : Ext L L', ∃ δ, ∀ {W : C} {c : Chart L W}, 𝒜.Mem c → Realizes τ δ (c.comp e.toEmb) := by
  let _ := 𝒜.degrees τ
  intro e
  let δ : PrimeDivisors L' P := ⟨fun p => e.div (prime p), fun p => e.div_nonneg (Finsupp.single_nonneg.2 zero_le_one),
    fun p => (e.divisorDegree_div _).trans (dd_prime_eq_one p), fun {p q} h => (e.div_inf ..).symm.trans <| (congrArg _ (Subtype.ext <| funext fun r => by
      change min (Finsupp.single p (1 : ℝ) r) (Finsupp.single q 1 r) = 0
      by_cases a : r = p <;> by_cases b : r = q <;> simp_all)).trans e.div.map_zero⟩
  exact ⟨δ, fun m => ⟨fun X => e.bdl_iff.2 trivial, fun s => (e.ht_eq trivial).trans (congrArg (-·) (𝒜.atlasDegree_zero_chart_of_sat τ m s)), fun p Δ s t h => by
    rw [← 𝒜.distAt_eq τ m s t p h, ← e.distAt_eq, map_smul]; rfl⟩⟩

theorem exists_structure_realizing_tensor_products [HasCompletions] : ∃ (L : Lin) (_ : World L) (δ : PrimeDivisors L P) (c : Site → ∀ {W : C}, Spectator W → Chart L W),
    ∀ s {W : C} (h : Spectator W), Realizes τ δ (c s h) ∧ (∀ {ι : Type} [Finite ι] (X : SumSubobject W ι), On {s} (c s h X) ∧ ∀ g, perm g (c s h X) = c (g s) h X) ∧
      ∀ t ≠ s, ∀ {W' : C} (k : Spectator W'), ∃ d, Realizes τ δ d ∧ IsProd (c s h) (c t k) d := by
  obtain ⟨L, _, ⟨K⟩⟩ := exists_colimit (U := factor C) (·.2.2)
  let _ := K.tensor; let _ := K.atlas.degrees τ; have := K.invariant τ; have := K.incompleteModel_tensor τ
  obtain ⟨L', _, ⟨e⟩⟩ := HasCompletions.out L
  let ch {W : C} (c : Chart L W) : Chart L' W := c.comp e.toEmb
  obtain ⟨δ, real⟩ := K.atlas.exists_realizes τ e
  refine ⟨L', _, δ, fun s _ h => ch (K.chart s h), fun s W h => ⟨real (K.chart_mem s h), fun X => ?_, fun t n W' k => ?_⟩⟩
  · have p g : perm g (ch (K.chart s h) X) = ch (K.chart (g s) h) X :=
      (e.map_perm ..).symm.trans (congrArg (e ·) ((K.move_apply ..).trans (congrArg _ (push_id _))))
    exact ⟨⟨_, subset_rfl, Set.countable_singleton s, fun g f => by rw [p, f s rfl]⟩, p⟩
  · obtain ⟨d, m, p⟩ := K.exists_prod (l := [(s, ⟨W, h⟩)]) (m := [(t, ⟨W', k⟩)]) (by simp) (by simp) (by simp [n.symm]) (ρ_ W).inv (ρ_ W').inv
    exact ⟨_, real m, fun X Y => Eq.trans (by simp [tens, ch, Chart.comp, Colimit.chart]) (congrArg (e ·) (p X Y))⟩

variable {Z : Flow} {π : Primes Z} {τ : Twists C π.P} {A : Z → Subobject W}

theorem Realizes.exists_code [World L] {δ : PrimeDivisors L π.P} {φ : Chart L W} (r : Realizes τ δ φ) (h : IsCode π τ A) : ∃ c : Code L π,
    Realizes τ c.toPrimeDivisors φ ∧ (∀ z, c.A z = φ (auxiliaryTransform (A z))) ∧ (IsLipschitz π τ A → c.Lipschitz) ∧ (IsFaithful A → c.Faithful) := by
  have s z := (isQuot_ofSubobject_cokernel _).bundle_iff.1 (h.subbundle z)
  have inj {z z'} (e : φ (auxiliaryTransform (A z)) = φ (auxiliaryTransform (A z'))) : A z = A z' :=
    auxiliaryTransform.injective ((φ.le_of_sat (s z') le_top e.le).antisymm (φ.le_of_sat (s z) le_top e.ge))
  have d {a : ℝ} (pos : 0 < a) p z z' :=
    (r.distAt_eq p (s z') (s z) (mul_pos (mul_pos pos (Z.exp_pos z)) (π.pos_pos p))).trans (distance_eq_gap ..).symm
  refine ⟨⟨δ, fun z => φ (auxiliaryTransform (A z)), fun _ => r.bdl _, Metric.uniformContinuous_iff.2 ?_, ?_, fun ε p => ?_, ?_⟩, r, fun _ => rfl,
    .imp fun _ k a p => by simpa only [d p] using k a p, fun k u p e => k u p fun z => inj (e z)⟩
  · simp only [dist_eq_rk, ← φ.map_sup, ← φ.map_inf, φ.rk_eq, ← (auxiliaryTransform (W := W)).map_sup, ← (auxiliaryTransform (W := W)).map_inf, size_ofSubobject]; exact h.continuous
  · simp only [r.ht_eq (s _), size_ofSubobject]; exact h.height_le
  · exact (h.congruent ε p).imp fun a k => by simpa only [d k.1] using k
  · exact h.exists_ne.imp fun _ => .imp fun _ => mt inj

theorem exists_code [HasCompletions] (h : IsCode π τ A) : ∃ (L : Lin) (_ : World L) (c : Code L π) (φ : Chart L W),
    Realizes τ c.toPrimeDivisors φ ∧ (∀ z, c.A z = φ (auxiliaryTransform (A z))) ∧ (IsLipschitz π τ A → c.Lipschitz) ∧ (IsFaithful A → c.Faithful) := by
  obtain ⟨L, _, δ, φ, k⟩ := exists_structure_realizing_tensor_products τ
  obtain ⟨c, k⟩ := (k (0 : ℝ) ⟨h.constant, h.rank_one⟩).1.exists_code h
  exact ⟨L, _, c, _, k⟩

omit [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Rules C] in
theorem exists_ne_of_height {c : ℝ} (p : 0 < c) (h : ∀ z, c * Z.exp z ≤ height (A z)) : ∃ z z', A z ≠ A z' := by
  obtain ⟨t, k⟩ := ((Real.tendsto_exp_atTop.const_mul_atTop p).eventually_gt_atTop (height (A 1))).exists
  exact ⟨Z.real t, 1, fun e => k.not_ge (by simpa [e] using h (Z.real t))⟩

end GaussianFoundations.Bridge
