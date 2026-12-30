-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Ideal.SmithNormalForm
import GaussianModel.Foundations.Places.Kakutani.Main

noncomputable section
namespace GaussianFoundations.Places
open Filter Topology Set MeasureTheory AddSubgroup
open scoped ENNReal
variable {Λ : Type} [Limits Λ]

variable (Λ) in
/-- `(nonempty_spectrum _).some`, as used in `Places.idealSpectrum_def`, `Places.le_of_ae`. -/
irreducible_def idealSpectrum : Spectrum (IdealMonoid₂ Λ) := (nonempty_spectrum _).some

variable (Λ) in
/-- `(idealSpectrum Λ).Ω`, as used in `Places.ord_add`, `Places.ord_inf`. -/
abbrev Spot : Type := (idealSpectrum Λ).Ω

/-- `(idealSpectrum Λ).ord J`, as used in `Places.ord_add`, `Places.ord_inf`. -/
def ord (J : IdealMonoid₂ Λ) : Spot Λ → ℝ≥0∞ := (idealSpectrum Λ).ord J
/-- `(ord J v).toReal`, as used in `Places.depth_nonneg`, `Places.ae_depth_add`. -/
def depth (J : IdealMonoid₂ Λ) (v : Spot Λ) : ℝ := (ord J v).toReal

section
variable (J K : IdealMonoid₂ Λ) (v : Spot Λ)

@[fun_prop] theorem continuous_ord : Continuous (ord J) := (idealSpectrum Λ).continuous_ord J
@[fun_prop] theorem measurable_ord : Measurable (ord J) := (continuous_ord J).measurable
@[fun_prop] theorem measurable_depth : Measurable (depth J) := (measurable_ord J).ennreal_toReal
@[simp] theorem ord_add : ord (J + K) v = ord J v + ord K v := (idealSpectrum Λ).ord_add ..
@[simp] theorem ord_inf : ord (J ⊓ K) v = min (ord J v) (ord K v) := (idealSpectrum Λ).ord_inf ..
@[simp] theorem ord_sup : ord (J ⊔ K) v = max (ord J v) (ord K v) := (idealSpectrum Λ).ord_sup ..
theorem ord_mono {J K : IdealMonoid₂ Λ} (h : J ≤ K) (v) : ord J v ≤ ord K v := by rw [← min_eq_left_iff, ← ord_inf, inf_eq_left.2 h]
theorem lintegral_ord : ∫⁻ v, ord J v = .ofReal (col J.rep) := (idealSpectrum Λ).lintegral_ord J
theorem ae_ord_ne_top : ∀ᵐ v, ord J v ≠ ∞ := (ae_lt_top (measurable_ord J) (by simp [lintegral_ord])).mono fun _ h => h.ne
@[simp] theorem depth_nonneg : 0 ≤ depth J v := ENNReal.toReal_nonneg
theorem integrable_depth : Integrable (depth J) := integrable_toReal_of_lintegral_ne_top (by fun_prop) (by simp [lintegral_ord])

theorem integral_depth : ∫ v, depth J v = col J.rep :=
  (integral_toReal (by fun_prop) ((ae_ord_ne_top J).mono fun _ h => h.lt_top)).trans (by simp [lintegral_ord, col_nonneg])

theorem ae_depth_add : ∀ᵐ v, depth (J + K) v = depth J v + depth K v := by
  filter_upwards [ae_ord_ne_top J, ae_ord_ne_top K] with v a b using by simp [depth, ENNReal.toReal_add a b]

end

theorem ae_of_ord {P : Spot Λ → Prop} (m : MeasurableSet {v | P v}) (h : ∀ K, ∀ᵐ v, ord K v ≠ 0 → P v) : ∀ᵐ v, P v := by
  obtain ⟨g, c, e⟩ := (idealSpectrum Λ).exists_continuous ((measurable_one (α := ℝ≥0∞)).indicator m.compl)
  refine e.mono fun v hv => by_contra fun n => ?_
  have o : IsOpen {v | g v ≠ 0} := isOpen_ne.preimage c
  obtain ⟨K, w, k⟩ := (idealSpectrum Λ).exists_ord_ne o ⟨v, by simp [← hv, n]⟩
  refine (o.inter (isOpen_ne.preimage (continuous_ord K))).measure_ne_zero volume ⟨w, k⟩ (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [e, h K] with v e h ⟨a, b⟩ using a (by simp [← e, h b])

theorem le_of_ae {f g : Spot Λ → ℝ} (c : Continuous f) (c' : Continuous g) (h : ∀ᵐ v, f v ≤ g v) (v) : f v ≤ g v :=
  (isClosed_le c c').closure_subset (Measure.dense_of_ae h v)

theorem ae_le_on_closure {H H' : Spot Λ → ℝ → ℝ → ℝ} (z : ∀ v, H v 0 0 = 0) (z' : ∀ v, H' v 0 0 = 0)
    (i : ∀ J K, Integrable fun v => H v (depth J v) (depth K v)) (i' : ∀ J K, Integrable fun v => H' v (depth J v) (depth K v))
    (h : ∀ J K, ∫ v, H v (depth J v) (depth K v) ≤ ∫ v, H' v (depth J v) (depth K v)) {C : Set (IdealMonoid₂ Λ)} (c : C.Countable) :
    ∀ᵐ v, ∀ a ∈ AddSubgroup.closure ((depth · v) '' C), ∀ b ∈ AddSubgroup.closure ((depth · v) '' C), 0 ≤ a → 0 ≤ b → H v a b ≤ H' v a b := by
  have l J K := ae_le_of_forall_setIntegral_le (i J K) (i' J K) fun s m _ => by
    obtain ⟨J', a⟩ := (idealSpectrum Λ).exists_restrict J m
    obtain ⟨K', b⟩ := (idealSpectrum Λ).exists_restrict K m
    simp only [← integral_indicator m]
    convert h J' K' using 1 <;> apply integral_congr_ae <;> filter_upwards [a, b] with v a b <;>
      by_cases k : v ∈ s <;> simp [depth, ord, a, b, k, z, z']
  choose d hd using fun J K : IdealMonoid₂ Λ => IdealMonoid₂.le_iff.1 (inf_le_left : J ⊓ K ≤ J)
  let M := AddSubmonoid.closure C
  have : Countable M := by
    have := c.to_subtype
    rw [show M = _ from AddSubmonoid.closure_eq_mrange C]; exact (countable_range (ι := List C) _).to_subtype
  filter_upwards [ae_all_iff.2 fun p : (M × M) × M × M => l (d p.1.1 p.1.2) (d p.2.1 p.2.2), ae_all_iff.2 fun J : M => ae_ord_ne_top J.1] with v l f
  have r a (ha : a ∈ AddSubgroup.closure ((depth · v) '' C)) : ∃ J K : M, depth J.1 v = depth K.1 v + a := by
    induction ha using AddSubgroup.closure_induction with
    | mem _ h => obtain ⟨J, h, rfl⟩ := h; let J : M := ⟨J, AddSubmonoid.subset_closure h⟩; exact ⟨J + J, J, by simp [depth, J, ENNReal.toReal_add (f J) (f J)]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | neg _ _ h => obtain ⟨J, K, e⟩ := h; exact ⟨K, J, by linarith⟩
    | add _ _ _ _ h k =>
      obtain ⟨⟨J, K, e⟩, J', K', e'⟩ := h, k
      exact ⟨J + J', K + K', by simp only [depth, AddSubmonoid.coe_add, ord_add, ENNReal.toReal_add (f _) (f _)] at e e' ⊢; linarith⟩
  have r a (ha : a ∈ AddSubgroup.closure ((depth · v) '' C)) (p : 0 ≤ a) : ∃ x : M × M, depth (d x.1.1 x.2.1) v = a := by
    obtain ⟨J, K, e⟩ := r a ha
    have k := congrArg (ord · v) (hd J K)
    simp only [ord_add, ord_inf, min_eq_right ((ENNReal.toReal_le_toReal (f K) (f J)).1 ((le_add_of_nonneg_right p).trans e.ge))] at k
    rw [depth, k, ENNReal.toReal_add (f K) fun h => f J (by simp [k, h])] at e
    exact ⟨(J, K), add_left_cancel e⟩
  intro a ha b hb p q
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := r a ha p, r b hb q
  exact l (x, y)

/-- `∫ b in Ioc 0 a, σ v b`, as used in `Places.Density.prim_add`, `Places.Density.prim_steps`. -/
def prim (σ : Spot Λ → ℝ → ℝ) (v : Spot Λ) (a : ℝ) : ℝ := ∫ b in Ioc 0 a, σ v b

/-- `∀ n : ℕ, ∀ a ∈ Ico (n * u) (n * u + u), f a = f (n * u)`, as used in `Places.Density.prim_steps`, `Places.Density.dense_or_steps`. -/
def Steps (f : ℝ → ℝ) (u : ℝ) : Prop := ∀ n : ℕ, ∀ a ∈ Ico (n * u) (n * u + u), f a = f (n * u)

/-- Conditions for ideals to places with fields including `measurable`, `bound`, `right`, `continuous`. See `Places.Density.le`. -/
structure Density (p : Prop) (Ψ : Λ → ℝ) (σ : Spot Λ → ℝ → ℝ) : Prop where
  measurable : Measurable fun x : Spot Λ × ℝ => σ x.1 x.2
  bound : ∃ c, ∀ v a, |σ v a| ≤ c
  right (v a) : ContinuousWithinAt (σ v) (Ici a) a
  continuous : p → ∀ a, Continuous (prim σ · a)
  steps : ∃ C : Set (IdealMonoid₂ Λ), C.Countable ∧ ∀ v, ∀ u > 0, (∀ J ∈ C, depth J v ∈ zmultiples u) → Steps (σ v) u
  eq {x} (h : Below x x) : Ψ x = ∫ v, prim σ v (depth (.mk h) v)

namespace Density
variable {p : Prop} {Ψ Ψ' : Λ → ℝ} {σ σ' : Spot Λ → ℝ → ℝ} {a b : ℝ}

theorem one : Density p (col (Λ := Λ)) fun _ _ => 1 :=
  ⟨measurable_const, ⟨1, by simp⟩, fun _ _ => continuousWithinAt_const, fun _ _ => continuous_const (y := ∫ _ in Ioc 0 _, (1 : ℝ)),
    ⟨∅, by simp [Steps]⟩, fun h => by simp [prim, integral_depth, IdealMonoid₂.col_congr (IdealMonoid₂.rep_mk h)]⟩

theorem weaken (h : Density True Ψ σ) : Density p Ψ σ := { h with continuous := fun _ => h.continuous trivial }

variable (h : Density p Ψ σ)
include h

theorem congr (e : ∀ x, Ψ' x = Ψ x) (e' : ∀ v a, σ' v a = σ v a) : Density p Ψ' σ' := funext e ▸ funext₂ e' ▸ h

theorem integrableOn (v a b) : IntegrableOn (σ v) (Ioc a b) :=
  h.bound.elim fun c k => .of_bound (by simp) (h.measurable.comp measurable_prodMk_left).aestronglyMeasurable c (.of_forall (k v))

theorem intervalIntegrable (v a b) : IntervalIntegrable (σ v) volume a b := ⟨h.integrableOn .., h.integrableOn ..⟩

theorem integrable {J : Spot Λ → ℝ} (i : Integrable J) : Integrable fun v => prim σ v (J v) := by
  obtain ⟨c, k⟩ := h.bound
  have m : Measurable fun x : Spot Λ × ℝ => prim σ x.1 x.2 := by
    simp only [prim, ← integral_indicator measurableSet_Ioc]
    refine (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_)).measurable
    exact Measurable.indicator (s := {x : (Spot Λ × ℝ) × ℝ | 0 < x.2 ∧ x.2 ≤ x.1.2}) (f := fun x => σ x.1.1 x.2)
      (h.measurable.comp (f := fun x : (Spot Λ × ℝ) × ℝ => (x.1.1, x.2)) (by fun_prop))
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop)))
  refine (i.pos_part.const_mul c).mono' (m.comp_aemeasurable (aemeasurable_id.prodMk i.aemeasurable)).aestronglyMeasurable (.of_forall fun v => ?_)
  simpa [prim] using norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (J v)) (f := σ v) (by simp) fun a _ => k v a

theorem add (k : Density p Ψ' σ') : Density p (fun x => Ψ x + Ψ' x) fun v a => σ v a + σ' v a := by
  have e v a : prim (fun v a => σ v a + σ' v a) v a = prim σ v a + prim σ' v a := integral_add (h.integrableOn ..) (k.integrableOn ..)
  obtain ⟨⟨c, b⟩, c', b'⟩ := h.bound, k.bound
  obtain ⟨⟨C, n, s⟩, C', n', s'⟩ := h.steps, k.steps
  refine ⟨h.measurable.add k.measurable, ⟨c + c', fun v a => (abs_add_le ..).trans (add_le_add (b v a) (b' v a))⟩,
    fun v a => (h.right v a).add (k.right v a), fun q a => ((h.continuous q a).add (k.continuous q a)).congr fun v => (e v a).symm,
    ⟨_, n.union n', fun v u q z n a m => congrArg₂ _ (s v u q (fun J h => z J (.inl h)) n a m) (s' v u q (fun J h => z J (.inr h)) n a m)⟩, fun b => ?_⟩
  simp only [e, h.eq b, k.eq b, integral_add (h.integrable (integrable_depth _)) (k.integrable (integrable_depth _))]

theorem mul (r : ℝ) : Density p (fun x => r * Ψ x) fun v a => r * σ v a := by
  have e v a : prim (fun v a => r * σ v a) v a = r * prim σ v a := integral_const_mul ..
  obtain ⟨⟨c, b⟩, C, n, s⟩ := h.bound, h.steps
  exact ⟨h.measurable.const_mul r, ⟨|r| * c, fun v a => by rw [abs_mul]; gcongr; exact b v a⟩, fun v a => (h.right v a).const_mul r,
    fun q a => ((h.continuous q a).const_mul r).congr fun v => (e v a).symm, ⟨C, n, fun v u q z n a m => congrArg _ (s v u q z n a m)⟩,
    fun b => by simp only [e, h.eq b, integral_const_mul]⟩

theorem sub (k : Density p Ψ' σ') : Density p (fun x => Ψ x - Ψ' x) fun v a => σ v a - σ' v a :=
  (h.add (k.mul (-1))).congr (fun _ => by ring) fun _ _ => by ring

theorem eq_rep (J : IdealMonoid₂ Λ) : Ψ J.rep = ∫ v, prim σ v (depth J v) := by rw [h.eq J.below, IdealMonoid₂.mk_rep]

theorem eq_add (J K : IdealMonoid₂ Λ) : Ψ (J.rep + K.rep) = ∫ v, prim σ v (depth J v + depth K v) := by
  rw [h.eq (J.below.add K.below), show IdealMonoid₂.mk (J.below.add K.below) = J + K from congrArg₂ (· + ·) J.mk_rep K.mk_rep]
  exact integral_congr_ae ((ae_depth_add J K).mono fun v e => congrArg _ e)

theorem prim_add (v) (ha : 0 ≤ a) (l : a ≤ b) : prim σ v b = prim σ v a + ∫ x in Ioc a b, σ v x := by
  rw [prim, ← Ioc_union_Ioc_eq_Ioc ha l, setIntegral_union (by simp) measurableSet_Ioc (h.integrableOn ..) (h.integrableOn ..), prim]

theorem continuous_prim (v) : Continuous (prim σ v) :=
  ((intervalIntegral.continuous_primitive (h.intervalIntegrable v) 0).comp (continuous_id.max (continuous_const (y := 0)))).congr fun a => by
    obtain l | l := le_total a 0 <;> simp [prim, l, intervalIntegral.integral_of_le]

theorem prim_steps {v u} (s : Steps (σ v) u) (q : 0 < u) (n : ℕ) (m : a ∈ Icc (n * u) (n * u + u)) :
    prim σ v a = prim σ v (n * u) + (a - n * u) * σ v (n * u) := by
  rw [h.prim_add v (by positivity) m.1, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico (g := fun _ => σ v (n * u)) fun x k => s n x ⟨k.1, k.2.trans_le m.2⟩]
  simp [m.1]

theorem nonneg_of_prim {v} (ha : 0 ≤ a) (m : ∀ b ≥ 0, prim σ v a ≤ prim σ v (a + b)) : 0 ≤ σ v a := by
  have d := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici a) (t := Ioi a) (h.intervalIntegrable v a a)
    (h.measurable.comp measurable_prodMk_left).stronglyMeasurable.stronglyMeasurableAtFilter ((h.right v a).mono Ioi_subset_Ici_self)
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 d.Ioi_of_Ici) (eventually_nhdsWithin_of_forall fun b (l : a < b) => ?_)
  have := m (b - a) (by linarith)
  rw [add_sub_cancel, h.prim_add v ha l.le] at this
  rw [slope_def_field]; exact div_nonneg (by simpa [intervalIntegral.integral_of_le l.le] using this) (by linarith)

theorem dense_or_steps {R : Spot Λ → ℝ → ℝ → Prop} (c : ∀ v, IsClosed {x : ℝ × ℝ | R v x.1 x.2}) (r : ∀ {C : Set (IdealMonoid₂ Λ)}, C.Countable →
    ∀ᵐ v, ∀ a ∈ AddSubgroup.closure ((depth · v) '' C), ∀ b ∈ AddSubgroup.closure ((depth · v) '' C), 0 ≤ a → 0 ≤ b → R v a b) (K) :
    ∀ᵐ v, ord K v ≠ 0 → (∀ a ≥ 0, ∀ b ≥ 0, R v a b) ∨ ∃ u > 0, Steps (σ v) u ∧ ∀ n : ℕ, R v (n * u) u := by
  obtain ⟨C, n, s⟩ := h.steps
  filter_upwards [r (n.insert K), ae_ord_ne_top K] with v r f z
  have m J (k : J ∈ insert K C) : depth J v ∈ AddSubgroup.closure ((depth · v) '' insert K C) := AddSubgroup.subset_closure ⟨J, k, rfl⟩
  generalize AddSubgroup.closure ((depth · v) '' insert K C) = G at r m
  obtain d | ⟨u, rfl⟩ := G.dense_or_cyclic
  · have k a (p : 0 ≤ a) : a ∈ _root_.closure (Ioi 0 ∩ (G : Set ℝ)) :=
      closure_minimal (d.open_subset_closure_inter isOpen_Ioi) isClosed_closure (by simpa)
    exact .inl fun a p b q => (c v).closure_subset (map_mem_closure₂ (f := Prod.mk) continuous_id (k a p) (k b q)
      fun a p b q => r a p.2 b q.2 p.1.le q.1.le)
  · rw [← zmultiples_eq_closure, ← zmultiples_abs] at r m
    have q : 0 < |u| := abs_pos.2 fun e => by simpa [e, depth, ENNReal.toReal_eq_zero_iff, z, f] using m K (.inl rfl)
    exact .inr ⟨_, q, s v _ q fun J k => m J (.inr k), fun n => r _ ⟨n, by simp⟩ _ (mem_zmultiples _) (by positivity) q.le⟩

omit h in
theorem exists_step {u : ℝ} (q : 0 < u) (ha : 0 ≤ a) : ∃ n : ℕ, a ∈ Ico (n * u) (n * u + u) :=
  ⟨⌊a / u⌋₊, (le_div_iff₀ q).1 (Nat.floor_le (by positivity)), by linarith [(div_lt_iff₀ q).1 (Nat.lt_floor_add_one (a / u))]⟩

theorem ae_nonneg (l : ∀ x y, Ψ x ≤ Ψ (x + y)) (K) : ∀ᵐ v, ord K v ≠ 0 → ∀ a ≥ 0, 0 ≤ σ v a := by
  have c := h.continuous_prim
  filter_upwards [h.dense_or_steps (R := fun v a b => prim σ v a ≤ prim σ v (a + b)) (fun v => isClosed_le (by fun_prop) (by fun_prop))
    (ae_le_on_closure (by simp [prim]) (by simp [prim]) (fun J _ => h.integrable (integrable_depth J))
      (fun J K => h.integrable ((integrable_depth J).add (integrable_depth K))) fun J K => h.eq_rep J ▸ h.eq_add J K ▸ l ..) K] with v k z a ha
  obtain k | ⟨u, q, s, k⟩ := k z
  · exact h.nonneg_of_prim ha (k a ha)
  obtain ⟨n, m⟩ := exists_step q ha
  simpa [s n a m, h.prim_steps s q n (a := n * u + u) (by simp [q.le]), q] using k n

theorem ae_integral_le (k : Density p Ψ' σ') (l : ∀ x, Ψ x ≤ Ψ' (x + x)) (i : ∀ᵐ v, IntegrableOn (σ v) (Ioi 0))
    (i' : ∀ᵐ v, IntegrableOn (σ' v) (Ioi 0)) : ∀ᵐ v, ∫ a in Ioi 0, σ v a ≤ ∫ a in Ioi 0, σ' v a := by
  refine ae_of_ord (measurableSet_le h.measurable.stronglyMeasurable.integral_prod_right'.measurable
    k.measurable.stronglyMeasurable.integral_prod_right'.measurable) fun K => ?_
  have c := h.continuous_prim
  have c' := k.continuous_prim
  filter_upwards [h.dense_or_steps (R := fun v a _ => prim σ v a ≤ prim σ' v (a + a)) (fun v => isClosed_le (by fun_prop) (by fun_prop))
    (ae_le_on_closure (H := fun v a _ => prim σ v a) (H' := fun v a _ => prim σ' v (a + a)) (by simp [prim]) (by simp [prim])
      (fun J _ => h.integrable (integrable_depth J)) (fun J _ => k.integrable ((integrable_depth J).add (integrable_depth J)))
      fun J _ => h.eq_rep J ▸ k.eq_add J J ▸ l _) K, i, i'] with v r i i' z
  obtain ⟨u, q, r⟩ : ∃ u > 0, ∀ n : ℕ, prim σ v (n * u) ≤ prim σ' v (n * u + n * u) :=
    (r z).elim (fun r => ⟨1, one_pos, fun n => r _ (by simp) 0 le_rfl⟩) fun ⟨u, q, _, r⟩ => ⟨u, q, r⟩
  have t := tendsto_natCast_atTop_atTop.atTop_mul_const q
  refine le_of_tendsto_of_tendsto' (intervalIntegral_tendsto_integral_Ioi 0 i t) (intervalIntegral_tendsto_integral_Ioi 0 i' (t.atTop_add_atTop t)) fun n => ?_
  rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]; exact r n

omit h

theorem prim_nonneg (h : Density True Ψ σ) (l : ∀ x, 0 ≤ Ψ x) (v a) : 0 ≤ prim σ v a := by
  obtain ha | ha := le_total a 0
  · simp [prim, ha]
  refine le_of_ae continuous_const (h.continuous trivial a) (ae_of_ord (measurableSet_le measurable_const (h.continuous trivial a).measurable) fun K => ?_) v
  have c := h.continuous_prim
  filter_upwards [h.dense_or_steps (R := fun v a _ => 0 ≤ prim σ v a) (fun v => isClosed_le (by fun_prop) (by fun_prop))
    (ae_le_on_closure (H := fun _ _ _ => 0) (H' := fun v a _ => prim σ v a) (by simp) (by simp [prim]) (by simp)
      (fun J _ => h.integrable (integrable_depth J)) fun J _ => by simpa [← h.eq_rep] using l _) K] with v k z
  obtain k | ⟨u, q, s, k⟩ := k z
  · exact k a ha 0 le_rfl
  obtain ⟨n, m⟩ := exists_step q ha
  have := k (n + 1)
  rw [Nat.cast_succ, add_one_mul, h.prim_steps s q n (by simp [q.le])] at this
  rw [h.prim_steps s q n (Ico_subset_Icc_self m)]
  obtain _ | _ := le_total 0 (σ v (n * u)) <;> nlinarith [k n, m.1, m.2]

theorem le (h : Density True Ψ σ) (k : Density True Ψ' σ') (l : ∀ x y, Ψ (x + y) - Ψ x ≤ Ψ' (x + y) - Ψ' x) (v) (ha : 0 ≤ a) : σ v a ≤ σ' v a := by
  have d := k.sub h
  have c := d.continuous trivial
  refine sub_nonneg.1 (d.nonneg_of_prim ha fun b hb => le_of_ae (c _) (c _) (ae_of_ord (isClosed_le (c _) (c _)).measurableSet fun K => ?_) v)
  filter_upwards [d.ae_nonneg (fun x y => by linarith [l x y]) K] with v n z
  rw [d.prim_add v ha (le_add_of_nonneg_right hb), le_add_iff_nonneg_right]
  exact setIntegral_nonneg measurableSet_Ioc fun x m => n z x (ha.trans m.1.le)

theorem unique (h : Density True Ψ σ) (k : Density True Ψ' σ') (e : ∀ x, Ψ x = Ψ' x) (v) (ha : 0 ≤ a) : σ v a = σ' v a :=
  (h.le k (by simp [e]) v ha).antisymm (k.le h (by simp [e]) v ha)

theorem ae_unique (h : Density p Ψ σ) (k : Density p Ψ' σ') (e : ∀ x, Ψ x = Ψ' x) (ha : 0 ≤ a) : ∀ᵐ v, σ v a = σ' v a := by
  refine ae_of_ord (measurableSet_eq_fun (h.measurable.comp measurable_prodMk_right) (k.measurable.comp measurable_prodMk_right)) fun K => ?_
  filter_upwards [(h.sub k).ae_nonneg (by simp [e]) K, (k.sub h).ae_nonneg (by simp [e]) K] with v x y z using by linarith [x z a ha, y z a ha]

end Density
end GaussianFoundations.Places
