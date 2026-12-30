import GaussianModel.Foundations.Flag.Defs
import GaussianModel.Foundations.Flag.Tails

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable (y z : Flag α)

theorem tendsto_atTop : Tendsto y atTop (𝓝 ⊥) :=
  tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_eq_rk] using tail_atTop y.law)

theorem tendsto_atBot : Tendsto y atBot (𝓝 ⊤) :=
  tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_eq_rk] using (tail_atBot y.law).const_sub (rk (⊤ : α)))

theorem tendsto_left (t : ℝ) : Tendsto y (𝓝[≤] t) (𝓝 (y t)) :=
  tendsto_iff_dist_tendsto_zero.2 <| (tendsto_sub_nhds_zero_iff.2 (tail_left y.law t)).congr' <|
    eventually_nhdsWithin_of_forall fun s h => by simp [dist_eq_rk, y.antitone h]

theorem tendsto_lt (t : ℝ) : Tendsto y (𝓝[<] t) (𝓝 (y t)) := (y.tendsto_left t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

theorem tendsto_rk {ι : Type*} {l : Filter ι} {f : ι → α} {a : α} (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => rk (f i)) l (𝓝 (rk a)) := (continuous_rk.tendsto a).comp h

theorem rk_le_top (a : α) : rk a ≤ rk (⊤ : α) := rk_mono le_top

theorem in_of_dense {P : α → Prop} (hP : IsClosed {a | P a}) (h : Dense {t | P (y t)}) : y.In P := fun t =>
  hP.mem_of_frequently_of_tendsto ((nhdsLT_basis t).frequently_iff.2 fun _ l => (h.exists_between l).imp fun _ => And.symm) (y.tendsto_lt t)

theorem in_of_ae {P : α → Prop} (hP : IsClosed {a | P a}) (h : ∀ᵐ t, P (y t)) : y.In P := y.in_of_dense hP (Measure.dense_of_ae h)

variable {y z} in
theorem le_of_lt_steps (h : ∀ s t, s < t → y t ≤ z s) : y ≤ z := fun t =>
  ge_of_tendsto (z.tendsto_lt t) (eventually_nhdsWithin_of_forall fun s => h s t)

variable {y z} in
theorem le_of_dense (h : Dense {t | y t ≤ z t}) : y ≤ z := le_of_lt_steps fun _ _ l =>
  let ⟨_, e, a, b⟩ := h.exists_between l
  (y.antitone b.le).trans (le_trans e (z.antitone a.le))

variable {y z} in
theorem ext_ae (h : ∀ᵐ t, y t = z t) : y = z :=
  (le_of_dense (Measure.dense_of_ae (h.mono fun _ => Eq.le))).antisymm (le_of_dense (Measure.dense_of_ae (h.mono fun _ => Eq.ge)))

theorem law_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ t, μ.real (Ici t) = rk (y t)) : y.law = μ := ext_tail _ _ (by simp [h])

@[simp] theorem law_Iio (t : ℝ) : y.law.real (Iio t) = rk (⊤ : α) - rk (y t) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici]; simp

theorem law_Ico {s t : ℝ} (h : s ≤ t) : y.law.real (Ico s t) = rk (y s) - rk (y t) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici]; simp

theorem rectangle {a b c d : α} (h : a ≤ b) (h' : c ≤ d) : rk (b ⊓ c) - rk (a ⊓ c) ≤ rk (b ⊓ d) - rk (a ⊓ d) := by
  have := excess_mono₃ (inf_le_inf_left b h') (le_refl a)
  rwa [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, show b ⊓ c ⊓ a = a ⊓ c by order, show b ⊓ d ⊓ a = a ⊓ d by order] at this

theorem isJoint : IsJoint y z (joint y z) := Classical.epsilon_spec <| by
  choose ν le e using fun t => exists_tail_le y.law (F := fun s => rk (y s ⊓ z t)) (fun a b h => by dsimp only; gcongr)
    (fun a b h => by simpa using rectangle (y.antitone h) (le_top (a := z t))) (by simp) (fun s => by simpa using rk_mono inf_le_left)
  have fin t := isFiniteMeasure_of_le _ (le t)
  have tot t : (ν t).real univ = rk (z t) := tendsto_nhds_unique (tail_atBot (ν t)) <| by
    simpa [e] using tendsto_rk (y.tendsto_atBot.inf_nhds (tendsto_const_nhds (x := z t)))
  obtain ⟨J, h1, h2⟩ := exists_plane y.law le
    (fun s t h => le_of_tail _ _ fun a b l => by simpa only [e] using rectangle (y.antitone l) (z.antitone h))
    (by simpa [tot] using tail_atTop z.law) (by simpa [tot] using tail_atBot z.law)
    (fun s t => by simpa only [e] using tendsto_rk (tendsto_const_nhds.inf_nhds (z.tendsto_left t)))
  exact ⟨J, h1, fun s t => by rw [h2, e]⟩

@[simp] theorem joint_fst : (joint y z).map Prod.fst = y.law := (isJoint y z).fst
theorem joint_quadrant (s t : ℝ) : (joint y z).real (Ici s ×ˢ Ici t) = rk (y s ⊓ z t) := (isJoint y z).quadrant s t

instance : IsFiniteMeasure (joint y z) := ⟨by
  rw [← preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, joint_fst]; finiteness⟩

@[simp] theorem joint_snd : (joint y z).map Prod.snd = z.law := .symm <| z.law_eq fun t => tendsto_nhds_unique (quadrant_atBot _ t) <| by
  simpa only [joint_quadrant, top_inf_eq] using tendsto_rk (y.tendsto_atBot.inf_nhds (tendsto_const_nhds (x := z t)))

theorem joint_eq {J : Measure (ℝ × ℝ)} [IsFiniteMeasure J] (h : ∀ s t, J.real (Ici s ×ˢ Ici t) = rk (y s ⊓ z t)) : joint y z = J :=
  ext_quadrant _ _ fun s t => by rw [h, joint_quadrant]

theorem joint_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ × ℝ} (m : Measurable f)
    (h : ∀ s t, P.real {ω | s ≤ (f ω).1 ∧ t ≤ (f ω).2} = rk (y s ⊓ z t)) : joint y z = P.map f :=
  joint_eq y z fun s t => by rw [map_measureReal_apply m (by measurability)]; exact h s t

@[simp] theorem joint_univ : (joint y z).real univ = rk (⊤ : α) := by
  rw [← y.law_univ, ← joint_fst y z, map_measureReal_apply measurable_fst .univ]; rfl
@[simp] theorem joint_left (t : ℝ) : (joint y z).real {p | t ≤ p.1} = rk (y t) := by
  rw [← y.law_Ici, ← joint_fst y z, map_measureReal_apply measurable_fst measurableSet_Ici]; rfl
@[simp] theorem joint_right (t : ℝ) : (joint y z).real {p | t ≤ p.2} = rk (z t) := by
  rw [← z.law_Ici, ← joint_snd y z, map_measureReal_apply measurable_snd measurableSet_Ici]; rfl
@[simp] theorem joint_and (s t : ℝ) : (joint y z).real {p | s ≤ p.1 ∧ t ≤ p.2} = rk (y s ⊓ z t) := joint_quadrant y z s t

@[simp] theorem joint_or (s t : ℝ) : (joint y z).real {p | s ≤ p.1 ∨ t ≤ p.2} = rk (y s ⊔ z t) := by
  have := measureReal_union_add_inter (μ := joint y z) (s := {p | s ≤ p.1}) (t := {p | t ≤ p.2}) (by measurability)
  rw [← ofPred_or, ← ofPred_and, joint_and, joint_left, joint_right] at this
  linarith [rk_sup_add_inf (y s) (z t)]

@[simp] theorem joint_real_eq_excess (s t : ℝ) : (joint y z).real {p | s ≤ p.1 ∧ p.2 < t} = exc (y s) (z t) := by
  rw [exc, ← joint_or, ← joint_right y z, ← measureReal_sdiff (by exact fun _ => Or.inr) (by measurability)]; congr 1; ext; simp; grind

theorem joint_swap : joint z y = (joint y z).map Prod.swap :=
  joint_eq_map _ _ measurable_swap fun s t => by rw [inf_comm, ← joint_and]; simp only [and_comm, Prod.swap]

theorem joint_self : joint y y = y.law.map fun x => (x, x) :=
  joint_eq_map _ _ (by fun_prop) fun s t => by rw [← y.antitone.map_sup, ← law_Ici, ← Ici_inter_Ici]; rfl

theorem integral_fst (f : ℝ → ℝ) (hf : Measurable f := by fun_prop) : ∫ p, f p.1 ∂joint y z = ∫ x, f x ∂y.law := by
  rw [← joint_fst y z, integral_map (by fun_prop) hf.aestronglyMeasurable]
theorem integral_snd (f : ℝ → ℝ) (hf : Measurable f := by fun_prop) : ∫ p, f p.2 ∂joint y z = ∫ x, f x ∂z.law := by
  rw [← joint_snd y z, integral_map (by fun_prop) hf.aestronglyMeasurable]
theorem integral_swap (f : ℝ × ℝ → ℝ) : ∫ p, f p ∂joint z y = ∫ p, f (p.2, p.1) ∂joint y z := by
  rw [joint_swap y z]; exact integral_map_equiv MeasurableEquiv.prodComm f

theorem ae_fst {P : ℝ → Prop} (h : ∀ᵐ x ∂y.law, P x) : ∀ᵐ p ∂joint y z, P p.1 := ae_of_ae_map (by fun_prop) (by rwa [joint_fst])
theorem ae_snd {P : ℝ → Prop} (h : ∀ᵐ x ∂z.law, P x) : ∀ᵐ p ∂joint y z, P p.2 := ae_of_ae_map (by fun_prop) (by rwa [joint_snd])

theorem memLp_fst : MemLp (fun p => p.1) 2 (joint y z) := y.memLp.comp_measurePreserving ⟨measurable_fst, joint_fst y z⟩
theorem memLp_snd : MemLp (fun p => p.2) 2 (joint y z) := z.memLp.comp_measurePreserving ⟨measurable_snd, joint_snd y z⟩
theorem integrable_fst : Integrable (fun p => p.1) (joint y z) := (memLp_fst y z).integrable one_le_two
theorem integrable_snd : Integrable (fun p => p.2) (joint y z) := (memLp_snd y z).integrable one_le_two
theorem integrable_mul : Integrable (fun p => p.1 * p.2) (joint y z) := (memLp_fst y z).integrable_mul (memLp_snd y z)
theorem memLp_sub : MemLp (fun p => p.1 - p.2) 2 (joint y z) := (memLp_fst y z).sub (memLp_snd y z)
theorem memLp_add : MemLp (fun p => p.1 + p.2) 2 (joint y z) := (memLp_fst y z).add (memLp_snd y z)

@[simp] theorem mean_fst : ∫ p, p.1 ∂joint y z = y.mean := integral_fst y z fun x => x
@[simp] theorem mean_snd : ∫ p, p.2 ∂joint y z = z.mean := integral_snd y z fun x => x

@[simp] protected theorem norm_nonneg : 0 ≤ ‖y‖ := Real.sqrt_nonneg _
theorem norm_sq : ‖y‖ ^ 2 = ∫ x, x ^ 2 ∂y.law := Real.sq_sqrt (by positivity)

theorem integral_quad {F : ℝ × ℝ → ℝ} (a b c d e f : ℝ)
    (h : ∀ u v, F (u, v) = a * u ^ 2 + b * (u * v) + c * v ^ 2 + d * u + e * v + f := by intros; dsimp only; ring) :
    ∫ p, F p ∂joint y z = a * ‖y‖ ^ 2 + b * pair y z + c * ‖z‖ ^ 2 + d * y.mean + e * z.mean + rk (⊤ : α) * f := by
  have := (memLp_fst y z).integrable_sq; have := (memLp_snd y z).integrable_sq
  have := integrable_fst y z; have := integrable_snd y z; have := integrable_mul y z
  rw [show F = _ from funext fun p => h p.1 p.2]
  rw [integral_add, integral_add, integral_add, integral_add, integral_add]
  · simp [integral_const_mul, norm_sq, integral_fst y z (· ^ 2), integral_snd y z (· ^ 2), pair]
  all_goals repeat' first | exact integrable_const _ | exact Integrable.const_mul ‹_› _ | apply Integrable.add

theorem pair_comm : pair y z = pair z y := by simp only [pair, integral_swap y z, mul_comm]
@[simp] theorem pair_self : pair y y = ‖y‖ ^ 2 := by
  rw [pair, joint_self, integral_map (by fun_prop) (by fun_prop), norm_sq]; simp only [sq]

@[simp] theorem d2_nonneg : 0 ≤ d2 y z := Real.sqrt_nonneg _
theorem d2_sq_eq_integral : d2 y z ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint y z := Real.sq_sqrt (by positivity)
theorem d2_sq : d2 y z ^ 2 = ‖y‖ ^ 2 - 2 * pair y z + ‖z‖ ^ 2 := by rw [d2_sq_eq_integral, integral_quad y z 1 (-2) 1 0 0 0]; ring
theorem d2_eq : d2 y z = √(‖y‖ ^ 2 - 2 * pair y z + ‖z‖ ^ 2) := by simp [← d2_sq]
theorem d2_comm : d2 y z = d2 z y := by rw [d2_eq, d2_eq, pair_comm]; ring_nf
@[simp] theorem d2_self : d2 y y = 0 := by rw [d2_eq, pair_self]; ring_nf; simp

theorem sq_le_of_quad {a b c : ℝ} (h : ∀ t, 0 ≤ a * t ^ 2 - 2 * b * t + c) : b ^ 2 ≤ a * c := by
  have := discrim_le_zero (a := a) (b := -2 * b) (c := c) fun t => by linarith [h t]
  unfold discrim at this; linarith

theorem abs_pair_le : |pair y z| ≤ ‖y‖ * ‖z‖ := by
  refine abs_le_of_sq_le_sq (mul_pow ‖y‖ ‖z‖ 2 ▸ sq_le_of_quad fun t => ?_) (mul_nonneg y.norm_nonneg z.norm_nonneg)
  have : 0 ≤ ∫ p, (t * p.1 - p.2) ^ 2 ∂joint y z := by positivity
  rw [integral_quad y z (t ^ 2) (-2 * t) 1 0 0 0] at this; linarith

theorem pair_le : pair y z ≤ ‖y‖ * ‖z‖ := (le_abs_self _).trans (abs_pair_le y z)

theorem mean_sq_le : y.mean ^ 2 ≤ rk (⊤ : α) * ‖y‖ ^ 2 := sq_le_of_quad fun t => by
  have : 0 ≤ ∫ p, (p.1 - t) ^ 2 ∂joint y y := by positivity
  rw [integral_quad y y 1 0 0 (-2 * t) 0 (t ^ 2)] at this; linarith

theorem abs_norm_sub_le : |‖y‖ - ‖z‖| ≤ d2 y z := abs_le_of_sq_le_sq (by rw [d2_sq]; linarith [pair_le y z]) (by simp)

variable {y z}

theorem step_le_iff {s t : ℝ} : y s ≤ z t ↔ ∀ᵐ p ∂joint y z, s ≤ p.1 → t ≤ p.2 := by
  rw [← excess_eq_zero₂, ← joint_real_eq_excess, measureReal_eq_zero_iff, ae_iff]; simp

theorem le_iff_ae : y ≤ z ↔ ∀ᵐ p ∂joint y z, p.1 ≤ p.2 :=
  ⟨fun h => (ae_all_iff.2 fun q : ℚ => step_le_iff.1 (h q)).mono fun _ h => le_of_forall_rat_lt_imp_le fun q l => h q l.le,
    fun h _ => step_le_iff.2 (h.mono fun _ h l => l.trans h)⟩

@[gcongr] theorem mean_mono (h : y ≤ z) : y.mean ≤ z.mean := by
  simpa using integral_mono_ae (integrable_fst y z) (integrable_snd y z) (le_iff_ae.1 h)

theorem eq_of_ae (h : ∀ᵐ p ∂joint y z, p.1 = p.2) : y = z := ext fun t =>
  eq_of_le_of_rk_le (le_iff_ae.2 (h.mono fun _ => Eq.le) t) <| by
    rw [← law_Ici, ← law_Ici, ← joint_fst y z, ← joint_snd y z, Measure.map_congr h]

theorem eq_of_le_of_mean_le (h : y ≤ z) (h' : z.mean ≤ y.mean) : y = z := eq_of_ae <|
  (integral_eq_iff_of_ae_le (integrable_fst y z) (integrable_snd y z) (le_iff_ae.1 h)).1 (by simpa using (mean_mono h).antisymm h')

@[simp] theorem d2_eq_zero : d2 y z = 0 ↔ y = z := by
  refine ⟨fun h => eq_of_ae ?_, fun h => by simp [h]⟩
  have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (memLp_sub y z).integrable_sq).1 (by simp [← d2_sq_eq_integral, h])
  exact this.mono (by simp [sub_eq_zero])

theorem eq_of_le_pair (h : ‖y‖ ^ 2 + ‖z‖ ^ 2 ≤ 2 * pair y z) : y = z :=
  d2_eq_zero.1 (sq_nonpos_iff _ |>.1 (by rw [d2_sq]; linarith))

end GaussianFoundations.Flag
