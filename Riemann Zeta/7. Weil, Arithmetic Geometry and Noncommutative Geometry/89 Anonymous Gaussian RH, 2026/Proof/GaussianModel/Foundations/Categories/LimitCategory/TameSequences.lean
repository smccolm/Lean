-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.LimitCategory.TermInequalities
import GaussianModel.Foundations.Categories.LimitCategory.LimitMeasures

noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits MonoidalCategory Statement Bridge Filter Topology MeasureTheory
variable {ξ : ℕ → ℝ} {g g' : ℕ → ℝ → ℝ}

/-- Predicate for tame sequences used in `Cat.Build.tails`, `Cat.Build.upper`. -/
def Slight (ξ : ℕ → ℝ) (g : ℕ → ℝ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ n in hyperfilter ℕ, g n (a * (ξ n).exp) / (ξ n).exp ≤ ε

namespace Slight

theorem mono (h : Slight ξ g) (l : ∀ n w, 0 ≤ w → g' n w ≤ g n w) : Slight ξ g' := fun ε p => by
  filter_upwards [h ε p, eventually_ge_atTop 0] with a h _
  exact h.mono fun n h => by grw [l _ _ (by positivity), h]

theorem add (h : Slight ξ g) (k : Slight ξ g') : Slight ξ fun n w => g n w + g' n w := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with a h k
  filter_upwards [h, k] with n h k using by grw [add_div, h, k, add_halves]

theorem of_tendsto (h : ∀ a, Tendsto (fun n => g n (a * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 0)) : Slight ξ g :=
  fun _ p => .of_forall fun a => (h a).eventually_le_const p

theorem mul {r : ℕ → ℝ} (h : Tendsto r (hyperfilter ℕ) (𝓝 0)) : Slight ξ fun n w => w * r n :=
  of_tendsto fun a => by simpa [mul_right_comm a] using h.const_mul a

theorem lim (h : Slight ξ g) {G : ℝ → ℝ} (t : ∀ a, Tendsto (fun n => g n (a * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (G a))) {ε} (p : 0 < ε) :
    ∀ᶠ a in atTop, G a ≤ ε := (h ε p).mono fun a => le_of_tendsto (t a)

end Slight

variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)]

omit [∀ (n : ℕ), Rules (C n)] in
omit [(n : ℕ) → SymmetricCategory (C n)] in
omit [(n : ℕ) → MonoidalCategory (C n)] in
theorem tame_of {E : ∀ n, C n} (b : ∀ n, IsBundle (E n)) (r : ∃ r, ∀ᶠ n in hyperfilter ℕ, rank (E n) ≤ r) (u : Slight ξ fun n w => h₀ (E n) (-w))
    (l : Slight ξ fun n => h₁ (E n)) : IsTame C ξ E :=
  ⟨b, r, fun ε p => (u.add l ε p).exists.imp fun _ h => h.mono fun _ => (div_le_iff₀ (Real.exp_pos _)).1⟩

variable (E F : TameSeq C ξ)

omit [∀ (n : ℕ), Rules (C n)] in
omit [(n : ℕ) → SymmetricCategory (C n)] in
omit [(n : ℕ) → MonoidalCategory (C n)] in
theorem isBundle_obj (n) : IsBundle (E.obj n) := E.2.1 n

omit [∀ (n : ℕ), Rules (C n)] in
omit [(n : ℕ) → SymmetricCategory (C n)] in
omit [(n : ℕ) → MonoidalCategory (C n)] in
theorem bounded {X : ∀ n, C n} (h : ∀ n, rank (X n) ≤ rank (E.obj n)) : ∃ r, ∀ᶠ n in hyperfilter ℕ, rank (X n) ≤ r :=
  E.2.2.1.imp fun _ k => k.mono fun n => (h n).trans

theorem tails : Slight ξ fun n w => h₀ (E.obj n) (-w) + h₁ (E.obj n) w := fun ε p => by
  obtain ⟨a, h⟩ := E.2.2.2 ε p
  refine (eventually_ge_atTop a).mono fun b l => h.mono fun n h => (div_le_iff₀ (Real.exp_pos _)).2 (le_trans ?_ h)
  have l := mul_le_mul_of_nonneg_right l (ξ n).exp_nonneg
  generalize a * _ = v, b * _ = w at l
  obtain ⟨⟨X, x⟩, Y, y⟩ := And.intro (exists_h₀ (isBundle_obj E n) (-w)) (exists_h₀ (isBundle_obj E n) w)
  simp only [h₁_eq (isBundle_obj E n)]
  grw [← x, ← y, ← le_h₀ (isBundle_obj E n) (-v) X, ← le_h₀ (isBundle_obj E n) v Y]
  simp only [sz, chi]; nlinarith [rank_le Y, Rules.rank_nonneg (X : C n)]

theorem upper : Slight ξ fun n w => h₀ (E.obj n) (-w) := (tails E).mono fun _ _ _ => le_add_of_nonneg_right (h₁_nonneg ..)
theorem lower : Slight ξ fun n => h₁ (E.obj n) := (tails E).mono fun _ _ _ => le_add_of_nonneg_left (h₀_nonneg ..)

theorem tame_sub (X : ∀ n, Subobject (E.obj n)) (l : Slight ξ fun n => h₁ (X n : C n)) : IsTame C ξ fun n => X n :=
  tame_of (fun n => bundle_mono (isBundle_obj E n) (X n).arrow) (bounded E fun _ => rank_le _)
    ((upper E).mono fun n w _ => by simpa using h₀_sub_le (isBundle_obj E n) (X n) (le_refl (-w))) l

/-- Construction for tame sequences used in `Cat.Build.num_iso`, `Cat.Build.num_add`. -/
scoped instance instPreadditiveForall : Preadditive (∀ n, C n) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ n, X n ⟶ Y n))
  add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add ..

omit [∀ (n : ℕ), Rules (C n)] in
omit [(n : ℕ) → SymmetricCategory (C n)] in
omit [(n : ℕ) → MonoidalCategory (C n)] in
theorem term_ext {E F : TameSeq C ξ} {f g : E ⟶ F} (h : ∀ n, f.hom n = g.hom n) : f = g := ObjectProperty.hom_ext _ (funext h)

scoped instance : Nonempty (TameSeq C ξ) := ⟨𝟙_ _⟩

scoped instance : MonoidalPreadditive (TameSeq C ξ) :=
  ⟨term_ext fun _ => MonoidalPreadditive.whiskerLeft_zero, term_ext fun _ => MonoidalPreadditive.zero_whiskerRight,
    fun _ _ => term_ext fun _ => MonoidalPreadditive.whiskerLeft_add .., fun _ _ => term_ext fun _ => MonoidalPreadditive.add_whiskerRight ..⟩

omit [∀ (n : ℕ), Rules (C n)] in
omit [(n : ℕ) → SymmetricCategory (C n)] [(n : ℕ) → Numbers (C n)] in
omit [(n : ℕ) → MonoidalCategory (C n)] in
theorem adds_biprod {n} (χ : C n → ℝ) [Adds χ] (X Y : C n) : χ (X ⊞ Y) = χ X + χ Y := Adds.out (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

omit [∀ (n : ℕ), Rules (C n)] in
omit [(n : ℕ) → SymmetricCategory (C n)] [(n : ℕ) → Numbers (C n)] in
omit [(n : ℕ) → MonoidalCategory (C n)] in
theorem biprod_zero {n} {X Y : C n} (a : FreydMitchellElements (X ⊞ Y)) (h : el biprod.fst a = 0) (k : el biprod.snd a = 0) : a = 0 := by
  rw [← elementMap_id a, ← biprod.total, elementMap_add]; simp [h, k]

theorem tame_biprod : IsTame C ξ fun n => E.obj n ⊞ F.obj n := by
  have b n := bundle_ext _ _ (isBundle_obj E n) (isBundle_obj F n) biprod_zero
  have l n := h₀_le_add _ _ (isBundle_obj E n) (isBundle_obj F n) biprod_zero
  obtain ⟨⟨r, h⟩, s, k⟩ := And.intro E.2.2.1 F.2.2.1
  refine tame_of b ⟨r + s, (h.and k).mono fun n h => by grw [adds_biprod rank, h.1, h.2]⟩ (((upper E).add (upper F)).mono fun _ _ _ => l ..)
    (((lower E).add (lower F)).mono fun n w _ => ?_)
  rw [h₁_eq_chi (b n), h₁_eq_chi (isBundle_obj E n), h₁_eq_chi (isBundle_obj F n), adds_biprod (chi w)]; linarith [l n w]

scoped instance : HasBinaryBiproducts (TameSeq C ξ) := ⟨fun E F => hasBinaryBiproduct_of_total
  ⟨⟨_, tame_biprod E F⟩, ⟨fun _ => biprod.fst⟩, ⟨fun _ => biprod.snd⟩, ⟨fun _ => biprod.inl⟩, ⟨fun _ => biprod.inr⟩, term_ext fun _ => biprod.inl_fst,
    term_ext fun _ => biprod.inl_snd, term_ext fun _ => biprod.inr_fst, term_ext fun _ => biprod.inr_snd⟩ (term_ext fun _ => biprod.total)⟩

/-- `(Statement.slopes (E.obj n)).map (· / (ξ n).exp)`, as used in `Cat.Build.mass_scaled`, `Cat.Build.mean_scaled`. -/
def scaled (n : ℕ) : Measure ℝ := (Statement.slopes (E.obj n)).map (· / (ξ n).exp)

instance (n) : Moment (scaled E n) := by
  have := slopes_finite (isBundle_obj E n)
  unfold scaled
  exact ⟨(integrable_map_measure aestronglyMeasurable_id (by fun_prop)).2 ((Rules.slopes_moment (isBundle_obj E n)).1.div_const _)⟩

@[simp] theorem mass_scaled (n) : (scaled E n).real .univ = rank (E.obj n) := (map_measureReal_apply (by fun_prop) .univ).trans (slopes_real (isBundle_obj E n))

@[simp] theorem mean_scaled (n) : ∫ x, x ∂scaled E n = degree (E.obj n) / (ξ n).exp := by
  rw [scaled, integral_map (by fun_prop) (by fun_prop), integral_div, (Rules.slopes_moment (isBundle_obj E n)).2]

omit [∀ (n : ℕ), Rules (C n)] in
omit [(n : ℕ) → SymmetricCategory (C n)] in
omit [(n : ℕ) → MonoidalCategory (C n)] in
@[simp] theorem ramp_scaled_eq_h0_div (n w) : positivePartIntegral (scaled E n) w = h₀ (E.obj n) (w * (ξ n).exp) / (ξ n).exp := by
  rw [scaled, positivePartIntegral, integral_map (by fun_prop) (by fun_prop), h₀, ← integral_div]; simp [← max_div_div_right (ξ n).exp_nonneg, add_div]

theorem exists_slopes : ∃ μ, Moment μ ∧ Converges (hyperfilter ℕ) (scaled E) μ := by
  obtain ⟨r, h⟩ := E.2.2.1
  refine exists_converges (r := r) (by simpa) fun ε p => ?_
  filter_upwards [upper E ε p, lower E ε p] with a h k
  filter_upwards [h, k] with n h k using ⟨by simpa using h, by simpa [h₁_eq (isBundle_obj E n), sub_div, mul_right_comm a (ξ n).exp] using k⟩

/-- `(exists_slopes E).choose`, as used in `Cat.Build.law_tensor`, `Cat.Build.to_h₀`. -/
def law := (exists_slopes E).choose

/-- `((law E).real .univ, ∫ x, x ∂law E)`, as used in `Cat.Build.num_tensor`, `Cat.Build.num_eq_zero`. -/
def num : ℝ × ℝ := ((law E).real .univ, ∫ x, x ∂law E)

instance : Moment (law E) := (exists_slopes E).choose_spec.1

theorem converges : Converges (hyperfilter ℕ) (scaled E) (law E) := (exists_slopes E).choose_spec.2
theorem to_rank : Tendsto (fun n => rank (E.obj n)) (hyperfilter ℕ) (𝓝 (num E).1) := (converges E).mass.congr (by simp)
theorem to_degree : Tendsto (fun n => degree (E.obj n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (num E).2) := (converges E).mean.congr (by simp)

theorem to_h₀ (w) : Tendsto (fun n => h₀ (E.obj n) (w * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (positivePartIntegral (law E) w)) :=
  ((converges E).ramp w).congr (by simp)

theorem to_chi (w) : Tendsto (fun n => chi (w * (ξ n).exp) (E.obj n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 ((num E).2 + w * (num E).1)) :=
  ((to_degree E).add ((to_rank E).const_mul w)).congr fun n => by rw [chi]; field_simp

theorem law_tensor : law (E ⊗ F) = law E ∗ law F := HarderNarasimhanLattice.measure_ext_of_integral_posPart_add Moment.integrable Moment.integrable fun w =>
  tendsto_nhds_unique ((converges _).ramp w) <| ((converges E).conv (converges F) w).congr fun n => by
    have := slopes_finite (isBundle_obj E n); have := slopes_finite (isBundle_obj F n)
    exact congrArg (positivePartIntegral · w) ((Measure.map_conv_addMonoidHom (.mk' (· / (ξ n).exp) (add_div · · _)) (measurable_id.div_const _)).symm.trans
      (congrArg _ (Rules.slopes_tensor (isBundle_obj E n) (isBundle_obj F n)).symm))

theorem num_tensor : num (E ⊗ F) = ((num E).1 * (num F).1, (num E).1 * (num F).2 + (num F).1 * (num E).2) :=
  Prod.ext (tendsto_nhds_unique (to_rank _) (((to_rank E).mul (to_rank F)).congr fun n => (Rules.rank_tensor _ (isBundle_obj E n)).symm))
    (tendsto_nhds_unique (to_degree _) ((((to_rank E).mul (to_degree F)).add ((to_rank F).mul (to_degree E))).congr fun n =>
      show _ = degree (E.obj n ⊗ F.obj n) / _ by rw [Rules.degree_tensor _ (isBundle_obj E n)]; ring))

theorem num_eq_zero (h : (num E).1 = 0) : num E = 0 := by simp [num, Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 h)]

end GaussianFoundations.Cat.Build
