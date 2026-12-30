-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.FirstLimit.Distance

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge ZeroObject
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] {ξ : ℕ → ℝ} {κ ν : Type}

instance instPreadditiveForall : Preadditive (∀ n, C n) where
  homGroup E F := inferInstanceAs (AddCommGroup (∀ n, E n ⟶ F n))
  add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add ..

section
variable {P P' : ObjectProperty (∀ n, C n)} {E F : P.FullSubcategory}

/-- In the treatment of direct sums, `term` denotes `{ obj E := E.obj n, map f := f.hom n }`. -/
abbrev term (n : ℕ) : P.FullSubcategory ⥤ C n := { obj E := E.obj n, map f := f.hom n }

instance (n) : (term (P := P) n).Additive where
instance instAdditiveFullSubcategoryForallιOfLE (h : P ≤ P') : (ObjectProperty.ιOfLE h).Additive where

@[simp] theorem add_term (f g : E ⟶ F) (n) : (f + g).hom n = f.hom n + g.hom n := rfl
@[simp] theorem sub_term (f g : E ⟶ F) (n) : (f - g).hom n = f.hom n - g.hom n := rfl
@[simp] theorem neg_term (f : E ⟶ F) (n) : (-f).hom n = -f.hom n := rfl
@[simp] theorem zero_term (n) : (0 : E ⟶ F).hom n = 0 := rfl

theorem hasSums (zero : P fun _ => 0) (sum : ∀ {E F}, P E → P F → P fun n => E n ⊞ F n) : HasFiniteBiproducts P.FullSubcategory :=
  have : HasZeroObject P.FullSubcategory := ⟨⟨_, zero⟩, (IsZero.iff_id_eq_zero _).2 (by ext)⟩
  have : HasBinaryBiproducts P.FullSubcategory := ⟨fun E F => hasBinaryBiproduct_of_total
    ⟨⟨_, sum E.2 F.2⟩, ⟨fun _ => biprod.fst⟩, ⟨fun _ => biprod.snd⟩, ⟨fun _ => biprod.inl⟩, ⟨fun _ => biprod.inr⟩,
      by ext; exact biprod.inl_fst, by ext; exact biprod.inl_snd, by ext; exact biprod.inr_fst, by ext; exact biprod.inr_snd⟩
    (ObjectProperty.hom_ext _ (funext fun _ => biprod.total))⟩
  have : HasFiniteProducts P.FullSubcategory := hasFiniteProducts_of_has_binary_and_terminal
  .of_hasFiniteProducts

end

section
variable {S D : Type} [SmallCategory S] [Preadditive S] [SmallCategory D] [Abelian D] (Φ : S ⥤ D) [Φ.Additive] {E F G : S}

theorem map_app (m : Mat κ ν) (f : κ → (E ⟶ F)) (i) : Φ.map (m.app f i) = m.app (fun i => Φ.map (f i)) i := (m.app_natural Φ.mapAddHom f i).symm

variable [HasFiniteBiproducts S] [Finite κ]

theorem ev_map_sum (F : S) : Bijective (ev fun i => Φ.map (biproduct.π (fun _ : κ => F) i)) := by
  let e := (Φ.mapBiproduct fun _ : κ => F).hom
  convert (ev_biproduct (W := Φ.obj F) (ι := κ)).comp ⟨el_injective₂ e, elements_surjective_of_epi e⟩
  ext a i; exact (congrArg (el · a) (biproduct.lift_π (fun i => Φ.map (biproduct.π (fun _ : κ => F) i)) i).symm).trans (elementMap_comp₂ ..)

omit [HasFiniteBiproducts S] in
theorem sup_map [HasBinaryBiproducts S] (f : κ → (E ⟶ G)) (g : κ → (F ⟶ G)) :
    (im fun i => Φ.map (f i)) ⊔ (im fun i => Φ.map (g i)) = im fun i => Φ.map (biprod.desc (f i) (g i)) :=
  le_antisymm (sup_le (im_le_im (Φ.map biprod.inl) (by simp [← Φ.map_comp])) (im_le_im (Φ.map biprod.inr) (by simp [← Φ.map_comp])))
    (im_le_sup (Φ.map biprod.fst) (Φ.map biprod.snd) (by simp [biprod.desc_eq]))

end

theorem shortExact_sum {D : Type} [SmallCategory D] [Abelian D] (E F : D) : IsShortExact (biprod.inl : E ⟶ E ⊞ F) biprod.snd :=
  ⟨_, (ShortComplex.Splitting.ofHasBinaryBiproduct E F).shortExact⟩

variable [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)] [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)]

section
variable {E F G : ∀ n, C n} (s : ∀ n, Extends (E n) (F n) (G n))
include s

theorem IsTame.extension (h : IsTame C ξ E) (k : IsTame C ξ G) : IsTame C ξ F := by
  obtain ⟨⟨b, ⟨r, hr⟩, h⟩, b', ⟨r', hr'⟩, k⟩ := And.intro h k
  choose B l using fun n => (s n).h₀_le (b n) (b' n)
  refine ⟨B, ⟨r + r', (hr.and hr').mono fun n l => (s n).rank.trans_le (add_le_add l.1 l.2)⟩, fun ε p => ?_⟩
  obtain ⟨⟨a, h⟩, a', k⟩ := And.intro (h _ (half_pos p)) (k _ (half_pos p))
  refine ⟨max a a', (h.and k).mono fun n ⟨h, k⟩ => ?_⟩
  have u : a * (ξ n).exp ≤ max a a' * (ξ n).exp := by gcongr; simp
  have v : a' * (ξ n).exp ≤ max a a' * (ξ n).exp := by gcongr; simp
  generalize max a a' * (ξ n).exp = w at *
  rw [h₁_eq (B n), (s n).rank, (s n).degree]
  linarith [l n w, l n (-w), h₁_eq (b n) w, h₁_eq (b' n) w, h₁_anti (b n) u, h₁_anti (b' n) v, h₀_mono (b n) (neg_le_neg u), h₀_mono (b' n) (neg_le_neg v)]

theorem AreConstants.extension (h : AreConstants C E) (k : AreConstants C G) : AreConstants C F := by
  have t := (areConstants_le C 0 _ h).extension s (areConstants_le C 0 _ k)
  refine ⟨fun n => ?_, t.2.1⟩
  obtain ⟨⟨b, d, l⟩, b', d', l'⟩ := And.intro (constant_iff.1 (h.1 n)) (constant_iff.1 (k.1 n))
  refine constant_iff.2 ⟨t.1 n, by simp [(s n).degree, d, d'], ?_⟩
  have e {E : C n} (b : IsBundle E) : Near E 0 0 ↔ h₀ E 0 ≤ 0 := by simp [h₀_le_iff b]
  exact (e (t.1 n)).2 ((((s n).h₀_le b b').2 0).trans (add_nonpos ((e b).1 l) ((e b').1 l')))

end

theorem areConstants_zero : AreConstants C fun _ => 0 :=
  have z n := element_eq_zero_of_isZero (isZero_zero (C n))
  ⟨fun n => constant_of_inj (Spectator.unit (C := C n)).const (ev_unit_inj 0) (adds_zero _ (z n)), 0, .of_forall fun n => (adds_zero _ (z n)).le⟩

instance : HasFiniteBiproducts (TameSeq C ξ) := hasSums (areConstants_le C ξ _ areConstants_zero) (IsTame.extension fun _ => (shortExact_sum ..).extends)
instance : HasFiniteBiproducts (ConstSeq C) := hasSums areConstants_zero (AreConstants.extension fun _ => (shortExact_sum ..).extends)
instance : HasBinaryBiproducts (TameSeq C ξ) := hasBinaryBiproducts_of_finite_biproducts _
instance : HasBinaryBiproducts (ConstSeq C) := hasBinaryBiproducts_of_finite_biproducts _

/-- `(ObjectProperty.ιOfLE (areConstants_le C ξ)).obj U`, as used in `Cat.Frames.long_expr`, `Cat.Frames.reg_of_to`. -/
abbrev ConstSeq.tame (U : ConstSeq C) (ξ : ℕ → ℝ) : TameSeq C ξ := (ObjectProperty.ιOfLE (areConstants_le C ξ)).obj U

namespace LimitCategory
variable (Λ : LimitCategory C ξ)

instance : Λ.lim.Additive where
  map_add {E F f g} := elementMap_ext fun a => by
    have s (E F : TameSeq C ξ) := Λ.exact (biprod.inl : E ⟶ E ⊞ F) biprod.snd fun n =>
      ⟨_, ((ShortComplex.Splitting.ofHasBinaryBiproduct E F).map (term n)).shortExact⟩
    have z E F : Λ.lim.map (0 : E ⟶ F) = 0 := by simpa only [← Functor.map_comp, biprod.inl_snd] using (s E F).1
    have c {E F G} (f : E ⟶ F) (g : F ⟶ G) a : el (Λ.lim.map g) (el (Λ.lim.map f) a) = el (Λ.lim.map (f ≫ g)) a := by simp
    obtain ⟨b, e⟩ := (elements_exact_of_exact (s E E).2.exact (el (Λ.lim.map (biprod.lift (𝟙 E) (𝟙 E))) a - el (Λ.lim.map biprod.inr) a)).1
      (by simp [c, -Functor.map_comp])
    obtain rfl : b = a := by simpa [c, z, -Functor.map_comp] using congrArg (el (Λ.lim.map biprod.fst)) e
    symm; simpa [c, -Functor.map_comp, eq_sub_iff_add_eq] using congrArg (el (Λ.lim.map (biprod.desc f g))) e

instance : Λ.strict.Additive := inferInstance

variable (E : TameSeq C ξ)

theorem tendsto_rank_obj : Tendsto (fun n => rank (E.obj n)) (hyperfilter ℕ) (𝓝 (rank (Λ.lim.obj E))) := by
  have := Λ.tendsto_rank (𝟙 E)
  simp only [← size_ofSubobject rank] at this
  simpa [-size_ofSubobject] using this

theorem tendsto_degree : Tendsto (fun n => degree (E.obj n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (degree (Λ.lim.obj E))) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨a, h⟩ := E.2.2.2 _ (half_pos p)
  obtain ⟨w, ⟨-, k⟩, l⟩ := ((eventually_near (Λ.bundle E) (half_pos p)).and (eventually_ge_atTop a)).exists
  rw [← h₀_le_iff (Λ.bundle E)] at k
  filter_upwards [h, Metric.tendsto_nhds.1 ((Λ.tendsto_h₀ E w).sub ((Λ.tendsto_rank_obj E).const_mul w)) _ (half_pos p)] with n h d
  have q := (ξ n).exp_pos
  have u : h₁ (E.obj n) (w * (ξ n).exp) / (ξ n).exp ≤ ε / 2 := by
    rw [div_le_iff₀ q]; linarith [h₁_anti (E.2.1 n) (mul_le_mul_of_nonneg_right l q.le), h₀_nonneg (E.obj n) (-(a * (ξ n).exp))]
  have v := div_nonneg (h₁_nonneg (E.obj n) (w * (ξ n).exp)) q.le
  rw [h₁_eq (E.2.1 n), sub_div, sub_div, mul_right_comm, mul_div_cancel_right₀ _ q.ne'] at u v
  rw [Real.dist_eq, abs_lt] at d ⊢
  constructor <;> linarith [h₁_eq (Λ.bundle E) w, h₁_nonneg (Λ.lim.obj E) w]

theorem tendsto_h₁ (w) : Tendsto (fun n => h₁ (E.obj n) (w * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (h₁ (Λ.lim.obj E) w)) := by
  rw [h₁_eq (Λ.bundle E)]
  exact (((Λ.tendsto_h₀ E w).sub ((Λ.tendsto_rank_obj E).const_mul w)).sub (Λ.tendsto_degree E)).congr fun n => by rw [h₁_eq (E.2.1 n)]; field_simp

theorem constant (U : ConstSeq C) : IsConstant (Λ.strict.obj U) := by
  choose b d l using fun n => constant_iff.1 (U.2.1 n)
  refine constant_iff.2 ⟨Λ.bundle _, tendsto_nhds_unique (Λ.tendsto_degree (U.tame ξ)) (by simp [d]), ?_⟩
  simpa using (h₀_le_iff (Λ.bundle _)).1 (le_of_tendsto' (Λ.tendsto_h₀ (U.tame ξ) 0) fun n =>
    div_nonpos_of_nonpos_of_nonneg ((h₀_le_iff (b n)).2 (by simpa using l n)) (Real.exp_nonneg _))

theorem rank_strict {U : ConstSeq C} {r} (h : ∀ n, rank (U.obj n) = r) : rank (Λ.strict.obj U) = r :=
  tendsto_nhds_unique (Λ.tendsto_rank_obj (U.tame ξ)) (by simp [h])

theorem exists_strict {r : ℝ} (h : 0 ≤ r) : ∃ U : ConstSeq C, rank (Λ.strict.obj U) = r ∧ ∀ n, rank (U.obj n) = r := by
  choose U c e using fun n => Rules.exists_constant (C := C n) h
  exact ⟨⟨U, c, r, .of_forall fun n => (e n).le⟩, Λ.rank_strict e, e⟩

end LimitCategory
end GaussianFoundations.Cat
