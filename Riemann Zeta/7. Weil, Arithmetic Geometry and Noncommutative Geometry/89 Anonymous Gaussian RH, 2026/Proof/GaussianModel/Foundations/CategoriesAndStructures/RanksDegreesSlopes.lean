-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.Elements
import GaussianModel.Foundations.Statement.Category
import GaussianModel.Foundations.Ultralimits.Quotient

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement MeasureTheory Filter Topology
variable {C : Type} [SmallCategory C] [Abelian C] {A B E F Q W W' : C} {ι κ : Type} [Finite ι] [Finite κ] {X' X Y Z : SumSubobject W ι}

theorem sum_induction {P : ∀ (ι : Type) [Finite ι], Prop} (equiv : ∀ {ι κ : Type} [Finite ι] [Finite κ], ι ≃ κ → P ι → P κ)
    (empty : P PEmpty) (sum : ∀ {ι : Type} [Finite ι], P ι → P (ι ⊕ Unit)) (ι : Type) [Finite ι] : P ι :=
  Finite.induction_empty_option (P := fun ι => ∀ [Finite ι], P ι) (fun e h _ => have := Finite.of_equiv _ e.symm; equiv e h)
    empty (fun h _ => equiv (Equiv.optionEquivSumPUnit _).symm (sum h)) ι

/-- Conditions for ranks degrees slopes with fields `out`. See `Bridge.adds`. -/
class Adds (χ : C → ℝ) : Prop where
  out {S : ShortComplex C} : S.ShortExact → χ S.X₂ = χ S.X₁ + χ S.X₃

/-- `χ (exists_im X).choose`, as used in `Bridge.size_im`, `Bridge.size_bot`. -/
def size (χ : C → ℝ) (X : SumSubobject W ι) : ℝ := χ (exists_im X).choose

section
variable (χ : C → ℝ) [Adds χ]

theorem adds {k : A ⟶ B} {q : B ⟶ Q} [Mono k] [Epi q] (h : Exact (el k) (el q)) : χ B = χ A + χ Q :=
  (shortComplex_exact_of_exact_el h).elim fun _ e => Adds.out { exact := e }

theorem adds_zero (h : ∀ a : FreydMitchellElements A, a = 0) : χ A = 0 := by
  simpa using adds χ (k := 𝟙 A) (q := 𝟙 A) fun a => by simpa using h a

theorem adds_iso (u : A ⟶ B) [Mono u] [Epi u] : χ A = χ B := by
  obtain ⟨K, k, _, h⟩ := exists_ker u
  rw [adds χ h, adds_zero χ (A := K) fun a => by simpa using h.apply_apply_eq_zero a, zero_add]

theorem size_im {f : ι → (A ⟶ W)} (hf : Injective (ev f)) : size χ (im f) = χ A := by
  have key {B} (g : ι → (B ⟶ W)) (hg : Injective (ev g)) (e : im g = im f) : χ B = χ A := by
    obtain ⟨u, rfl⟩ := exists_lift hf e.le
    have := mono_of_ev hg
    have : Epi u := epi_iff.2 fun a => (im_le.1 e.ge a).imp fun b h => hf (by simpa using h)
    exact adds_iso χ u
  obtain ⟨g, hg, e⟩ := (exists_im (im f)).choose_spec
  exact key g hg e

theorem IsQuot.size (h : IsQuot X' X Q) : χ Q = size χ X - size χ X' := by
  obtain ⟨l, A, f, q, hf, rfl, _, hq⟩ := h
  obtain ⟨B, g, hg, rfl⟩ := exists_im X'
  obtain ⟨u, rfl⟩ := exists_lift hf l
  have := mono_of_ev hg
  rw [size_im χ hf, size_im χ hg, adds χ (k := u) (q := q) fun a => by simp [hq, mem_im, hf.eq_iff]]; ring

theorem size_exact (m : Mat ι κ) (X : SumSubobject W ι) : size χ (X ⊓ ker m) + size χ (X.map m) = size χ X := by
  obtain ⟨B, g, hg, e⟩ := exists_im (X.map m)
  obtain ⟨A, f, hf, rfl⟩ := exists_im X
  rw [map_im] at e ⊢
  obtain ⟨u, hu⟩ := exists_lift hg e.ge
  have : IsQuot (im f ⊓ ker m) (im f) B := ⟨inf_le_left, A, f, u, hf, rfl,
    epi_iff.2 fun a => (im_le.1 e.le a).imp fun b h => hg (by rwa [← hu, ev_comp] at h), fun a => by
      rw [← map_eq_zero_iff _ hg, ← ev_comp, hu]; simp⟩
  rw [← e, size_im χ hg, this.size χ]; ring

@[simp] theorem size_bot : size χ (⊥ : SumSubobject W ι) = 0 := by simpa using size_exact χ (1 : Mat ι ι) (⊥ : SumSubobject W ι)

theorem size_map {f : Mat ι κ} {Y : SumSubobject W κ} (h : ∀ x ∈ X, f.app x = 0 → x = 0) (e : X.map f = Y) : size χ Y = size χ X := by
  have : X ⊓ ker f = ⊥ := le_bot_iff.1 fun x hx => h x hx.1 hx.2
  simpa [this, e] using size_exact χ f X

theorem size_split (X : SumSubobject W (ι ⊕ κ)) : size χ X = size χ (X.map .fst) + size χ (X.comap .inr) := by
  rw [← size_exact χ .fst, add_comm]; congr 1
  refine size_map χ (f := .inr) (fun x _ h => by simpa [funext_iff] using h) ?_
  rw [map_comap_eq, inf_comm]; congr 1; ext x
  exact ⟨by rintro ⟨x, -, rfl⟩; simp, fun h => ⟨fun k => x (.inr k), trivial, by simp_all [funext_iff]⟩⟩

@[simp] theorem size_prod (X : SumSubobject W ι) (Y : SumSubobject W κ) : size χ (X.prod Y) = size χ X + size χ Y := by simp [size_split χ (X.prod Y)]

theorem size_modular (X Y : SumSubobject W ι) : size χ (X ⊔ Y) + size χ (X ⊓ Y) = size χ X + size χ Y := by
  rw [← size_prod χ X Y, ← size_exact χ (.fst + .snd) (X.prod Y), ← Lin.Sub.sup_eq_map, add_comm]; congr 1
  refine (size_map χ (f := .pair 1 (-1)) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)).symm
  · rw [map_le_iff]; intro x h; simpa [funext_iff] using h
  · have e i : x (.inl i) = -x (.inr i) := by simp_all [funext_iff, eq_neg_iff_add_eq_zero]
    refine ⟨fun k => x (.inl k), ⟨(mem_prod.1 h.1).1, ?_⟩, by simp [funext_iff, e]⟩
    simp only [e]; exact neg_mem (s := Y) (mem_prod.1 h.1).2

@[simp] theorem size_reindex (e : ι ≃ κ) (X : SumSubobject W ι) : size χ (X.reindex e) = size χ X := by
  obtain ⟨Q, h⟩ := exists_quot (bot_le (a := X))
  simpa using ((h.reindex e).size χ).symm.trans (h.size χ)

@[simp] theorem push_bot (u : W ⟶ W') [IsIso u] : push u (⊥ : SumSubobject W ι) = ⊥ := (pushHom u).map_bot
@[simp] theorem push_top (u : W ⟶ W') [IsIso u] : push u (⊤ : SumSubobject W ι) = ⊤ := (pushHom u).map_top

@[simp] theorem size_push (u : W ⟶ W') [IsIso u] (X : SumSubobject W ι) : size χ (push u X) = size χ X := by
  obtain ⟨Q, h⟩ := exists_quot (bot_le (a := X))
  simpa using ((h.push u).size χ).symm.trans (h.size χ)

@[simp] theorem size_top : size χ (⊤ : SumSubobject W ι) = Nat.card ι * χ W := by
  refine sum_induction (P := fun ι _ => size χ (⊤ : SumSubobject W ι) = Nat.card ι * χ W) (fun e h => ?_) ?_ (fun h => ?_) ι
  · rw [← Nat.card_congr e, ← h, ← size_reindex χ e, reindex_top]
  · simp [show (⊤ : SumSubobject W PEmpty) = ⊥ by ext; simp [funext_iff]]
  · rw [← Lin.Sub.prod_top, size_prod, h, Nat.card_sum, (isQuot_top W).size χ]; simp; ring

end

variable [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]

instance : Adds (rank (C := C)) := ⟨Rules.rank_add⟩
instance : Adds (degree (C := C)) := ⟨Rules.degree_add⟩

/-- Local notation for `size rank`. -/
scoped notation "rnk" => size rank
/-- Local notation for `size degree`. -/
scoped notation "dgr" => size degree

@[gcongr] theorem subobjectRank_mono (l : X ≤ Y) : rnk X ≤ rnk Y := by
  obtain ⟨Q, h⟩ := exists_quot l
  linarith [h.size rank, Rules.rank_nonneg Q]

theorem subobjectRank_nonneg (X : SumSubobject W ι) : 0 ≤ rnk X := by simpa using subobjectRank_mono (bot_le (a := X))

omit [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] in
theorem element_eq_zero_of_isZero (h : IsZero A) (a : FreydMitchellElements A) : a = 0 := by rw [← elementMap_id a, h.eq_of_src (𝟙 A) 0, elementMap_zero]

theorem eq_of_size (l : X ≤ Y) (r : rnk Y ≤ rnk X) (d : dgr Y ≤ dgr X) : X = Y := by
  obtain ⟨Q, h⟩ := exists_quot l
  have z : IsZero Q := by_contra fun n => by
    linarith [h.size degree, Rules.length_pos (by linarith [h.size rank, subobjectRank_mono l]) n]
  obtain ⟨A, f, q, -, rfl, -, hq⟩ := h.out
  exact l.antisymm (im_le.2 fun a => (hq a).1 (element_eq_zero_of_isZero z _))

theorem dgr_le_of_le_of_rnk_le (l : X ≤ Y) (r : rnk Y ≤ rnk X) : dgr X ≤ dgr Y :=
  not_lt.1 fun h => h.ne (by rw [eq_of_size l r h.le])

theorem IsQuot.forall (h : IsQuot X' X Q) (p : ℝ → ℝ → Prop) :
    (∀ Y : Subobject Q, p (rank (Y : C)) (degree (Y : C))) ↔ ∀ Z, X' ≤ Z → Z ≤ X → p (rnk Z - rnk X') (dgr Z - dgr X') := by
  refine ⟨fun H Z l l' => ?_, fun H Y => ?_⟩
  · obtain ⟨Y, k⟩ := h.exists_subobject l l'
    rw [← k.size rank, ← k.size degree]; exact H Y
  · obtain ⟨Z, l, k⟩ := h.exists_between Y
    rw [k.size rank, k.size degree]; exact H Z k.le l

/-- Conditions for ranks degrees slopes with fields `le`, `max`. See `Bridge.sat_bot`. -/
structure Sat (X' X : SumSubobject W ι) : Prop where
  le : X' ≤ X
  max (Z : SumSubobject W ι) : X' ≤ Z → Z ≤ X → rnk Z = rnk X' → dgr Z ≤ dgr X'

theorem IsQuot.bundle_iff (h : IsQuot X' X Q) : IsBundle Q ↔ Sat X' X := by
  have : IsBundle Q ↔ ∀ Y : Subobject Q, rank (Y : C) = 0 → degree (Y : C) ≤ 0 := forall₂_congr fun Y r =>
    ⟨by rintro rfl; exact (adds_zero degree (element_eq_zero_of_isZero ((isZero_zero C).of_iso Subobject.botCoeIsoZero))).le, fun d => by
      rw [← Y.mk_arrow, Subobject.mk_eq_bot_iff_zero]
      exact IsZero.eq_of_src (by_contra fun n => (Rules.length_pos r n).not_ge d) _ _⟩
  rw [this, h.forall fun r d => r = 0 → d ≤ 0]
  simp only [sub_eq_zero, sub_nonpos]
  exact ⟨.mk h.le, Sat.max⟩

theorem Sat.le_of_null (h : Sat X' X) (l : Z ≤ X) (r : rnk (X' ⊔ Z) ≤ rnk X') : Z ≤ X' :=
  sup_eq_left.1 (eq_of_size le_sup_left r (h.max _ le_sup_left (sup_le h.le l) (r.antisymm (subobjectRank_mono le_sup_left)))).symm

omit [MonoidalCategory C] [SymmetricCategory C] [Rules C] in
theorem Sat.mono (h : Sat X' X) (l : X' ≤ Y) (l' : Y ≤ X) : Sat X' Y := ⟨l, fun Z a b => h.max Z a (b.trans l')⟩

theorem exists_sat (l : X' ≤ X) : ∃ Z, X' ≤ Z ∧ rnk Z = rnk X' ∧ Sat Z X := by
  obtain ⟨Q, h⟩ := exists_quot l
  obtain ⟨T, t : rank (T : C) = 0, ht⟩ := Rules.exists_torsion Q
  obtain ⟨Z, l', k⟩ := h.exists_between T
  have r : rnk Z = rnk X' := by linarith [k.size rank]
  have := (h.forall fun r d => r = 0 → d ≤ degree (T : C)).1 fun Y y => by
    have e χ [Adds χ] := size_im χ (ev_unit_inj (Y.ofLE T (ht y)))
    simpa [e] using dgr_le_of_le_of_rnk_le (le_top (a := im fun _ : Unit => Y.ofLE T (ht y))) (by simp [e, t, y])
  exact ⟨Z, k.le, r, l', fun Y a b c => by linarith [this Y (k.le.trans a) b (by linarith), k.size degree]⟩

theorem sat_bot (h : IsBundle W) (X : SumSubobject W ι) : Sat ⊥ X := by
  suffices ∀ Z : SumSubobject W ι, rnk Z = 0 → dgr Z ≤ 0 from ⟨bot_le, fun Z _ _ => by simpa using this Z⟩
  refine sum_induction (P := fun ι _ => ∀ Z : SumSubobject W ι, rnk Z = 0 → dgr Z ≤ 0) (fun e h Z => ?_) (fun Z => ?_) (fun k Z r => ?_) ι
  · simpa using h (Z.reindex e.symm)
  · simp [show Z = ⊥ from le_bot_iff.1 fun _ _ => by simp [funext_iff]]
  · rw [size_split] at r ⊢
    rw [add_eq_zero_iff_of_nonneg (subobjectRank_nonneg _) (subobjectRank_nonneg _)] at r
    exact add_nonpos (k _ r.1) (by simpa using ((isQuot_top W).bundle_iff.1 h).max _ bot_le le_top (by simpa using r.2))

theorem bundle_of_inj (h : IsBundle W) {f : ι → (A ⟶ W)} (hf : Injective (ev f)) : IsBundle A :=
  (isQuot_im hf).bundle_iff.2 (sat_bot h _)

/-- `∀ Y : Subobject E, degree (Y : C) ≤ a * rank (Y : C) + m`, as used in `Bridge.near_iff`, `Bridge.Near.tensor`. -/
def Near (E : C) (a m : ℝ) : Prop := ∀ Y : Subobject E, degree (Y : C) ≤ a * rank (Y : C) + m

variable {a b m m' ε : ℝ}

theorem IsQuot.near_iff (h : IsQuot X' X Q) : Near Q a m ↔ ∀ Z, X' ≤ Z → Z ≤ X → dgr Z - dgr X' ≤ a * (rnk Z - rnk X') + m :=
  h.forall fun r d => d ≤ a * r + m

theorem near_iff (h : IsBundle E) : Near E a m ↔ ∫ s, max (s - a) 0 ∂slopes E ≤ m := by
  simp only [sub_eq_add_neg, isLUB_le_iff (Rules.slopes_max (-a) h).isLUB, mem_upperBounds, Set.forall_mem_range]
  exact forall_congr' fun Y => by constructor <;> intro <;> linarith

theorem slopes_finite (h : IsBundle E) : IsFiniteMeasure (slopes E) := ⟨by simp [Rules.slopes_mass h]⟩
theorem slopes_real (h : IsBundle E) : (slopes E).real .univ = rank E := by simp [Measure.real, Rules.slopes_mass h, Rules.rank_nonneg]

theorem integrable_sub (h : IsBundle E) (a : ℝ) : Integrable (fun s => s - a) (slopes E) :=
  have := slopes_finite h; (Rules.slopes_moment h).1.sub (integrable_const a)

theorem Near.tensor (hE : IsBundle E) (hF : IsBundle F) (h : Near E a m) (k : Near F b m') :
    Near (E ⊗ F) (a + b) (rank F * m + rank E * m') := by
  have := slopes_finite hE; have := slopes_finite hF
  have i := (integrable_sub hE a).pos_part.comp_fst (slopes F)
  have j := (integrable_sub hF b).pos_part.comp_snd (slopes E)
  rw [near_iff ‹_›] at h k
  rw [near_iff (Rules.bundle_tensor hE hF), Rules.slopes_tensor hE hF, Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (i.add j) (.of_forall fun p => ?_)).trans ?_
  · dsimp; grind
  rw [integral_add' i j, integral_fun_fst fun s => max (s - a) 0, integral_fun_snd fun s => max (s - b) 0, slopes_real hE, slopes_real hF]
  exact add_le_add (mul_le_mul_of_nonneg_left h (Rules.rank_nonneg _)) (mul_le_mul_of_nonneg_left k (Rules.rank_nonneg _))

theorem tendsto_tail {μ : Measure ℝ} {f : ℝ → ℝ} (c : Continuous f) (h : Integrable f μ) :
    Tendsto (fun a => ∫ s, max (f s - a) 0 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := fun a s => max (f s - a) 0) (f := fun _ => 0) _
    (.of_forall fun _ => by fun_prop) ((eventually_ge_atTop 0).mono fun a p => .of_forall fun s => by dsimp; grind) h.abs
    (.of_forall fun s => tendsto_const_nhds.congr' ((eventually_ge_atTop (f s)).mono fun a p => by simp [p]))

theorem eventually_near (h : IsBundle E) (p : 0 < ε) : ∀ᶠ a in atTop, Near E a ε ∧ Near E (-a) (degree E + a * rank E + ε) := by
  have := slopes_finite h
  obtain ⟨i, e⟩ := Rules.slopes_moment h
  filter_upwards [(tendsto_tail continuous_id i).eventually_le_const p,
    (tendsto_tail continuous_neg i.neg).eventually_le_const p] with a h0 h1
  refine ⟨(near_iff h).2 h0, (near_iff h).2 ?_⟩
  have j : Integrable (fun s => max (-s - a) 0) (slopes E) := (i.neg.sub (integrable_const a)).pos_part
  simp only [show ∀ s, max (s - -a) 0 = (s - -a) + max (-s - a) 0 by grind]
  rw [integral_add (integrable_sub h _) j, integral_sub (f := fun s => s) i (integrable_const _), e]
  simp [slopes_real h]; linarith

theorem ae_zero {μ : Measure ℝ} (i : Integrable (fun s => s) μ) (z : ∫ s, s ∂μ = 0) (n : ∫ s, max s 0 ∂μ ≤ 0) : ∀ᵐ s ∂μ, s = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right ..) i.pos_part).1 (n.antisymm (integral_nonneg fun _ => le_max_right ..))
  refine ((integral_eq_zero_iff_of_nonneg_ae (h1.mono fun _ h => ?_) i.neg).1
    ((integral_neg fun s : ℝ => s).trans (by rw [z, neg_zero]))).mono fun _ h => ?_
  all_goals simpa using h

theorem constant_iff : IsConstant E ↔ IsBundle E ∧ degree E = 0 ∧ Near E 0 0 := and_congr_right fun h => by
  obtain ⟨i, e⟩ := Rules.slopes_moment h
  simp only [near_iff h, ← e, sub_zero]
  exact ⟨fun z => ⟨integral_eq_zero_of_ae z, (integral_eq_zero_of_ae (z.mono fun _ h => by simp [h])).le⟩, fun h => ae_zero i h.1 h.2⟩

theorem dgr_nonpos_of_isConstant (h : IsConstant W) (X : SumSubobject W ι) : dgr X ≤ 0 := by
  refine sum_induction (P := fun ι _ => ∀ Z : SumSubobject W ι, dgr Z ≤ 0) (fun e h Z => ?_) (fun Z => ?_) (fun k Z => ?_) ι X
  · simpa using h (Z.reindex e.symm)
  · simp [show Z = ⊥ from le_bot_iff.1 fun _ _ => by simp [funext_iff]]
  · rw [size_split]
    exact add_nonpos (k _) (by simpa using (isQuot_top W).near_iff.1 (constant_iff.1 h).2.2 _ bot_le le_top)

/-- Conditions for ranks degrees slopes with fields `const`, `rank`. See `Bridge.Spectator.near`. -/
structure Spectator (W : C) : Prop where
  const : IsConstant W
  rank : rank W = 1

namespace Spectator

omit [MonoidalCategory C] [SymmetricCategory C] [Rules C] in
theorem bundle (h : Spectator W) : IsBundle W := h.const.1
theorem degree (h : Spectator W) : degree W = 0 := (constant_iff.1 h.const).2.1

theorem near (h : Spectator W) (hE : IsBundle E) (k : Near E a m) : Near (W ⊗ E) a m := by
  simpa [h.rank] using (constant_iff.1 h.const).2.2.tensor h.bundle hE k

theorem tensor (h : Spectator W) (k : Spectator W') : Spectator (W ⊗ W') :=
  ⟨constant_iff.2 ⟨Rules.bundle_tensor h.bundle k.bundle, by simp [Rules.degree_tensor _ h.bundle, h.degree, k.degree],
    h.near k.bundle (constant_iff.1 k.const).2.2⟩, by simp [Rules.rank_tensor _ h.bundle, h.rank, k.rank]⟩

theorem unit : Spectator (𝟙_ C) := by
  obtain ⟨W, c, r⟩ := Rules.exists_constant (C := C) zero_le_one
  have d := (constant_iff.1 c).2.1
  refine ⟨constant_iff.2 ⟨Rules.bundle_unit, ?_, fun Y => ?_⟩, ?_⟩
  · simpa [Rules.degree_tensor _ c.1, r, d] using adds_iso Numbers.degree (ρ_ W).hom
  · have := Rules.left_exact c.1
    have : Mono (W ◁ Y.arrow) := (tensorLeft W).map_mono Y.arrow
    have := dgr_nonpos_of_isConstant c (im fun _ : Unit => W ◁ Y.arrow ≫ (ρ_ W).hom)
    rw [size_im _ (ev_unit_inj _)] at this
    simpa [Rules.degree_tensor _ c.1, r, d] using this
  · simpa [Rules.rank_tensor _ c.1, r] using adds_iso Numbers.rank (ρ_ W).hom

/-- Construction for ranks degrees slopes in terms of `Statement.Numbers`, `Statement.Rules`. -/
def prerank (h : Spectator W) : Prerank (lin W) := ⟨rnk, by simp [h.rank], size_exact _, subobjectRank_mono⟩

end Spectator
end GaussianFoundations.Bridge
