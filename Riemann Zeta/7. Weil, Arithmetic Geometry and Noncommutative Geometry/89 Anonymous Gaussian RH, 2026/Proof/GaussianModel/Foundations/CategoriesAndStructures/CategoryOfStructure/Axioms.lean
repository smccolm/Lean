-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.RanksDegreesTorsion
import GaussianModel.Foundations.CategoriesAndStructures.RanksDegreesSlopes
import GaussianModel.Foundations.Sites.PermutationStableClasses

noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits Statement Sheaf MeasureTheory Equiv
open Shape (Map split)
open scoped NNReal
variable {L : Lin} [World L] [Sheaves L] {s : Shape} {E F : Obj L} {T : Grade} {α β : Type}

theorem sum_conv_sum (s : Finset α) (t : Finset β) (μ : α → Measure ℝ) (ν : β → Measure ℝ) [∀ a, IsFiniteMeasure (μ a)] [∀ b, IsFiniteMeasure (ν b)] :
    (∑ a ∈ s, μ a) ∗ ∑ b ∈ t, ν b = ∑ a ∈ s, ∑ b ∈ t, μ a ∗ ν b := by
  have e a : μ a ∗ ∑ b ∈ t, ν b = ∑ b ∈ t, μ a ∗ ν b := by induction t using Finset.cons_induction <;> simp [Measure.conv_add, *]
  induction s using Finset.cons_induction <;> simp [Measure.add_conv, *]

/-- `Law (E.bot.fib T) (E.top.fib T)`, as used in `Converse.law_grade`, `Converse.law_eq_zero`. -/
abbrev law (E : Obj L) (T : Grade) : Measure ℝ := Law (E.bot.fib T) (E.top.fib T)

theorem law_eq_zero (h : E.shape.bound ≤ T.card) : law E T = 0 :=
  Measure.measure_univ_eq_zero.1 <| (measureReal_eq_zero_iff).1 <| (Law_univ (Fam.le_iff.1 E.le T)).trans (by simp [Fam.fib_eq_bot _ h])

theorem slopes_eq (E : Obj L) : Numbers.slopes E = ∑ n ∈ .range E.shape.bound, weight n • law E (grade n) := total_eq fun _ => law_eq_zero

theorem integral_slopes {f : ℝ → ℝ} (h : ∀ T, Integrable f (law E T)) :
    ∫ x, f x ∂Numbers.slopes E = ∑ n ∈ .range E.shape.bound, weight n * ∫ x, f x ∂law E (grade n) := by
  rw [slopes_eq, integral_finsetSum_measure fun _ _ => (h _).smul_measure_nnreal]; simp [NNReal.smul_def]

theorem slopes_mass (E : Obj L) : Numbers.slopes E .univ = .ofReal (rank E) := by
  have : IsFiniteMeasure (Numbers.slopes E) := by rw [slopes_eq]; infer_instance
  rw [← ofReal_measureReal, rank_def, rnk.size_eq _ le_rfl, rnk.size_eq _ le_rfl]; congr 1
  simpa [Law_univ (Fam.le_iff.1 E.le _), mul_sub] using integral_slopes (E := E) fun _ => integrable_const 1

section
variable (h : E.bot.Saturated E.top)
include h

theorem slopes_moment : Integrable id (Numbers.slopes E) ∧ ∫ x, x ∂Numbers.slopes E = degree E := by
  refine ⟨slopes_eq E ▸ integrable_finsetSum_measure.2 fun _ _ => (integrable_Law (h _)).smul_measure_nnreal, ?_⟩
  rw [integral_slopes fun T => integrable_Law (h T), degree_def, hgt.size_eq _ le_rfl, hgt.size_eq _ le_rfl]
  simp [integral_Law (h _), mul_sub]

theorem slopes_max (w : ℝ) :
    IsGreatest (.range fun Y : Subobject E => degree (Y : Obj L) + w * rank (Y : Obj L)) (∫ x, max (x + w) 0 ∂Numbers.slopes E) := by
  have l := Fam.le_iff.1 E.le
  have e (Y : Subobject E) : degree (Y : Obj L) + w * rank (Y : Obj L) = ∑ n ∈ .range E.shape.bound, weight n * (height (E.bot.fib (grade n)) -
      height ((sub Y).fib (grade n)) + w * (rk (sat ((sub Y).fib (grade n))) - rk (sat (E.bot.fib (grade n))))) := by
    simp [rank_sub, degree_sub, Number.size_eq _ _ (le_refl E.shape.bound), mul_add, mul_sub, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm w]
  rw [integral_slopes (f := fun x => max (x + w) 0) fun T => ((integrable_Law (h T)).add (integrable_const w)).pos_part]
  simp only [← H0_eq_integral (h _), e]
  refine ⟨?_, Set.forall_mem_range.2 fun Y => Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (le_H0 (Fam.le_iff.1 (le_range _) _) (Fam.le_iff.1 (range_le _) _) w) (weight n).2⟩
  obtain ⟨Y, k⟩ := exists_subobject (E := E) (X := ⟨fun T => Step (E.bot.fib T) (E.top.fib T) (-w), fun k => by
    rw [move_Step]
    exact Lin.Sub.map_le_iff.1 (map_Step_le _ (l _) ((move _).mono (l _)) (Lin.Sub.map_le_iff.2 (E.bot.le_move k)) (Lin.Sub.map_le_iff.2 (E.top.le_move k)) _)⟩)
    (Fam.le_iff.2 fun T => le_Step (l T) _) (Fam.le_iff.2 fun T => Step_le (l T) _)
  exact ⟨Y, Finset.sum_congr rfl fun n _ => congrArg _ (by simpa [k] using (H0_Step (l (grade n)) (-w)).symm)⟩

theorem law_grade (T : Grade) : law E (grade T.card) = law E T := by
  obtain ⟨g, e⟩ := Grade.exists_move (card_grade T.card)
  refine HarderNarasimhanLattice.measure_ext_of_integral_posPart_add (integrable_Law (h _)) (integrable_Law (h _)) fun w => ?_
  rw [← H0_eq_integral (h _), ← H0_eq_integral (h _), E.bot.fib_move e, E.top.fib_move e, H0_reindex _ ((move g).mono (Fam.le_iff.1 E.le _)), H0_move]

theorem slopes_tensor (k : F.bot.Saturated F.top) : Numbers.slopes (E.tensor F) = Numbers.slopes E ∗ Numbers.slopes F := by
  have e T : law (E.tensor F) T = ∑ d : Split T, law E (grade d.1.card) ∗ law F (grade d.2.card) := by
    have s (d : Split T) := saturated_quotProduct (Fam.lies ..) (Fam.lies ..) (Fam.lies_compl _ d) (Fam.lies_compl _ d) (h _) (k _)
    have a (d : Split T) := Law_quotProduct (Fam.lies ..) (Fam.lies ..) (Fam.lies_compl _ d) (Fam.lies_compl _ d) (h _) (k _)
    simp only [law_grade h, law_grade k, ← a]
    refine HarderNarasimhanLattice.measure_ext_of_integral_posPart_add (integrable_Law (saturated_tensor h k T)) (integrable_finsetSum_measure.2 fun d _ => integrable_Law (s d)) fun w => ?_
    rw [← H0_eq_integral (saturated_tensor h k T), fib_tensor, Fam.fib_prod, H0_reindex _ (Lin.Sub.sigma_mono fun d => le_of_saturated (s d)),
      H0_sigma fun d => le_of_saturated (s d),
      integral_finsetSum_measure (f := fun x => max (x + w) 0) fun d _ => ((integrable_Law (s d)).add (integrable_const w)).pos_part]
    exact Finset.sum_congr rfl fun d _ => H0_eq_integral (s d) w
  refine (congrArg total (funext e)).trans ?_
  rw [slopes_eq, slopes_eq, sum_conv_sum, total_split (M := E.shape.bound) (N := F.shape.bound) fun a b => law E (grade a) ∗ law F (grade b)]
  · simp only [mul_smul, ENNReal.smul_def, Measure.conv_smul_left]; simp only [Measure.conv_smul_right]
  · rintro a b (l | l) <;> simp [law_eq_zero (l.trans (card_grade _).ge)]

end

theorem saturated_bot (X : Fam L s) : Fam.Saturated ⊥ X := fun T => by simp

theorem isConstant {X : Fam L s} (h : hgt.size X = 0) : IsConstant (⟨s, ⊥, X, bot_le⟩ : Obj L) := by
  obtain ⟨i, e⟩ := slopes_moment (E := ⟨s, ⊥, X, bot_le⟩) (saturated_bot X)
  obtain ⟨Y, k⟩ := (slopes_max (E := ⟨s, ⊥, X, bot_le⟩) (saturated_bot X) 0).1
  simp only [zero_mul, add_zero] at k
  exact ⟨bundle_iff.2 (saturated_bot X), Bridge.ae_zero i (by simp [e, degree_def, h]) (by rw [← k, degree_sub, sub_nonpos]; exact hgt.size_mono (by simp))⟩

theorem size_unit (χ : Number L) (X : Fam L .unit) : χ.size X = χ.of (X.fib (grade 0)) := by simp [χ.size_eq X le_rfl, Shape.bound, weight]

instance : Unique (Shape.unit.Fib (grade 0)) := ⟨⟨(), (Multiset.card_eq_zero.1 (card_grade 0)).symm⟩, fun _ => rfl⟩

/-- Construction for axioms used in `Converse.Fam.at`. -/
def single (b : Block) : Grade := ⟨{b}, by simp, by simp⟩

instance (b : Block) : Unique (Shape.block.Fib (single b)) := ⟨⟨b, rfl⟩, fun i => Subtype.ext (Multiset.singleton_inj.1 i.2)⟩

/-- `(X.fib (single b)).reindex (.ofUnique _ _)`, as used in `Converse.exists_at`, `Converse.size_block`. -/
def Fam.at (X : Fam L .block) (b : Block) : L.Sheaf Unit := (X.fib (single b)).reindex (.ofUnique _ _)

theorem size_block (χ : Number L) (b : Block) (X : Fam L .block) : χ.size X = χ.of (X.at b) := by
  have : X.fib (grade 0) = ⊥ := le_bot_iff.1 fun _ _ => funext fun i => by simpa using (congrArg Multiset.card i.2).trans (card_grade 0)
  rw [Fam.at, ← move_one (X.fib _), χ.move, ← χ.of_grade, χ.size_eq X le_rfl]
  simp [Shape.bound, Finset.sum_range_succ, weight, this]; rfl

theorem exists_block {S : Set Site} (h : S.Countable) : ∃ b : Block, S ⊆ .range b := by
  let u := Infinite.natEmbedding Site
  have := (h.union (Set.countable_range u)).to_subtype
  have := ((Set.infinite_range_of_injective u.injective).mono (Set.subset_union_right (s := S))).to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥(S ∪ .range u)) := inferInstance
  exact ⟨e.toEmbedding.trans (.subtype _), fun x m => ⟨e.symm ⟨x, .inl m⟩, by simp⟩⟩

theorem exists_at {b : Block} {I : L.Sheaf Unit} (h : Lies (.range b) I) : ∃ X : Fam L .block, X.at b = I := by
  have (a : Block) : ∃ g : Perm Site, ∀ n, g (b n) = a n := Site.exists_perm (by simp)
  choose g e using this
  refine ⟨⟨fun T => box fun i => move (g i.1) I, fun {k T T'} l x m => ?_⟩, ?_⟩
  · rw [Hom.map_box, Lin.Sub.mem_reindex, mem_box]; intro i
    rw [← move_mul, Lies.congr h (h := g (k • i.1)) (by simp [e, Function.Embedding.smul_apply])]; exact mem_box.1 m (Shape.shift l i)
  · ext x
    rw [Fam.at, Lin.Sub.mem_reindex, mem_box, Unique.forall_iff]
    exact SetLike.ext_iff.1 (Lies.fixed h (g := g b) (by simp [e])) x

theorem exists_constant {r : ℝ} (p : 0 ≤ r) : ∃ (s : Shape) (X : Fam L s), hgt.size X = 0 ∧ rnk.size X = r := by
  obtain ⟨n, l⟩ := exists_nat_gt r
  induction n generalizing r with
  | zero => simp [p.not_gt] at l
  | succ n h =>
    obtain k | k := le_total r 1
    · have : (Neutral : Class L).Ample := ⟨⟨closed_neutral, fun g _ => (neutral_perm g).2⟩, World.exists_packing⟩
      obtain ⟨Q, n, -, e⟩ := this.exists_rk Set.countable_empty p k
      obtain ⟨S, c, o⟩ := exists_lies (sheaf Q)
      obtain ⟨b, l⟩ := exists_block c
      obtain ⟨X, k⟩ := exists_at (Lies.mono o l)
      exact ⟨_, X, by simp [size_block _ b, k, height_neutral n], by simp [size_block _ b, k, sat_sheaf n.1, e]⟩
    · obtain ⟨s, X, a, b⟩ := h (sub_nonneg.2 k) (by push_cast at l; linarith)
      have e χ := size_split χ (X.comap (.inl (t := .unit))) .inl .inr ⊤ eq_zero_of_pull fun y => iff_of_true Fam.mem_top ⟨join 0 y, by simp⟩
      rw [((Fam.gc _).l_u_le X).antisymm fun x m => Fam.mem_map.2 ⟨join x 0, by simpa⟩] at e
      exact ⟨_, _, (e _).trans (by simp [a, size_unit]), (e _).trans (by simp [b, size_unit, -Shape.supp])⟩

instance : Rules (Obj L) where
  rank_nonneg E := sub_nonneg.2 (rnk.size_mono fun T => rk_mono (sat.mono (Fam.le_iff.1 E.le T)))
  rank_add {S} h := by
    have := h.mono_f; have := h.epi_g; have a := size_range rnk S.f; have b := size_range rnk S.g
    simp only [rank_def, range_eq_ker h, ker_of_mono, range_of_epi] at a b ⊢; linarith
  degree_add {S} h := by
    have := h.mono_f; have := h.epi_g; have a := size_range hgt S.f; have b := size_range hgt S.g
    simp only [degree_def, range_eq_ker h, ker_of_mono, range_of_epi] at a b ⊢; linarith
  length_pos := length_pos
  exists_torsion E := (exists_subobject (le_torsion E) inf_le_left).imp fun Y (e : sub Y = torsion E) =>
    ⟨(rank_eq_zero Y).2 e.le, fun X h => sub_le_iff.1 (e ▸ (rank_eq_zero X).1 h)⟩
  right_exact _ := inferInstance
  left_exact h := left_exact (bundle_iff.1 h)
  bundle_unit := bundle_iff.2 (saturated_bot _)
  bundle_tensor h k := bundle_iff.2 (saturated_tensor (bundle_iff.1 h) (bundle_iff.1 k))
  rank_tensor F h := (numbers_tensor (bundle_iff.1 h) F).1
  degree_tensor F h := (numbers_tensor (bundle_iff.1 h) F).2
  slopes_mass _ := slopes_mass _
  slopes_moment h := slopes_moment (bundle_iff.1 h)
  slopes_max w h := slopes_max (bundle_iff.1 h) w
  slopes_tensor h k := slopes_tensor (bundle_iff.1 h) (bundle_iff.1 k)
  exists_constant p := let ⟨_, _, h, r⟩ := exists_constant (L := L) p; ⟨_, isConstant h, by simp [rank_def, r]⟩

end GaussianFoundations.Converse
