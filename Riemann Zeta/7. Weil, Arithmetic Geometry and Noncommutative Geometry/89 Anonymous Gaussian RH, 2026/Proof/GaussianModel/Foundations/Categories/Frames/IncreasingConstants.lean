import GaussianModel.Foundations.Categories.Frames.WordSequences
import GaussianModel.Foundations.Categories.Frames.DirectSums

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Function Filter Topology Statement Bridge
open scoped NNReal
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} (Λ : LimitCategory (fun _ => C) ξ) {Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L'}
  {κ I : Type} [Finite κ] {K : Completion C L}

theorem exists_nested {P : ℕ → Class L} {T : ℝ → L'.Sub κ} (m : Monotone T) (c : Continuous T) (h : ∀ w, Ω.cls P (T w)) :
    ∃ X : ℕ → ℝ → L.Sub κ, (∀ n, Monotone (X n)) ∧ (∀ n w, P n (X n w)) ∧ ∀ w, Ω.To (X · w) (T w) := by
  choose Y t p using h
  obtain ⟨q, d⟩ := TopologicalSpace.exists_dense_seq ℝ
  let Z j n := ((Finset.Iic j).filter (q j ≤ q ·)).inf fun i => Y (q i) n
  have z j : Ω.To (Z j) (T (q j)) := by
    convert Limit.To.finsetInf fun i _ => t (q i)
    exact le_antisymm (Finset.le_inf fun _ h => m (Finset.mem_filter.1 h).2) (Finset.inf_le (f := (T <| q ·)) (by simp))
  let X i n w := ((Finset.Iic i).filter (q · ≤ w)).sup (Z · n)
  have le {i j n w} (l : j ≤ i) (k : q j ≤ w) : Z j n ≤ X i n w := Finset.le_sup (f := (Z · n)) (by simp [l, k])
  refine ⟨fun n => X n n, fun n _ _ l => Finset.sup_mono (by gcongr), fun n w => by in_class, fun w => (t w).congr_dist ?_⟩
  refine tendsto_zero_of_le (by simp) fun ε e => ?_
  have near := Metric.tendsto_nhds.1 (c.tendsto w) _ (half_pos e)
  obtain ⟨a, b, k, near⟩ := near.exists_Ioo_subset
  obtain ⟨⟨_, ⟨j, rfl⟩, x⟩, _, ⟨i, rfl⟩, y⟩ := And.intro (d.exists_between k.1) (d.exists_between k.2)
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop j),
    ((t w).tendsto_excess₂ (z j)).eventually_le_const ((excess_le_dist₂ ..).trans_lt (Metric.mem_ball'.1 (near ⟨x.1, x.2.trans k.2⟩))),
    (((t (q i)).sup (.finsetSup (s := (Finset.Iic i).filter (q · ≤ w)) fun j _ => z j)).tendsto_excess₂ (t w)).eventually_le_const <|
      ((excess_mono₃ (sup_le le_rfl (Finset.sup_le fun _ h => m ((Finset.mem_filter.1 h).2.trans y.1.le))) le_rfl).trans (excess_le_dist₂ ..)).trans_lt
        (near ⟨k.1.trans y.1, y.2⟩)] with n l u v
  refine (add_le_add ((excess_mono₃ (Finset.sup_le fun j h => ?_) le_rfl).trans v) ((excess_mono₃ le_rfl (le l x.2.le)).trans u)).trans (add_halves ε).le
  have h := (Finset.mem_filter.1 h).2
  exact (le_total j i).elim (fun l => le_sup_of_le_right (le l h)) fun l => le_sup_of_le_left (Finset.inf_le (f := fun i => Y (q i) n) (by simp [l, h.trans y.1.le]))

variable [Sheaves L'] {A : I → L'.Sub Unit} (σ : Sections Ω.constants A)

theorem continuous_T (k) : Continuous (σ.T k) := by
  have r w : rk (σ.T k w) = max 0 (min w k) := by
    obtain l | p := le_total w 0
    · simp [σ.T_eq_bot l, l]
    obtain l | l := le_total w k
    exacts [by simp [σ.rk_T p l, l, p], by simp [σ.T_eq_top l, l]]
  refine (LipschitzWith.mk_one fun v w => ?_).continuous
  rw [dist_eq_rk, ← (σ.T_mono k).map_sup, ← (σ.T_mono k).map_inf, r, r, Real.dist_eq]; grind

theorem long_widths (s : K.Saturated) : ∀ᶠ t : Words C in long, Nonempty (Widths σ (t.chart Λ Ω K)) := by
  filter_upwards [eventually_countable_forall.2 fun k => long_separable (p := fun t => {Y | t.constants Ω K Y})
    (TopologicalSpace.isSeparable_range (continuous_T σ k)) (fun _ => Ω.closed_cls _ _) (Set.forall_mem_range.2 fun w => long_constants s (σ.const_T k w))] with t h
  choose X mono p lim using fun k => exists_nested (σ.T_mono k) (continuous_T σ k) fun w => h k ⟨w, rfl⟩
  let Y k n w := X k n w ⊔ .map (.widen (k.sub_le 1)) ⊤
  have nest {j k w w'} n (h : j ≤ k) (l : w ≤ w') : (Y j n w).map (.widen h) ≤ Y k n w' := by
    obtain rfl | g := h.eq_or_lt
    · rw [Mat.widen_self, Lin.Sub.map_one]; exact sup_le_sup_right (mono j n l) _
    rw [← Mat.widen_comp (Nat.le_sub_one_of_lt g) (k.sub_le 1), ← Lin.Sub.map_map]; exact le_sup_of_le_right (Lin.Sub.map_mono _ le_top)
  have lim (w : ℝ≥0) : Ω.To (Y ⌈w⌉₊ · w) (σ.T _ w) := by
    convert (lim ⌈w⌉₊ w).sup (Limit.To.map Ω.to_top (.widen (Nat.sub_le _ 1)))
    rw [← σ.T_nat, left_eq_sup]; refine σ.T_mono _ (show ((⌈w⌉₊ - 1 : ℕ) : ℝ≥0) ≤ w from ?_)
    obtain z | z := ⌈w⌉₊.eq_zero_or_pos
    exacts [by simp [z], (Nat.lt_ceil.1 (Nat.sub_one_lt z.ne')).le]
  have key (w : ℝ≥0) n : ∃ (E : C) (f : ℕ → (E ⟶ t.obj.obj n)), IsConstant E ∧ (∀ i, ⌈w⌉₊ ≤ i → f i = 0) ∧
      Injective (ev fun i : Fin ⌈w⌉₊ => f i) ∧ K.φ _ (t n).2 (im fun i : Fin ⌈w⌉₊ => f i) = Y _ n w := by
    have m : (Neutral ⊓ K.inWord _ (t n).2) (Y ⌈w⌉₊ n w) := Class.sup _ (p ..) (Class.map _ (Class.top _))
    obtain ⟨Z, z, e⟩ := (keeps_word K _ (t n).2).exists_flat m.1 m.2.2
    obtain ⟨E, f, i, rfl⟩ := exists_im Z
    exact ⟨E, fun i => if h : i < ⌈w⌉₊ then f ⟨i, h⟩ else 0, constant_of_inj (t.obj.2.1 n) i (size_im degree i ▸ z), fun _ h => dite_eq_right h.not_gt,
      by simpa using ⟨i, e⟩⟩
  choose E f const zero inj eq using key
  have wide {w k} n (h : ⌈w⌉₊ ≤ k) : (im fun i : Fin k => f w n i) = (im fun i : Fin _ => f w n i).map (.widen h) := by
    rw [map_im, Mat.widen_app]; congr; ext1 i; split_ifs with l; exacts [rfl, zero _ _ _ (not_lt.1 l)]
  have lift {w w' : ℝ≥0} (l : w ≤ w') n : ∃ u, ∀ i, u ≫ f w' n i = f w n i := by
    have h := Nat.ceil_mono l
    obtain ⟨u, e⟩ := exists_lift (g := fun i : Fin ⌈w'⌉₊ => f w n i) (inj w' n) <| (K.φ _ (t n).2).le_of_sat
      (sat_top_of_dgr_eq_zero (t.obj.2.1 n) (dgr_im_eq_zero (const ..) (t.obj.2.1 n) _)) le_top (by rw [wide n h, Hom.map_map, eq, eq]; exact nest n h l)
    exact ⟨u, fun i => (lt_or_ge i _).elim (congrFun e ⟨i, ·⟩) fun k => by simp [zero _ _ _ k, zero _ _ _ (h.trans k)]⟩
  choose u lift using @lift
  let T w : ConstSeq fun _ => C := ⟨E w, const w, _, .of_forall fun n => by rw [← size_im rank (inj w n), ← (K.φ _ (t n).2).rk_eq]; exact rk_le_card _⟩
  have ext {w w'} {a b : T w ⟶ T w'} (h : ∀ n i, a.hom n ≫ f w' n i = b.hom n ≫ f w' n i) : a = b :=
    ObjectProperty.hom_ext _ (funext fun n => elementMap_ext fun x => inj w' n (by simp only [← ev_comp, h]))
  refine ⟨{ obj := T, map h := ⟨u h.le⟩, map_id _ := ext (by simp [lift]), map_comp _ _ := ext (by simp [lift]) }, fun w i => ⟨(f w · i)⟩,
    fun h i => ObjectProperty.hom_ext _ (funext fun n => lift h.le n i), fun l => ObjectProperty.hom_ext _ (funext fun n => zero _ n _ (Nat.ceil_le.2 l)),
    fun l => inj_strict Λ (.of_forall fun n _ _ e => inj _ n (funext fun i => congrFun e (i.castLE (Nat.ceil_le.2 l)))), fun {w k} l => ?_⟩
  have h := Nat.ceil_le.2 l
  rw [← σ.map_T h (w := w) (Nat.le_ceil w)]
  exact (t.converges Λ Ω K (Λ.sumTo_sim _)).unique (((lim w).map _).congr (.of_forall fun n => by rw [← eq, ← Hom.map_map, ← wide]))

end GaussianFoundations.Cat.Frames
