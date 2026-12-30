-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Fibres.Defs
import GaussianModel.Foundations.Fibres.EnoughSections
import GaussianModel.Foundations.MovingDivisors.Basic

noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset

theorem exists_sum_pos {T J : Type} [TopologicalSpace T] {K : Set T} (k : IsCompact K) {f : J → T → ℝ} (c : ∀ j, Continuous (f j))
    (n : ∀ j p, 0 ≤ f j p) (h : ∀ p ∈ K, ∃ j, f j p ≠ 0) : ∃ t : Finset J, ∃ d > 0, ∀ p ∈ K, d ≤ ∑ j : t, f j p := by
  obtain ⟨t, l⟩ := k.elim_finite_subcover (fun j => {p | f j p ≠ 0}) (fun j => isOpen_ne_fun (c j) continuous_const)
    fun p m => by simpa using h p m
  refine ⟨t, k.exists_forall_le' (by fun_prop) fun p m => ?_⟩
  obtain ⟨j, m, e⟩ := Set.mem_iUnion₂.1 (l m)
  exact sum_pos' (fun _ _ => n ..) ⟨⟨j, m⟩, mem_univ _, (n ..).lt_of_ne' e⟩

variable {L F : Lin} [World L] [Sheaves L] [Places L] [Tensor F] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {C P : Class L}
  {B : L.Sub ι} {S S' : Set Z}

/-- Construction for overlap used in `Fibres.shift_apply`. -/
def shift (z : Z) (x : c.Valued F) : c.Valued F :=
  x.comp (.ofPEmb (c.tr z) x.le (by simp)) (by simp +contextual) (by simp)

@[simp] theorem shift_apply (z : Z) (x : c.Valued F) : shift z x B = x (c.tr z B) := rfl

/-- Construction for overlap used in `Fibres.genericAt_apply`. -/
def genericAt (y : c.Point) (v : L.Place) : PPoint (y.Dom ⊓ c.C.toClass) y.Dom (Fib v) :=
  (c.place v).comp (.ofPEmb y.emb inf_le_left fun g _ _ => y.map_perm g _) (fun _ _ _ _ => y.const _) fun _ _ _ _ => c.alg_of_const (y.const _)

@[simp] theorem genericAt_apply (y : c.Point) (v : L.Place) : genericAt y v B = val v (y B) := rfl

/-- `∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x X = x' X`, as used in `Fibres.flat_K`, `Fibres.layer_le`. -/
def Agree (x : c.Valued F) (x' : PPoint C P F) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x X = x' X

/-- Predicate for overlap used in `Fibres.isFlat_K`, `Fibres.isFlat_top`. -/
def IsFlat (x : c.Valued F) (N : ∀ k : ℕ, F.Sub (Fin k)) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃B : L.Sub ι⦄, Off c.σ B → Flat (fun k => x (c.σ.Γ k (sheaf B))) (rk B) c.σ.sites N

theorem exists_expr_ne {x x' : c.Valued F} {s s'} (h : ¬c.Meet x s x' s') :
    ∃ (ι : Type) (_ : Finite ι) (B : L.Sub ι), (c.Expr B ∧ On c.σ.sitesᶜ B) ∧ x (c.tr s B) ≠ x' (c.tr s' B) := by
  contrapose! h
  intro ι _ B a
  obtain ⟨Y, e, t⟩ := Class.closure_iff_seq.1 a
  have m : ∀ᶠ n in atTop, c.Alg (Y n) := .of_forall fun n => c.alg_of_expr (e n)
  refine tendsto_nhds_unique (((shift s x).tendsto m a t).congr fun n => ?_) ((shift s' x').tendsto m a t)
  obtain ⟨g, o⟩ := exists_on_compl c.σ.countable (Y n)
  have := h _ _ _ ⟨c.C.expr_perm g (e n), o⟩
  simpa [PPoint.map_perm, c.alg_of_expr (e n)] using this

variable [RegularDivisors L] [MovingDivisors c] {D D' E E' : c.Div}

theorem corank_K (x : PPoint C P F) {k} (h : P (D.K k)) : corank (x (D.K k)) = min D.mass k := by
  rw [corank, x.rk_eq h, D.rk_K, Nat.card_fin]; grind

theorem flat_K {x : c.Valued F} {x' : PPoint C P F} (a : Agree x x') (o : Off c.σ B) (hΓ : ∀ k, P (c.σ.Γ k (sheaf B))) (h : ∀ k, P (D.K k)) :
    Flat (fun k => x (c.σ.Γ k (sheaf B))) (rk B) c.σ.sites fun k => x' (D.K k) where
  on k := x'.on (h k) (D.on_K k)
  bounded := ⟨D.mass, fun k => by simp [corank_K x' (h k)]⟩
  small ε hε := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop D.mass] with k l
    grw [defect, corank_K x' (h k), min_eq_left l, a _ (c.σ.const_Γ ..), ← x'.map_left (h k), x'.exc_point_le₂ (hΓ k) (P.left (h k)),
      (D.exc_sections_mem_Icc₂ o.1 o.2.1 o.2.2 k).2, sub_self, hε]

theorem layer_le {x : c.Valued F} {x' : PPoint C P F} (a : Agree x x') (o : Off c.σ B) (hΓ : ∀ k, P (c.σ.Γ k (sheaf B)))
    (h' : ∀ k, P (D'.K k)) (h : ∀ k, P (D.K k)) {X : L.Sub ι} (hX : P X) (oX : On c.σ.sitesᶜ X) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
    exc (x (c.σ.Γ k (sheaf B)) ⊓ (x' (D'.K k)).left ι) ((x' (D.K k)).left ι ⊔ (x' X).right (Fin k)) ≤ D'.layer D B X k + ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop D'.mass,
    ((flat_K a o hΓ h').tendsto (enough_at o x)).eventually_const_le (neg_lt_zero.2 hε)] with k l t
  have p := P.inf (hΓ k) (P.left (κ := ι) (h' k))
  have b := (D'.exc_sections_mem_Icc₂ o.1 o.2.1 o.2.2 k).2
  have i := x'.inf_le (hΓ k) (P.left (h' k))
  rw [x'.map_left (h' k)] at i
  rw [defect_eq, corank_K x' (h' k), min_eq_left l, a _ (c.σ.const_Γ ..), x'.rk_eq (hΓ k)] at t
  rw [a _ (c.σ.const_Γ ..), ← x'.map_left_sup_right (h k) hX (On.indep_compl (D.on_K k) oX)]
  refine (excess_triangle₄ _ (x' (c.σ.Γ k (sheaf B) ⊓ (D'.K k).left ι)) _).trans ?_
  grw [excess_of_ge₂ i, x'.exc_point_le₂ p (by in_class), x'.rk_eq p, Curve.Div.layer]
  rw [excess_eq_rank_sub_rank_inf₂] at b; linarith

variable [PurePlaces c]

theorem exists_layered (l : D' ≤ D) (k : IsCompact S) (e : D.EqOff D' S) : ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧
    ∀ {F : Lin} [Tensor F] {C P : Class L} {x : c.Valued F} {x' : PPoint C P F} {ι : Type} [Finite ι] {B : L.Sub ι}, Agree x x' →
      c.Alg B → Off c.σ B → (∀ k, P (c.σ.Γ k (sheaf B))) → (∀ E ∈ 𝒟, ∀ k, P (E.K k)) → (∀ s, P (c.tr s B)) →
      Layered (fun k => x (c.σ.Γ k (sheaf B))) (rk B) c.σ.sites (fun k => x' (D'.K k)) (fun k => x' (D.K k))
        ((fun s => x' (c.tr s B)) '' S) := by
  obtain ⟨𝒟, n, H⟩ := c.exists_chain l k e
  refine ⟨𝒟, n, @fun F _ C P x x' ι _ B a alg o hΓ hK hB ε hε => ?_⟩
  obtain ⟨n, E, s, mono, rfl, rfl, m, ms, H⟩ := H alg o.2.1 o.2.2 (half_pos hε)
  have p i := hK _ (m i)
  refine ⟨n, fun i k => x' ((E i).K k), fun i => x' (c.tr (s i) B), rfl, rfl,
    fun i j l k => x'.mono (p j k) (p i k) (Curve.Div.K_anti (mono l) k), fun i => flat_K a o hΓ (p i), fun i h => ⟨_, ms i h, rfl⟩, ?_⟩
  filter_upwards [(eventually_all_finset (range n)).2 fun i _ =>
    layer_le a o hΓ (p i) (p (i + 1)) (hB (s i)) (c.on_tr _ o.2.2) (ε := ε / 2 / (n + 1)) (by positivity)] with k h
  grw [sum_le_sum h, sum_add_distrib, H k, sum_const, card_range, nsmul_eq_mul]
  field_simp; linarith

theorem overlap_of_family (l : D' ≤ D) (l' : E' ≤ E) (k : IsCompact S) (k' : IsCompact S') (e : D.EqOff D' S) (e' : E.EqOff E' S') :
    ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧ ∀ {F : Lin} [Tensor F] {C P : Class L} (x : c.Valued F) (x' : PPoint C P F) {J : Type} {ι : J → Type}
      [∀ j, Finite (ι j)] (B : ∀ j, L.Sub (ι j)), Agree x x' → (∀ j, c.Expr (B j) ∧ On c.σ.sitesᶜ (B j)) →
      (∀ (t : Finset J) k, P (c.σ.Γ k (sheaf (.sigma fun j : t => B j)))) → (∀ E ∈ 𝒟, ∀ k, P (E.K k)) → (∀ j s, P (c.tr s (B j))) →
      (∀ s ∈ S, ∀ s' ∈ S', ∃ j, x (c.tr s (B j)) ≠ x' (c.tr s' (B j))) → ∀ R, IsFlat x R →
      Tendsto (fun k => overlap (x (D'.K k) ⊓ R k) (x (D.K k) ⊓ R k) (x' (E'.K k)) (x' (E.K k))) atTop (𝓝 0) := by
  obtain ⟨_, -, H⟩ := exists_layered l k e
  obtain ⟨𝒟, n, H'⟩ := exists_layered l' k' e'
  refine ⟨𝒟, n, @fun F _ C P x x' J ι _ B a ex hΓ hK hB ne R fl => ?_⟩
  have alg j := c.alg_of_expr (ex j).1
  obtain ⟨t, d, d0, hd⟩ := exists_sum_pos (k.prod k') (f := fun j p => exc (x (c.tr p.1 (B j))) (x' (c.tr p.2 (B j))))
    (fun j => continuous_excess₃ (x.continuous (fun _ => c.alg_tr _ (alg j)) (c.continuous_tr _).fst')
      (x'.continuous (fun _ => hB ..) (c.continuous_tr _).snd'))
    (by simp) fun p m => (ne _ m.1 _ m.2).imp fun j n e => n <|
      eq_of_le_of_rk_le (excess_eq_zero₂.1 e) (by simp [x.rk_eq, x'.rk_eq, hB, alg])
  have eB : c.Expr (.sigma fun j : t => B j) := Class.sigma _ fun j => (ex j).1
  have o : Off c.σ (.sigma fun j : t => B j) := ⟨c.C.regular_of_expr eB, c.isBundle_of_expr eB, Class.sigma _ fun j => (ex j).2⟩
  have aB := c.alg_of_expr eB
  have tr s := (c.tr s).map_sigma fun j : t => alg j
  have p s : P (c.tr s (.sigma fun j : t => B j)) := by rw [tr]; in_class
  have oX s := x.on (c.alg_tr s aB) (c.on_tr s o.2.2)
  refine ((H (x := x) (x' := x) (fun _ _ _ _ => rfl) aB o (fun _ => x.le (c.σ.const_Γ ..)) (by simp) (c.alg_tr · aB)).inf (fl o)
    (enough_at o x) (by simp [oX])).tendsto_overlap (H' a aB o (hΓ t) hK p) (enough_at o x)
    (Set.forall_mem_image.2 fun s _ => ⟨oX s, by rw [x.rk_eq (c.alg_tr s aB), c.rk_tr]⟩)
    (Set.forall_mem_image.2 fun s _ => x'.on (p s) (c.on_tr s o.2.2)) d0 ?_
  rintro _ ⟨s, m, rfl⟩ _ ⟨s', m', rfl⟩
  dsimp only
  rw [tr, tr, x.map_sigma fun _ => c.alg_tr _ (alg _), x'.map_sigma fun _ => hB .., excess_sigma]
  exact hd (s, s') ⟨m, m'⟩

omit [PurePlaces c] in
theorem isFlat_K {x x' : c.Valued F} (a : Agree x x') (D : c.Div) : IsFlat x fun k => x' (D.K k) :=
  fun _ _ _ o => flat_K a o (fun _ => x.le (c.σ.const_Γ ..)) D.alg_K

omit [PurePlaces c] in
theorem isFlat_top (x : c.Valued F) : IsFlat x fun _ => ⊤ := by simpa using isFlat_K (x := x) (x' := x) (fun _ _ _ _ => rfl) 0

theorem overlap_points {x x' : c.Valued F} (a : Agree x x') (l : D' ≤ D) (l' : E' ≤ E) (k : IsCompact S) (k' : IsCompact S')
    (e : D.EqOff D' S) (e' : E.EqOff E' S') (h : ∀ s ∈ S, ∀ s' ∈ S', ¬c.Meet x s x' s') {R} (f : IsFlat x R) :
    Tendsto (fun k => overlap (x (D'.K k) ⊓ R k) (x (D.K k) ⊓ R k) (x' (E'.K k)) (x' (E.K k))) atTop (𝓝 0) := by
  obtain ⟨_, -, H⟩ := overlap_of_family l l' k k' e e'
  choose ι _ B ex ne using fun p : S × S' => exists_expr_ne (h _ p.1.2 _ p.2.2)
  exact H x x' B a ex (fun _ _ => x.le (c.σ.const_Γ ..)) (by simp) (fun j s => c.alg_tr s (c.alg_of_expr (ex j).1))
    (fun s m s' m' => ⟨_, ne (⟨s, m⟩, ⟨s', m'⟩)⟩) R f

theorem overlap_generic (l : D' ≤ D) (l' : E' ≤ E) (k : IsCompact S) (k' : IsCompact S') (e : D.EqOff D' S) (e' : E.EqOff E' S') :
    ∀ᶠ y : c.Point in c.generic, ∀ v z z', (∀ s ∈ S, ∀ s' ∈ S', ¬y.Pure v ((s * z)⁻¹ * (s' * z'))) → Tendsto (fun k =>
      overlap (val v (c.tr z (D'.K k))) (val v (c.tr z (D.K k))) (val v (y (c.tr z' (E'.K k)))) (val v (y (c.tr z' (E.K k))))) atTop (𝓝 0) := by
  obtain ⟨𝒟, n, H⟩ := overlap_of_family l l' k k' e e'
  obtain ⟨u, dense⟩ := TopologicalSpace.exists_dense_seq Z
  have h : ∀ᶠ y in c.generic, ∀ (t : Finset ℕ) k, y.Dom (c.σ.Γ k (sheaf (.sigma fun j : t => c.A (u j)))) := by
    simp only [eventually_countable_forall]; exact fun _ _ => c.eventually_dom (c.alg_of_const (c.σ.const_Γ ..))
  filter_upwards [h, (eventually_countable_ball n).2 fun E _ => eventually_countable_forall.2 fun k => c.eventually_dom (E.alg_K k)]
    with y hΓ hK v z z' np
  refine (H (shift z (c.place v)) (genericAt (z' • y) v) (fun j => c.A (u j)) (fun _ _ _ h => by simp [h]) (by simp [c.off]) hΓ hK
    (by simp [y.dom_code]) (fun s m s' m' => ?_) _ (isFlat_top _)).congr (by simp)
  specialize np s m s' m'
  contrapose! np
  have := dense.equalizer (g := fun a => val v (c.A (a * (s * z)))) (h := fun a => val v (y (c.A (a * (s' * z')))))
    (by fun_prop) ((val v).continuous.comp (y.continuous_code.comp (by fun_prop))) (funext (by simpa [mul_assoc] using np))
  exact fun a => by simpa [mul_assoc] using congrFun this (a * (s * z)⁻¹)

theorem corank_points {β : Type} {x : β → c.Valued F} {D : β → c.Div} {S : β → Set Z} (a : ∀ i j, Agree (x i) (x j))
    (k : ∀ i, IsCompact (S i)) (p : ∀ i, (D i).PureOn (S i)) (h : Pairwise fun i j => ∀ s ∈ S i, ∀ s' ∈ S j, ¬c.Meet (x i) s (x j) s')
    (t : Finset β) : Tendsto (fun k => corank (t.inf fun i => x i ((D i).K k))) atTop (𝓝 (∑ i ∈ t, (D i).mass)) := by
  have flat j (t : Finset β) : IsFlat (x j) fun k => t.inf fun i => x i ((D i).K k) := by
    induction t using Finset.cons_induction with
    | empty => exact isFlat_top _
    | cons i t n ih => simp only [inf_cons]; exact fun _ _ _ o => (isFlat_K (a j i) (D i) o).inf (ih o) (enough_at o _)
  have small j (t : Finset β) (n : j ∉ t) :
      Tendsto (fun k => overlap ⊤ (t.inf fun i => x i ((D i).K k)) ⊤ (x j ((D j).K k))) atTop (𝓝 0) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons i t _ ih =>
      have := (ih (by grind)).add (overlap_points (a i j) (D i).zero_le (D j).zero_le (k i) (k j) (p i) (p j) (h (by grind)) (flat i t))
      rw [add_zero] at this
      refine this.congr fun k => ?_
      simp only [Curve.Div.K_zero, PPoint.map_top, top_inf_eq, overlap_eq le_top le_top, overlap_eq inf_le_right le_top, inf_cons]
      ring
  induction t using Finset.cons_induction with
  | empty => simp
  | cons j t n ih =>
    rw [sum_cons, ← sub_zero (_ + _)]
    refine ((ih.const_add _).sub (small j t n)).congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (D j).mass] with k l
    have := corank_sup_add_inf (x j ((D j).K k)) (t.inf fun i => x i ((D i).K k))
    rw [corank_K _ ((D j).alg_K k), min_eq_left l, corank, sup_comm] at this
    rw [inf_cons, overlap_top, rk_top]; linarith

end GaussianFoundations.Fibres
