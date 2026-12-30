-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.InfiniteProduct
import GaussianModel.Foundations.Sites.Supports
import GaussianModel.Foundations.Limit.IncompleteModels

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {P ι κ : Type} [Finite ι] [Finite κ] {W W' : C} {L : Lin} [Ranked L] (τ : Twists C P)

/-- Predicate for structure of category used in `Bridge.isProd_of_le`, `Bridge.Cocone.isProd`. -/
def IsProd (c : Chart L W) (c' : Chart L W') (d : Chart L (W ⊗ W')) : Prop :=
  ∀ {ι κ : Type} [Finite ι] [Finite κ] (X : SumSubobject W ι) (Y : SumSubobject W' κ), (c X).tens (c' Y) = d (X ⊠ Y)

variable {c : Chart L W} {c' : Chart L W'} {d : Chart L (W ⊗ W')}

theorem isProd_of_le (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (X : SumSubobject W ι) (Y : SumSubobject W' κ), d (X ⊠ Y) ≤ (c X).tens (c' Y)) : IsProd c c' d := by
  intro ι κ _ _ X Y
  have b := c.spec.bundle; have b' := c'.spec.bundle
  refine (eq_of_le_of_rk_le (h X Y) ?_).symm
  obtain ⟨Z, l, r, s⟩ := exists_sat (le_top (a := X))
  have e := eq_of_le_of_rk_le (h Z (⊤ : SumSubobject W' κ)) (by simp [subobjectRank_tensor b b', c'.spec.rank, mul_comm])
  have e' := eq_of_le_of_rk_le (h (⊤ : SumSubobject W ι) Y) (by simp [subobjectRank_tensor b b', c.spec.rank])
  simp only [Lax.map_top, tens_top, top_tens] at e e'
  rw [eq_of_le_of_rk_le (c.mono l) (by simp [r]), tens, ← e, ← e', ← d.map_inf, d.rk_eq, d.rk_eq]
  have m := size_modular rank (Z ⊠ ⊤) (⊤ ⊠ Y)
  have t := (size_tensor b b' s (le_top (a := Y))).1
  simp only [subobjectRank_tensor b b', ← r] at m t ⊢; linarith

theorem Cocone.isProd {J : Type} {U : J → C} (K : Cocone U L) {l m s f} [IsIso f] (j : Join U l m s f) (h k n) (u : W ⟶ word U l) (v : W' ⟶ word U m)
    [IsIso u] [IsIso v] : IsProd ((K.φ l h).pull u) ((K.φ m k).pull v) ((K.φ s n).pull ((u ⊗ₘ v) ≫ f)) := by
  obtain ⟨s', f', j', e⟩ := K.join_left l m
  obtain rfl := j.eq.trans j'.eq.symm
  obtain rfl := j.unique j'
  refine isProd_of_le fun X Y => ?_
  obtain ⟨⟨A, x, -, rfl⟩, B, y, -, rfl⟩ := And.intro (exists_im X) (exists_im Y)
  simp only [Chart.pull_apply, im_tensor, push_im]
  refine le_inf (le_inter_iff.2 fun i => ?_) (le_inter_iff.2 fun i => ?_)
  · rw [← e n h]; refine Lax.le_comap _ (map_le_iff.1 ?_)
    rw [map_im]; exact im_le_im (A ◁ (y i ≫ v)) fun _ => by
      simp only [Mat.pull_app]; rw [tensorHom_comp_tensorHom_assoc, tensorHom_def'_assoc]
  · rw [← K.join_right j n k]; refine Lax.le_comap _ (map_le_iff.1 ?_)
    rw [map_im, up_im, push_im]; exact im_le_im ((x i ≫ u) ▷ B) fun _ => by
      simp only [Mat.pull_app]; rw [tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_def_assoc]

namespace Atlas
variable (𝒜 : Atlas C L)

theorem atlasDegree_tens (m : 𝒜.Mem c) (m' : 𝒜.Mem c') (md : 𝒜.Mem d) (p : IsProd c c' d) (D : ι → DivisorGroup P) (E : κ → DivisorGroup P) (X Y) :
    𝒜.chartDegree τ (fun p => D p.1 + E p.2) ((c X).tens (c' Y)) = rk (c' Y) * 𝒜.chartDegree τ D (c X) + rk (c X) * 𝒜.chartDegree τ E (c' Y) := by
  have b := c.spec.bundle; have b' := c'.spec.bundle
  obtain ⟨⟨N, h⟩, M, k⟩ := And.intro (exists_bound D) (exists_bound E)
  obtain ⟨⟨X, s, e⟩, Y, s', e'⟩ := And.intro (c.exists_sat τ h X) (c'.exists_sat τ k Y)
  rw [← e, ← e', p, 𝒜.atlasDegree_chart_of_sat τ m h s, 𝒜.atlasDegree_chart_of_sat τ m' k s',
    𝒜.atlasDegree_chart_of_sat τ md (fun p : ι × κ => add_le_add (h p.1) (k p.2)) (ambient_tensor_ambient (W := W) (W' := W') τ h k ▸ s.tensor' b b' s')]
  simp [subobjectRank_tensor b b', degree_tensor₂ b b']; ring

/-- Predicate for structure of category used in `Bridge.Atlas.near_iff`, `Bridge.Atlas.slopes_tens`. -/
def Near (D : ι → DivisorGroup P) (Y' Y : L.Sub ι) (a m : ℝ) : Prop :=
  ∀ X, Y' ≤ X → X ≤ Y → 𝒜.chartDegree τ D X - 𝒜.chartDegree τ D Y' ≤ a * (rk X - rk Y') + m

theorem near_iff (m : 𝒜.Mem c) {D : ι → DivisorGroup P} {N X' X Q} (h : ∀ i, D i ≤ N) (s' : Sat X' (amb W τ D N)) (s : Sat X (amb W τ D N))
    (q : IsQuot X' X Q) (a r : ℝ) : 𝒜.Near τ D (c X') (c X) a r ↔ Bridge.Near Q (a - dd N) r := by
  refine ⟨fun n => q.near_iff.2 fun Z l l' => ?_, fun n Z l l' => ?_⟩
  · have := n _ (c.mono l) (c.mono l')
    rw [𝒜.atlasDegree_chart_of_sat τ m h s', c.rk_eq, c.rk_eq] at this; linarith [𝒜.le_atlasDegree_chart τ m h (l'.trans s.le)]
  have b := c.spec.bundle
  obtain ⟨V, d, Z₀, m', ⟨S, f, sp, _, e⟩, rfl⟩ := 𝒜.exists_le m Z
  obtain ⟨Z, t, e'⟩ := (d.pull f).exists_sat τ h (push (inv f) Z₀)
  simp only [Chart.pull_apply, push_push, IsIso.inv_hom_id, push_id] at e'
  have u {X} (s : Sat X (amb W τ D N)) : Sat (up S X) (amb _ τ D N) := by rw [amb, ← up_lat]; exact s.times sp.bundle b ⊤
  rw [← e', ← e] at l l'
  have := ((isQuot_top S).times sp.bundle b q).near_iff.1 (sp.near (q.bundle_iff.2 (s'.mono q.le s.le)) n) Z
    ((d.pull f).le_of_sat t (u s').le l) ((d.pull f).le_of_sat (u s) t.le l')
  rw [← e', 𝒜.atlasDegree_chart_of_sat τ m h s', 𝒜.atlasDegree_chart_of_sat τ m' h (by rw [amb, ← push_lat f]; exact t.push f)]
  simp only [← up.eq_1, subobjectRank_up sp b, degree_up₂ sp b, size_push, Chart.rk_eq] at this ⊢; linarith

theorem slopes_tens (m : 𝒜.Mem c) (m' : 𝒜.Mem c') (md : 𝒜.Mem d) (p : IsProd c c' d) (D : ι → DivisorGroup P) (E : κ → DivisorGroup P) {X' X Y' Y}
    (hX' : ∃ Z, c Z = X') (hX : ∃ Z, c Z = X) (hY' : ∃ Z, c' Z = Y') (hY : ∃ Z, c' Z = Y) (l : X' ≤ X) (l' : Y' ≤ Y) :
    let F (p : ι × κ) := D p.1 + E p.2
    𝒜.chartDegree τ F (X'.tens Y ⊔ X.tens Y') = 𝒜.chartDegree τ F (X'.tens Y) + 𝒜.chartDegree τ F (X.tens Y') - 𝒜.chartDegree τ F (X'.tens Y') ∧
      ∀ a b r r', 𝒜.Near τ D X' X a r → 𝒜.Near τ E Y' Y b r' →
        𝒜.Near τ F (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b) ((rk Y - rk Y') * r + (rk X - rk X') * r') := by
  intro F
  have b := c.spec.bundle; have b' := c'.spec.bundle
  obtain ⟨⟨N, h⟩, M, k⟩ := And.intro (exists_bound D) (exists_bound E)
  obtain ⟨X', s', rfl⟩ : ∃ Z, Sat Z (amb W τ D N) ∧ c Z = X' := hX'.choose_spec ▸ c.exists_sat τ h _
  obtain ⟨X, s, rfl⟩ : ∃ Z, Sat Z (amb W τ D N) ∧ c Z = X := hX.choose_spec ▸ c.exists_sat τ h _
  obtain ⟨Y', t', rfl⟩ : ∃ Z, Sat Z (amb W' τ E M) ∧ c' Z = Y' := hY'.choose_spec ▸ c'.exists_sat τ k _
  obtain ⟨Y, t, rfl⟩ : ∃ Z, Sat Z (amb W' τ E M) ∧ c' Z = Y := hY.choose_spec ▸ c'.exists_sat τ k _
  have x := s'.mono (c.le_of_sat s s'.le l) s.le
  have y := t'.mono (c'.le_of_sat t t'.le l') t.le
  have f p : F p ≤ N + M := add_le_add (h p.1) (k p.2)
  have sat {X Y} (s : Sat X (amb W τ D N)) (t : Sat Y (amb W' τ E M)) : Sat (X ⊠ Y) (amb _ τ F (N + M)) :=
    ambient_tensor_ambient (W := W) (W' := W') τ h k ▸ s.tensor' b b' t
  have span := (x.tensor b b' y).trans (sat s t)
  rw [p, p, p, p, ← d.map_sup]; constructor
  · rw [𝒜.atlasDegree_chart_of_sat τ md f span, 𝒜.atlasDegree_chart_of_sat τ md f (sat s' t), 𝒜.atlasDegree_chart_of_sat τ md f (sat s t'), 𝒜.atlasDegree_chart_of_sat τ md f (sat s' t')]
    have := size_tensor b b' x y.le
    simp only [subobjectRank_tensor b b', degree_tensor₂ b b'] at this ⊢
    linear_combination -this.2 - this.1 * dd (N + M)
  intro a a' r r'
  obtain ⟨⟨Q, q⟩, R, q'⟩ := And.intro (exists_quot x.le) (exists_quot y.le)
  rw [𝒜.near_iff τ m h s' s q, 𝒜.near_iff τ m' k t' t q', 𝒜.near_iff τ md f span (sat s t) (q.tensor b b' q')]
  simp only [Chart.rk_eq, ← q.size rank, ← q'.size rank, map_add, ← sub_add_sub_comm]
  exact .tensor (q.bundle_iff.2 x) (q'.bundle_iff.2 y)

end Atlas

theorem spectator_sum {Q : C} (h : IsConstant Q) (r : Nat.card ι * rank Q = 1) : Spectator (⨁ fun _ : ι => Q) := by
  have b := ev_biproduct (ι := ι) (W := Q)
  have e χ [Adds χ] : χ (⨁ fun _ : ι => Q) = Nat.card ι * χ Q := by rw [← size_im χ b.1, ← size_top, (top_le_iff (a := im _)).1 fun x _ => mem_im.2 (b.2 x)]
  exact ⟨constant_of_inj h b.1 (by rw [e degree, (constant_iff.1 h).2.1, mul_zero]), (e _).trans r⟩

variable (C ι) in
theorem exists_packing [Nonempty ι] : ∃ (W : C) (Φ : SumSubobject W (ι ⊕ Unit)), Spectator W ∧ IsPacking Φ ∧ dgr Φ = 0 := by
  obtain ⟨Q, h, r⟩ := Rules.exists_constant (C := C) (r := (Nat.card ι)⁻¹) (by positivity)
  have sp := spectator_sum (ι := ι) h (by rw [r]; exact mul_inv_cancel₀ (mod_cast Nat.card_pos.ne'))
  have b := ev_biproduct (ι := ι) (W := Q)
  let j := biproduct.ι (fun _ : ι => Q) (Classical.arbitrary ι)
  refine ⟨_, im (Sum.elim (fun i => biproduct.π (fun _ => Q) i ≫ j) fun _ => 𝟙 _), sp, ⟨⟨im fun _ => j, ?_⟩, ?_, ?_, ?_⟩,
    (size_im _ fun x y e => by simpa using congrFun e (.inr ())).trans sp.degree⟩
  · ext x; simp only [map_im, mem_pow, mem_im, Classical.skolem, b.2.exists]; simp [funext_iff]
  · simpa [map_im] using im_epi _
  · refine le_bot_iff.1 ?_
    rintro _ ⟨⟨x, rfl⟩, e⟩
    rw [b.1 (a₁ := x) (a₂ := 0) (funext fun i => by simpa using congrFun e i)]; simp
  · refine le_bot_iff.1 ?_
    rintro _ ⟨⟨x, rfl⟩, e⟩
    rw [show x = 0 by simpa using congrFun e ()]; simp

variable (C) in
/-- `a.2`, as used in `Bridge.Colimit.split`, `Bridge.Colimit.mem_atlas`. -/
abbrev factor (a : Site × {W : C // Spectator W}) : C := a.2

namespace Colimit
variable (K : Colimit (factor C) L)

/-- Construction for structure of category used in `Bridge.Colimit.move_apply`, `Bridge.Colimit.move_fixed`. -/
def move (g : Equiv.Perm Site) : Emb L L := (K.exists_rename (g.injective.prodMap injective_id) fun _ => rfl).choose

theorem move_apply (g : Equiv.Perm Site) (l h) (X : SumSubobject _ ι) : K.move g (K.φ l h X) = K.φ (l.map (Prod.map g id))
    (h.map (g.injective.prodMap injective_id)) (push (eqToHom (word_map (U := factor C) (g := Prod.map g id) (fun _ => rfl) l)) X) :=
  (K.exists_rename (g.injective.prodMap injective_id) fun _ => rfl).choose_spec ..

/-- `Prod.fst '' {a | a ∈ l}`, as used in `Bridge.Colimit.countable_sites`, `Bridge.Colimit.move_fixed`. -/
def sites {α : Type} (l : List (Site × α)) : Set Site := Prod.fst '' {a | a ∈ l}

theorem countable_sites {α : Type} (l : List (Site × α)) : (sites l).Countable := (l.finite_toSet.image _).countable

theorem move_fixed {l} {Y : L.Sub ι} (h : K.Has l Y) (g : Equiv.Perm Site) (e : ∀ s ∈ sites l, g s = s) : K.move g Y = Y := by
  obtain ⟨h, X, rfl⟩ := h
  have : l.map (Prod.map g id) = l.map id := List.map_congr_left fun a m => Prod.ext (e _ ⟨a, m, rfl⟩) rfl
  rw [move_apply, K.cast_eq (k := h) (this.trans l.map_id) _ rfl]; simp

/-- Construction for structure of category used in `Bridge.Colimit.split`, `Bridge.Colimit.invariant`. -/
@[reducible] def sited : Sited L where
  perm := K.move
  perm_one Y := (K.onto Y).elim fun _ h => K.move_fixed h 1 fun _ _ => rfl
  perm_mul g g' Y := by
    obtain ⟨l, h, X, rfl⟩ := K.onto Y
    simp only [move_apply, push_push, eqToHom_trans]; exact K.cast_eq (by rw [List.map_map]; rfl) ..
  exists_fixed Y := (K.onto Y).elim fun l h => ⟨_, countable_sites l, K.move_fixed h⟩

theorem exists_away {S A : Set Site} {Y : L.Sub ι} (h : letI := K.sited; On S Y) (a : A.Countable) (d : Disjoint A S) :
    ∃ l, K.Has l Y ∧ Disjoint A (sites l) := by
  obtain ⟨T, sub, t, e⟩ := h
  obtain ⟨l, h, X, rfl⟩ := K.onto Y
  obtain ⟨g, fix, k⟩ := exists_copy t ((countable_sites l).mono Set.sdiff_subset) a Set.disjoint_sdiff_right
  refine ⟨_, ⟨_, _, (K.move_apply g l h X).symm.trans (e g fix)⟩, Set.disjoint_right.2 ?_⟩
  rintro _ ⟨_, n, rfl⟩
  obtain ⟨a, m, rfl⟩ := List.mem_map.1 n
  by_cases p : a.1 ∈ T
  · simpa [fix _ p] using Set.disjoint_right.1 d (sub p)
  · exact Set.disjoint_right.1 k ⟨_, ⟨⟨a, m, rfl⟩, p⟩, rfl⟩

theorem mem_atlas (l h) : K.atlas.Mem ((K.φ l h).pull (𝟙 _)) := ⟨l, h, _, _, rfl⟩

theorem exists_prod {l m} (h k) (n : (l ++ m).Nodup) (u : W ⟶ word (factor C) l) (v : W' ⟶ word (factor C) m) [IsIso u] [IsIso v] :
    ∃ d, K.atlas.Mem d ∧ IsProd ((K.φ l h).pull u) ((K.φ m k).pull v) d := by
  obtain ⟨f, j⟩ := exists_join (factor C) l m
  have := j.isIso
  exact ⟨_, ⟨_, n, (u ⊗ₘ v) ≫ f, inferInstance, rfl⟩, K.isProd j h k n u v⟩

theorem split {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} (hX : letI := K.sited; On S X) (hY : letI := K.sited; On Sᶜ Y) :
    ∃ (W W' : C) (c : Chart L W) (c' : Chart L W') (d : _), K.atlas.Mem c ∧ K.atlas.Mem c' ∧ K.atlas.Mem d ∧ IsProd c c' d ∧
      (∃ Z, c Z = X) ∧ ∃ Z, c' Z = Y := by
  let _ := K.sited
  obtain ⟨T, sub, t, hY⟩ := On.exists_countable hY
  obtain ⟨l, ⟨h, X, rfl⟩, a⟩ := K.exists_away hX t (Set.subset_compl_iff_disjoint_right.1 sub)
  obtain ⟨m, ⟨k, Y, rfl⟩, b⟩ := K.exists_away hY (countable_sites l) a.symm
  obtain ⟨d, md, p⟩ := K.exists_prod h k (h.append k fun a p q => Set.disjoint_left.1 b ⟨a, p, rfl⟩ ⟨a, q, rfl⟩) (𝟙 _) (𝟙 _)
  exact ⟨_, _, _, _, d, K.mem_atlas l h, K.mem_atlas m k, md, p, ⟨X, by simp⟩, Y, by simp⟩

/-- Construction for structure of category used in `Bridge.Colimit.incompleteModel_tensor`. -/
@[reducible] def tensor : Tensor L where
  toSited := K.sited
  rk_tens h k := by
    obtain ⟨W, W', c, c', d, -, -, -, p, ⟨X, rfl⟩, Y, rfl⟩ := K.split h k
    rw [p]; simp [subobjectRank_tensor c.spec.bundle c'.spec.bundle]

theorem atlasDegree_move (g) (D : ι → DivisorGroup P) (Y) : K.atlas.chartDegree τ D (K.move g Y) = K.atlas.chartDegree τ D Y := by
  obtain ⟨N, h⟩ := exists_bound D
  obtain ⟨W, c, m, X, s, rfl⟩ := K.atlas.cover_sat τ Y h
  rw [K.atlas.atlasDegree_chart_of_sat τ m h s]
  obtain ⟨l, d, f, _, rfl⟩ := m
  rw [Chart.pull_apply, move_apply, push_push, ← Chart.pull_apply]
  exact K.atlas.atlasDegree_chart_of_sat τ ⟨_, _, _, _, rfl⟩ h s

/-- Construction for structure of category used in `Bridge.Colimit.chart_mem`. -/
def chart (s : Site) (h : Spectator W) : Chart L W := (K.φ [(s, ⟨W, h⟩)] (by simp)).pull (ρ_ W).inv

theorem chart_mem (s) (h : Spectator W) : K.atlas.Mem (K.chart s h) := ⟨_, _, _, _, rfl⟩

theorem invariant : @Invariant L K.sited (K.atlas.degrees τ) :=
  letI := K.sited; letI := K.atlas.degrees τ
  ⟨fun _ _ h => h, fun g _ _ => congrArg (-·) (K.atlasDegree_move τ g _ _), fun g D _ => congrArg₂ (· - ·) (K.atlasDegree_move τ g D _) (K.atlasDegree_move τ g _ _)⟩

theorem incompleteModel_tensor : @PreModel₂ L K.tensor (K.atlas.degrees τ) (K.invariant τ) := by
  let _ := K.tensor; let _ := K.atlas.degrees τ; have := K.invariant τ
  have e {ι} [Finite ι] (D : ι → L.Div) (Y) : deg D Y = K.atlas.chartDegree τ D Y := K.atlas.deg_eq τ D Y
  refine ⟨fun ι _ _ => ?_, fun D E S X Y h k _ _ => ?_, fun D E S X' X Y' Y h' h k' k _ _ _ _ l l' => ?_⟩
  · obtain ⟨W, Φ, sp, ⟨⟨Q, a⟩, b, f, i⟩, d⟩ := exists_packing C ι
    let c := K.chart (0 : ℝ) sp
    exact ⟨c Φ, ⟨⟨c Q, by simpa using congrArg (c ·) a⟩, by simpa using congrArg (c ·) b, by simpa using congrArg (c ·) f,
      by simpa using congrArg (c ·) i⟩, trivial, neg_eq_zero.2 (K.atlas.atlasDegree_zero_chart_eq_zero τ (K.chart_mem _ sp) d)⟩
  · obtain ⟨W, W', c, c', d, m, m', md, p, ⟨X, rfl⟩, Y, rfl⟩ := K.split h k
    simp only [e]; exact K.atlas.atlasDegree_tens τ m m' md p D E X Y
  · obtain ⟨W, W', c, c', d, m, m', md, p, ⟨A, a⟩, B, b⟩ := K.split ((On S).prod h' h) ((On Sᶜ).prod k' k)
    have := K.atlas.slopes_tens τ m m' md p D E ⟨A.map .fst, by simp [a]⟩ ⟨A.map .snd, by simp [a]⟩
      ⟨B.map .fst, by simp [b]⟩ ⟨B.map .snd, by simp [b]⟩ l l'
    simp only [SlopesNear, e]
    exact ⟨this.1, fun a b r r' h k Z _ => this.2 a b r r' (h · trivial) (k · trivial) Z⟩

end Colimit
end GaussianFoundations.Bridge
