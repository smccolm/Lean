-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.FirstLimit.LimitOperations
import GaussianModel.Foundations.Categories.Defs

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) {E F : TameSeq C ξ} {κ : Type} [Finite κ]
  {X X' : ∀ n, SumSubobject (F.obj n) κ} {c : ℝ}

/-- Predicate for first limit used in `Cat.Reaches.of_tendsto`, `Cat.Reaches.exists_tame`. -/
def Reaches (X : ∀ n, SumSubobject (F.obj n) κ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∃ Z, dist Z (X n) ≤ ε ∧ c - ε ≤ dgr Z / (ξ n).exp

theorem Reaches.of_tendsto {a : ℕ → ℝ} (t : Tendsto a (hyperfilter ℕ) (𝓝 c)) (h : ∀ᶠ n in hyperfilter ℕ, a n ≤ dgr (X n) / (ξ n).exp) : Reaches X c :=
  fun ε p => (h.and (t.eventually_const_le (sub_lt_self c p))).mono fun n h => ⟨X n, by simpa using p.le, h.2.trans h.1⟩

theorem tendsto_zero_of_le {I : Type} {l : Filter I} {f : I → ℝ} (p : ∀ n, 0 ≤ f n) (h : ∀ ε > 0, ∀ᶠ n in l, f n ≤ ε) : Tendsto f l (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 (by simpa [abs_of_nonneg (p _)] using h)

theorem Reaches.exists_tame (h : Reaches X c) : ∃ (E : TameSeq C ξ) (f : κ → (E ⟶ F)), (∀ n, Injective (ev fun i => (f i).hom n)) ∧
    ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, dist (im fun i => (f i).hom n) (X n) ≤ ε ∧ c - ε ≤ degree (E.obj n) / (ξ n).exp := by
  obtain ⟨⟨S, b, ⟨r, hr⟩, t⟩, q⟩ : ∃ S : TameSeq C ξ, ∀ n, IsQuot ⊥ (⊤ : SumSubobject (F.obj n) κ) (S.obj n) :=
    ⟨_, fun n => im_sum (F := F) (κ := κ) (term n) ▸ isQuot_im (ev_map_sum (term n) F).1⟩
  obtain ⟨M, m⟩ : ∃ M, ∀ᶠ n in hyperfilter ℕ, ∀ Z : SumSubobject (F.obj n) κ, dgr Z / (ξ n).exp ≤ M := by
    obtain ⟨a, t⟩ := t 1 one_pos
    refine ⟨1 + |a| * r, (t.and hr).mono fun n ⟨t, hr⟩ Z => (div_le_iff₀ (ξ n).exp_pos).2 ?_⟩
    have k : a * rnk Z ≤ |a| * r := mul_le_mul (le_abs_self a) ((subobjectRank_mono le_top).trans (by simpa [(q n).size rank] using hr)) (subobjectRank_nonneg _) (abs_nonneg _)
    have := (q n).le_h₀ (Y := Z) (b n) (-(a * (ξ n).exp)) bot_le le_top
    simp only [size_bot] at this
    nlinarith [h₁_nonneg (S n) (a * (ξ n).exp), (ξ n).exp_pos]
  obtain ⟨s, lub⟩ := Real.exists_isLUB (s := {c | Reaches X c}) ⟨c, h⟩
    ⟨M + 1, fun c h => let ⟨n, ⟨Z, _, l⟩, m⟩ := ((h 1 one_pos).and m).exists; by linarith [m Z]⟩
  obtain ⟨Z, z⟩ := exists_diagonal_pos (l := hyperfilter ℕ) (p := fun ε n Z => dist Z (X n) ≤ ε ∧ s - ε ≤ dgr Z / (ξ n).exp) (fun ε p => by
    obtain ⟨c, h, l, -⟩ := lub.exists_between_sub_self (half_pos p)
    exact (h _ (half_pos p)).mono fun n ⟨Z, _, _⟩ => ⟨Z, by linarith, by linarith⟩) fun _ l h => ⟨h.1.trans l, by linarith [h.2]⟩
  choose A f i e using fun n => exists_im (Z n)
  have u n := e n ▸ isQuot_im (i n)
  have B n := bundle_of_inj (F.2.1 n) (i n)
  refine ⟨⟨A, B, ⟨r, hr.mono fun n => le_trans (by rw [(u n).size rank, (q n).size rank]; gcongr; simp)⟩, fun ε p => ?_⟩, fun i => ⟨(f · i)⟩, i,
    fun ε p => (z ε p).mono fun n k => ⟨e n ▸ k.1, by dsimp only; grw [lub.1 h, (u n).size degree, k.2]; simp⟩⟩
  have no : ¬Reaches X (s + ε / 4) := fun h => by linarith [lub.1 h]
  simp only [Reaches, not_forall, ← Ultrafilter.eventually_not, not_exists, not_and, not_le] at no
  obtain ⟨⟨η, p', no⟩, a₀, t⟩ := And.intro no (t _ (half_pos p))
  obtain ⟨a, l₀, l₁, l₂⟩ := ((eventually_ge_atTop a₀).and <| (eventually_ge_atTop 0).and <|
    (tendsto_id.atTop_mul_const (half_pos p')).eventually_ge_atTop (M - s)).exists
  refine ⟨a, ?_⟩
  filter_upwards [t, m, no, z _ (half_pos p'), z (ε / 4) (by positivity)] with n t m no ⟨d, _⟩ ⟨_, g⟩
  have x := (ξ n).exp_pos
  obtain ⟨⟨Y, -, -, y⟩, Y', -, l, y'⟩ := And.intro ((u n).exists_h₀ (B n) (-(a * (ξ n).exp))) ((u n).exists_h₀ (B n) (a * (ξ n).exp))
  have k : dgr Y' / (ξ n).exp ≤ s + ε / 4 + a * dist Y' (Z n) := by
    obtain k | k := le_total (dist Y' (Z n)) (η / 2)
    · linarith [no Y' (by linarith [dist_triangle Y' (Z n) (X n)]), mul_nonneg l₁ (dist_nonneg (x := Y') (y := Z n))]
    · grw [m, ← k]; dsimp at l₂; linarith
  rw [div_le_iff₀ x, dist_eq_rank_sub_of_le l] at k; rw [le_div_iff₀ x] at g
  rw [h₁_eq (B n), y, y', (u n).size rank, (u n).size degree]
  linarith [(q n).le_h₀ (Y := Y) (b n) (-(a * (ξ n).exp)) bot_le le_top, h₀_mono (b n) (neg_le_neg (mul_le_mul_of_nonneg_right l₀ x.le)),
    h₁_nonneg (S n) (a₀ * (ξ n).exp)]

namespace LimitCategory

theorem exists_lim (h : Reaches X c) : ∃ Y, Sat Y ⊤ ∧ Λ.SumTo X Y ∧ c ≤ dgr Y := by
  obtain ⟨E, f, i, h⟩ := h.exists_tame
  obtain ⟨Y, s, -, d, l⟩ := exists_saturation (im fun i => Λ.lim.map (f i))
  refine ⟨Y, s, .of_dist ⟨E, f, rfl, tendsto_zero_of_le (fun _ => dist_nonneg) fun ε p => (h ε p).mono fun _ => And.left⟩ d, .trans ?_ l⟩
  rw [size_im _ (Λ.ev_injective i)]
  exact le_of_forall_sub_le fun ε p => ge_of_tendsto (Λ.tendsto_degree E) ((h ε p).mono fun _ => And.right)

theorem exists_to {X : ∀ n, Subobject (F.obj n)} {a : ℕ → ℝ} (t : Tendsto a (hyperfilter ℕ) (𝓝 c))
    (h : ∀ᶠ n in hyperfilter ℕ, Statement.height (X n) / (ξ n).exp ≤ a n) : ∃ Y, IsSubbundle Y ∧ Λ.HasSubobjectLimit X Y ∧ Statement.height Y ≤ c := by
  obtain ⟨Y, s, t, l⟩ := Λ.exists_lim (X := fun n => auxiliaryTransform (X n)) (.of_tendsto t.neg (by simpa [Statement.height, neg_div, neg_le] using h))
  obtain ⟨Y, rfl⟩ := auxiliaryTransform.surjective Y
  exact ⟨Y, subbundle_iff.2 s, to_iff.2 t, by simpa [Statement.height, neg_le] using l⟩

/-- Conditions for first limit with fields `lim`, `tendsto_rescaled_degree`, `sub`, `quot`. See `Cat.LimitCategory.best_im`. -/
structure Best (X : ∀ n, SumSubobject (F.obj n) κ) (Y : SumSubobject (Λ.lim.obj F) κ) : Prop where
  lim : Λ.SumTo X Y
  tendsto_rescaled_degree : Tendsto (fun n => dgr (X n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (dgr Y))
  sub : ∃ (E : _) (f : κ → (E ⟶ F)), (im fun i => Λ.lim.map (f i)) = Y ∧ ∀ n, Injective (ev fun i => (f i).hom n) ∧ (im fun i => (f i).hom n) = X n
  quot : ∃ G : TameSeq C ξ, ∀ n, IsQuot (X n) ⊤ (G.obj n)

variable {Λ} {Y Y' : SumSubobject (Λ.lim.obj F) κ}

theorem SumTo.le_dgr_of_reaches (h : Λ.SumTo X Y) (s : Sat Y ⊤) (r : Reaches X c) : c ≤ dgr Y := let ⟨_, t, k, l⟩ := Λ.exists_lim r; k.unique h t s ▸ l

theorem HasSubobjectLimit.unique {X : ∀ n, Subobject (F.obj n)} {Y Y'} (h : Λ.HasSubobjectLimit X Y) (k : Λ.HasSubobjectLimit X Y') (s : IsSubbundle Y) (t : IsSubbundle Y') : Y = Y' :=
  auxiliaryTransform.injective (h.sum.unique k.sum (subbundle_iff.1 s) (subbundle_iff.1 t))

theorem HasSubobjectLimit.height_le {X : ∀ n, Subobject (F.obj n)} {Y} (h : Λ.HasSubobjectLimit X Y) (s : IsSubbundle Y) {a : ℕ → ℝ} (t : Tendsto a (hyperfilter ℕ) (𝓝 c))
    (e : ∀ᶠ n in hyperfilter ℕ, Statement.height (X n) / (ξ n).exp ≤ a n) : Statement.height Y ≤ c :=
  let ⟨_, t, k, l⟩ := Λ.exists_to t e; k.unique h t s ▸ l

theorem Best.sat (h : Λ.Best X Y) (n) : Sat (X n) ⊤ := let ⟨G, q⟩ := h.quot; (q n).bundle_iff.1 (G.2.1 n)

variable (Λ)

theorem best_im {f : κ → (E ⟶ F)} (i : ∀ n, Injective (ev fun i => (f i).hom n)) (G : TameSeq C ξ)
    (q : ∀ n, IsQuot (im fun i => (f i).hom n) ⊤ (G.obj n)) : Λ.Best (fun n => im fun i => (f i).hom n) (im fun i => Λ.lim.map (f i)) :=
  ⟨Λ.sumTo_im f, by simpa only [size_im _ (i _), size_im _ (Λ.ev_injective i)] using Λ.tendsto_degree E, ⟨E, f, rfl, fun n => ⟨i n, rfl⟩⟩, G, q⟩

theorem recover_in {f : κ → (E ⟶ F)} (i : ∀ n, Injective (ev fun i => (f i).hom n)) (s : Sat Y (im fun i => Λ.lim.map (f i))) :
    ∃ (E' G : TameSeq C ξ) (g : κ → (E' ⟶ F)), (im fun i => Λ.lim.map (g i)) = Y ∧ (∀ n, Injective (ev fun i => (g i).hom n)) ∧
      (∀ n, IsQuot (im fun i => (g i).hom n) (im fun i => (f i).hom n) (G.obj n)) ∧ IsQuot Y (im fun i => Λ.lim.map (f i)) (Λ.lim.obj G) := by
  have e : along (fun i => Λ.lim.map (f i)) (auxiliaryTransform (back (fun i => Λ.lim.map (f i)) Y)) = Y := le_antisymm
    (by rintro _ ⟨x, h, rfl⟩; exact mem_back.1 (mem_ofSubobject_iff.1 h)) fun x h => by obtain ⟨a, rfl⟩ := s.le h; exact ⟨fun _ => a, mem_ofSubobject_iff.2 (mem_back.2 h), rfl⟩
  have q := (isQuot_ofSubobject_cokernel (back (fun i => Λ.lim.map (f i)) Y)).along (Λ.ev_injective i)
  rw [e, ← im_epi (𝟙 _), along_im] at q
  obtain ⟨E', G, u, v, x, k⟩ := Λ.recover (q.bundle_iff.2 (by simpa using s))
  rw [← k, img_top, ofSubobject_imageSubobject, along_im] at e
  exact ⟨E', G, fun i => u ≫ f i, by simpa using e, fun n => have := (x n).mono; ev_comp_inj (u.hom n) (i n), fun n => (x n).isQuot (i n),
    e ▸ (Λ.exact u v x).isQuot (Λ.ev_injective i)⟩

theorem exists_best (s : Sat Y ⊤) : ∃ X, Λ.Best X Y := by
  obtain ⟨E, G, g, rfl, i, q, -⟩ := Λ.recover_in (Y := Y) (fun n => (ev_map_sum (term n) F).1) (by rwa [im_sum])
  exact ⟨_, Λ.best_im i G fun n => im_sum (F := F) (κ := κ) (term n) ▸ q n⟩

theorem exists_chain {Q} (s' : Sat Y' ⊤) (s : Sat Y ⊤) (q : IsQuot Y' Y Q) : ∃ (X' X : _) (G : TameSeq C ξ), Λ.Best X' Y' ∧ Λ.Best X Y ∧
    (∀ n, IsQuot (X' n) (X n) (G.obj n)) ∧ IsQuot Y' Y (Λ.lim.obj G) ∧
      ∀ w, Tendsto (fun n => h₀ (G.obj n) (w * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (h₀ Q w)) := by
  obtain ⟨X, b⟩ := Λ.exists_best s
  obtain ⟨⟨E, f, rfl, i⟩, T, t⟩ := And.intro b.sub b.quot
  obtain ⟨E', G, g, rfl, j, k, l⟩ := Λ.recover_in (i · |>.1) (s'.mono q.le le_top)
  simp only [(i _).2] at k
  choose R r using fun n => exists_quot (le_top (a := im fun i => (g i).hom n))
  exact ⟨_, X, G, Λ.best_im j ⟨R, .extension (fun n => .of_quot (k n) (r n) (t n)) G.2 T.2⟩ r, b, k, l,
    fun w => l.h₀_eq q (s'.mono q.le le_top) w ▸ Λ.tendsto_h₀ G w⟩

variable {Λ} in
theorem SumTo.reaches (h : Λ.SumTo X Y) (s : Sat Y ⊤) : Reaches X (dgr Y) := fun ε p => by
  obtain ⟨X', b⟩ := Λ.exists_best s
  exact (((b.lim.tendsto_dist h).eventually_le_const (by simpa)).and (b.tendsto_rescaled_degree.eventually_const_le (sub_lt_self _ p))).mono fun _ h => ⟨_, h⟩

variable {U V : ConstSeq C}

theorem sumTo_sim (m : κ → (U ⟶ V)) : Λ.SumTo (F := V.tame ξ) (fun n => im fun i => (m i).hom n) (sim Λ.strict m) :=
  Λ.sumTo_im fun i => (ObjectProperty.ιOfLE (areConstants_le C ξ)).map (m i)

theorem dgr_sim_strict_eq_zero (m : κ → (U ⟶ V)) : dgr (sim Λ.strict m) = 0 := dgr_im_eq_zero (Λ.constant U) (Λ.constant V) _
theorem sat_sim (m : κ → (U ⟶ V)) : Sat (sim Λ.strict m) ⊤ := sat_top_of_dgr_eq_zero (Λ.constant V) (Λ.dgr_sim_strict_eq_zero m)

theorem sim_iff {Y : SumSubobject (Λ.strict.obj V) κ} :
    (∃ (U : _) (m : κ → (U ⟶ V)), sim Λ.strict m = Y) ↔ Sat Y ⊤ ∧ ∃ X, Λ.SumTo (F := V.tame ξ) X Y ∧ ∀ n, dgr (X n) = 0 := by
  refine ⟨by rintro ⟨U, m, rfl⟩; exact ⟨Λ.sat_sim m, _, Λ.sumTo_sim m, fun n => dgr_im_eq_zero (U.2.1 n) (V.2.1 n) _⟩, fun ⟨s, X, t, d⟩ => ?_⟩
  choose A f i e using fun n => exists_im (X n)
  obtain rfl := funext e
  exact ⟨⟨A, fun n => constant_of_inj (V.2.1 n) (i n) (size_im degree (i n) ▸ d n), _,
    by simpa only [size_im _ (i _)] using t.tendsto_rank_of_sumTo.eventually_le_const (lt_add_one _)⟩, fun i => ⟨(f · i)⟩, (Λ.sumTo_sim _).unique t (Λ.sat_sim _) s⟩

/-- Construction for first limit used in `Cat.LimitCategory.isStrict_iff`, `Cat.LimitCategory.isStrict_back`. -/
def constants (V : ConstSeq C) : Class (lin (Λ.strict.obj V)) where
  Mem {κ} _ Y := ∃ (U : _) (m : κ → (U ⟶ V)), sim Λ.strict m = Y
  top := Λ.sim_iff.2 ⟨sat_of_excess (by simp), _, Λ.sumTo_top, fun n => (flat (V.2.1 n)).top⟩
  inf h k := let ⟨s, _, t, d⟩ := Λ.sim_iff.1 h; let ⟨s', _, t', d'⟩ := Λ.sim_iff.1 k
    Λ.sim_iff.2 ⟨s.inf_top s', _, t.inf t', fun n => (flat (V.2.1 n)).inf (d n) (d' n)⟩
  map {_ _ _ _ f _} := fun ⟨U, m, e⟩ => ⟨U, f.app m, by simp only [← e, sim, map_im, map_app]⟩
  comap h := let ⟨s, _, t, d⟩ := Λ.sim_iff.1 h; Λ.sim_iff.2 ⟨s.comap_top _, _, t.comap _, fun n => (flat (V.2.1 n)).comap (d n)⟩

theorem isStrict_iff {Y : Subobject (Λ.strict.obj V)} : IsStrict Λ.strict Y ↔ Λ.constants V (auxiliaryTransform Y) := by
  simp only [IsStrict, ← auxiliaryTransform.injective.eq_iff (b := Y), img_top, ofSubobject_imageSubobject]
  exact exists_congr fun E => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨f, h⟩ => ⟨f (), h⟩⟩

theorem isStrict_back (u : κ → (U ⟶ V)) {Y} (h : Λ.constants V Y) : IsStrict Λ.strict (back (fun i => Λ.strict.map (u i)) Y) :=
  let ⟨s, _, t, d⟩ := Λ.sim_iff.1 h
  Λ.isStrict_iff.2 <| Λ.sim_iff.2 ⟨s.back _, _, (t.back fun i => (ObjectProperty.ιOfLE (areConstants_le C ξ)).map (u i)).sum,
    fun n => dgr_shf_back_eq_zero (U.2.1 n) (V.2.1 n) _ (d n)⟩

end LimitCategory
end GaussianFoundations.Cat
