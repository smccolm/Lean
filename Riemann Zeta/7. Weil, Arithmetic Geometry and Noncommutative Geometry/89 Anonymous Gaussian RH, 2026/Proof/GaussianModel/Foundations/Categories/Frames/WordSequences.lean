-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Frames.LimitOfCharts
import GaussianModel.Foundations.Categories.Frames.Words
import GaussianModel.Foundations.Categories.Frames.StrictFactors
import GaussianModel.Foundations.Categories.StrictConstants.LimitRealisations

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Function Filter Topology Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} (Λ : LimitCategory (fun _ => C) ξ) (Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L')
  {U V : ConstSeq fun _ => C} {κ : Type} [Finite κ]

theorem inj_of_rank {A W : C} (b : IsBundle A) {f : κ → (A ⟶ W)} (e : rank A = rnk (im f)) : Injective (ev f) := by
  have h := excess_im f ⊥
  rw [excess_of_ge bot_le, size_bot, size_ofSubobject, e, sub_right_inj] at h
  exact (injective_iff_map_eq_zero _).2 fun a z => Cat.mem_bot.1 (b _ h.symm ▸ mem_back.2 z)

theorem inj_strict {m : κ → (U ⟶ V)} (h : ∀ᶠ n in hyperfilter ℕ, Injective (ev fun i => (m i).hom n)) : Injective (ev fun i => Λ.strict.map (m i)) :=
  inj_of_rank (Λ.bundle _) (tendsto_nhds_unique (Λ.tendsto_rank_obj _) ((Λ.sumTo_sim m).tendsto_rank_of_sumTo.congr' (h.mono fun _ => size_im _)))

theorem iso_strict {u : U ⟶ V} (h : ∀ᶠ n in hyperfilter ℕ, IsIso (u.hom n)) : IsIso (Λ.strict.map u) := by
  have i := inj_strict Λ (m := fun _ : Unit => u) (h.mono fun _ _ => ev_unit_inj _)
  have e := ((Λ.sumTo_sim fun _ : Unit => u).congr (h.mono fun _ _ => im_epi _)).unique Λ.sumTo_top (Λ.sat_sim _) (sat_self _)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ (mono_iff.2 fun _ _ e => i (funext fun _ => e))
    (epi_iff.2 fun a => (e.ge (x := fun _ => a) trivial).imp fun _ e => congrFun e ())

/-- Construction for word sequences used in `Cat.Frames.exists_exact`, `Cat.Frames.Words.obj`. -/
abbrev seq {W : ℕ → C} (s : ∀ n, Spectator (W n)) : ConstSeq fun _ => C := ⟨W, fun n => (s n).const, 1, .of_forall fun n => (s n).rank.le⟩

theorem spec_strict (s : ∀ n, Spectator (V.obj n)) : Spectator (Λ.strict.obj V) := ⟨Λ.constant V, Λ.rank_strict fun n => (s n).rank⟩

theorem exists_exact (s : Spectator (Λ.strict.obj V)) : ∃ (W : ℕ → C) (h : ∀ n, Spectator (W n)), Nonempty (Pad Λ.strict V (seq h)) := by
  have t : Tendsto (fun n => rank (V.obj n)) _ _ := s.rank ▸ Λ.tendsto_rank_obj (V.tame ξ)
  choose P p r using fun n => Rules.exists_constant (C := C) (inv_nonneg.2 (Rules.rank_nonneg (V.obj n)))
  have i : Tendsto (fun n => rank (P n)) (hyperfilter ℕ) (𝓝 1) := by simpa [r] using t.inv₀ one_ne_zero
  let Q : ConstSeq fun _ => C := ⟨P, p, 2, i.eventually_le_const one_lt_two⟩
  have key n : ∃ (W : C) (u : P n ⊗ V.obj n ⟶ W), Spectator W ∧ (rank (V.obj n) ≠ 0 → IsIso u) := by
    by_cases z : rank (V.obj n) = 0
    exacts [⟨_, 0, .unit, absurd z⟩, ⟨_, 𝟙 _, ⟨(Q ⊗ V).2.1 n, by simp [Rules.rank_tensor _ (p n).1, r, z]⟩, fun _ => inferInstance⟩]
  choose W u w h using key
  exact ⟨W, w, ⟨{
    spec := ⟨Λ.constant Q, tendsto_nhds_unique (Λ.tendsto_rank_obj _) i⟩, u := ⟨u⟩, iso := iso_strict Λ ((t.eventually_ne one_ne_zero).mono h) }⟩⟩

theorem exists_sat_eq {W : C} (c : Chart L W) (X : SumSubobject W κ) : ∃ Y, Sat Y ⊤ ∧ c Y = c X :=
  let ⟨Y, l, r, s⟩ := exists_sat (le_top : X ≤ ⊤); ⟨Y, s, (eq_of_le_of_rk_le (c.mono l) (by simp [r])).symm⟩

theorem Keeps.exists_flat {W : C} {c : Chart L W} (k : Keeps c) {Y : L.Sub κ} (n : Neutral Y) : (∃ X, c X = Y) → ∃ X, dgr X = 0 ∧ c X = Y := by
  rintro ⟨X, rfl⟩
  obtain ⟨Y, s, e⟩ := exists_sat_eq c X
  exact ⟨Y, by rw [← neg_eq_zero, ← k.ht_eq s, e, n.2], e⟩

namespace Converges
variable {Λ Ω} {c : ∀ n, Chart L (V.obj n)} {d : Chart L' (Λ.strict.obj V)} (h : Converges Ω c d) {c' : ∀ n, Chart L (U.obj n)}
  {d' : Chart L' (Λ.strict.obj U)}
include h

theorem to_pad (p : Pad Λ.strict U V) {X} {Y : SumSubobject _ κ} (t : Λ.SumTo (F := U.tame ξ) X Y) :
    Ω.To (fun n => c n (push (p.u.hom n) (up (p.P.obj n) (X n)))) (d (p Y)) := by
  refine h (.of_dist ((((Λ.sumTo_top (F := p.P.tame ξ)).tensor t).reindex (.punitProd κ)).push (F' := V.tame ξ) ⟨p.u.hom⟩) ?_)
  have e : Functor.LaxMonoidal.μ Λ.strict p.P U = Functor.LaxMonoidal.μ Λ.lim _ _ := (congrArg (_ ≫ ·) (Λ.lim.map_id _)).trans (Category.comp_id _)
  rw [Pad.apply_eq, e, ← push_push]; exact (congrArg (dist _ <| push _ ·) ((pushHom _).map_reindex ..)).trans (dist_self _)

theorem pad (h' : Converges Ω c' d') (p : Pad Λ.strict U V)
    (e : ∀ᶠ n in hyperfilter ℕ, ∀ X : SumSubobject _ κ, c n (push (p.u.hom n) (up (p.P.obj n) X)) = c' n X) (Y : SumSubobject _ κ) : d (p Y) = d' Y :=
  (Λ.exists_sumTo Y).elim fun _ t => ((h.to_pad p t).congr (e.mono fun _ e => e _)).unique (h' t)

theorem exists_pad (h' : Converges Ω c' d') (l : ∀ᶠ n in hyperfilter ℕ, (c' n).ExtendsBySpectator (c n)) :
    ∃ p : Pad Λ.strict U V, ∀ {κ : Type} [Finite κ] (Y : SumSubobject _ κ), d (p Y) = d' Y := by
  have key n : ∃ (P : C) (u : P ⊗ U.obj n ⟶ V.obj n), Spectator P ∧
      ((c' n).ExtendsBySpectator (c n) → IsIso u ∧ ∀ {κ : Type} [Finite κ] (X : SumSubobject _ κ), c n (push u (up P X)) = c' n X) := by
    obtain ⟨P, u, s, k⟩ | z := em ((c' n).ExtendsBySpectator (c n))
    exacts [⟨P, u, s, fun _ => k⟩, ⟨_, 0, .unit, (absurd · z)⟩]
  choose P u s k using key
  exact ⟨{ spec := spec_strict Λ (V := seq s) s, u := ⟨u⟩, iso := iso_strict Λ (l.mono fun n l => (k n l).1) }, h.pad h' _ (l.mono fun n l => (k n l).2)⟩

theorem exists_strict (k : ∀ n, Keeps (c n)) {X} {Z : L'.Sub κ} (t : Ω.To X Z) (e : ∀ᶠ n in hyperfilter ℕ, Neutral (X n) ∧ ∃ Y, c n Y = X n) :
    ∃ Y, Frames.strict Λ.strict V Y ∧ d Y = Z := by
  have key n : ∃ Y, dgr Y = 0 ∧ ((Neutral (X n) ∧ ∃ Y, c n Y = X n) → c n Y = X n) := by
    by_cases z : Neutral (X n) ∧ ∃ Y, c n Y = X n
    exacts [((k n).exists_flat z.1 z.2).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨⊥, size_bot _, (absurd · z)⟩]
  choose X' z r using key
  obtain ⟨Y, s, l, -⟩ := Λ.exists_lim (F := V.tame ξ) (X := X') (c := 0) (.of_tendsto tendsto_const_nhds (.of_forall fun n => div_nonneg (z n).ge (by positivity)))
  exact ⟨Y, Λ.sim_iff.2 ⟨s, _, l, z⟩, ((h l).congr (e.mono r)).unique t⟩

end Converges

variable (C) in
/-- `ℕ → {l : List (Letter C) // l.Nodup}`, as used in `Cat.Frames.long_subset`, `Cat.Frames.exists_long`. -/
abbrev Words := ℕ → {l : List (Letter C) // l.Nodup}

/-- Construction for word sequences used in `Cat.Frames.long_subset`, `Cat.Frames.exists_long`. -/
def long : Filter (Words C) := .ofCountableInter {p | ∃ s : ℕ → List (Letter C), ∀ t : Words C, (∀ᶠ n in hyperfilter ℕ, s n ⊆ t n) → t ∈ p}
  (fun F c h => by
    obtain ⟨f, e⟩ := Set.countable_iff_exists_subset_range.1 c
    choose! s h using h
    refine ⟨fun n => (List.range n).flatMap fun i => @s (f i) n, fun t l p m => h m t ?_⟩
    obtain ⟨i, rfl⟩ := e m
    filter_upwards [l, Nat.hyperfilter_le_atTop (eventually_gt_atTop i)] with n l k a m using l (List.mem_flatMap.2 ⟨i, List.mem_range.2 k, m⟩))
  fun _ _ ⟨s, e⟩ h => ⟨s, fun t l => h (e t l)⟩

instance : CountableInterFilter (long (C := C)) := countableInter_ofCountableInter ..

omit [MonoidalCategory C] [SymmetricCategory C] [Rules C] in
theorem long_subset (s : ℕ → List (Letter C)) : ∀ᶠ t : Words C in long, ∀ᶠ n in hyperfilter ℕ, s n ⊆ t n := ⟨s, fun _ => id⟩

omit [MonoidalCategory C] [SymmetricCategory C] [Rules C] in
theorem exists_long {p : Words C → Prop} (s : ℕ → List (Letter C)) : (∀ᶠ t in long, p t) → ∃ t, p t ∧ ∀ n, s n ⊆ t n := fun ⟨s', h⟩ => by
  choose t d a b using fun n => Bridge.Cocone.exists_union (s n) (s' n)
  exact ⟨fun n => ⟨t n, d n⟩, h _ (.of_forall b), a⟩

omit [MonoidalCategory C] [SymmetricCategory C] [Rules C] in
theorem long_separable {α : Type} [MetricSpace α] {s : Set α} {p : Words C → Set α} (h : TopologicalSpace.IsSeparable s) (c : ∀ t, IsClosed (p t))
    (e : ∀ x ∈ s, ∀ᶠ t in long, x ∈ p t) : ∀ᶠ t in long, s ⊆ p t :=
  let ⟨_, l, k, d⟩ := h.exists_countable_dense_subset
  ((eventually_countable_ball k).2 fun x m => e x (l m)).mono fun t h => d.trans (closure_minimal h (c t))

variable (K : Completion C L) (t : Words C)

/-- Construction for word sequences used in `Cat.Frames.Words.keeps`, `Cat.Frames.Words.converges`. -/
abbrev Words.obj := seq fun n => spectator_word (U := factor C) (·.2.2) (t n)

/-- Construction for word sequences used in `Cat.Frames.Words.keeps`, `Cat.Frames.Words.converges`. -/
def Words.chart : Chart L' (Λ.strict.obj t.obj) := (exists_converges Λ Ω fun n => keeps_word K _ (t n).2).choose

theorem Words.converges : Converges Ω (fun n => K.φ _ (t n).2) (t.chart Λ Ω K) := Exists.choose_spec _
theorem Words.keeps : Keeps (t.chart Λ Ω K) := (t.converges ..).keeps fun _ => keeps_word ..

/-- Construction for word sequences used in `Cat.Frames.long_constants`. -/
def Words.constants : Class L' := Ω.cls fun n => Neutral ⊓ K.inWord _ (t n).2

variable {Ω K} {Y : L'.Sub κ}

theorem long_constants (s : K.Saturated) : Ω.Strict Y → ∀ᶠ t : Words C in long, t.constants Ω K Y := fun ⟨X, l, h⟩ => by
  choose w X' k z d using fun n : ℕ => s (h n) (1 / (n + 1)) (by positivity)
  have l := l.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).le) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
  classical
  refine (long_subset w).mono fun t e => ⟨fun n => if w n ⊆ t n then X' n else ⊥, l.congr (e.mono (by simp +contextual)), fun n => ?_⟩
  dsimp only; split_ifs with m; exacts [⟨z n, K.has_mono (k n) (t n).2 m⟩, Class.bot _]

theorem Words.exists_eq {X} {a : ℝ} (l : Ω.To X Y)
    (h : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∃ Z, K.Has (t n).1 Z ∧ dist Z (X n) ≤ ε ∧ ht Z / (ξ n).exp ≤ a) : ∃ Z, t.chart Λ Ω K Z = Y := by
  obtain ⟨Z, e, k, z, d⟩ := Ω.diagonal (fun n => ⟨⊤, (K.inWord _ (t n).2).top⟩) h
  choose _ Z s r using fun n => K.exists_sat (k n)
  obtain ⟨Y', -, l', -⟩ := Λ.exists_lim (F := t.obj.tame ξ) (X := Z) (c := -a) <| .of_tendsto tendsto_const_nhds <| d.mono fun n h => by
    rw [← r, K.ht_eq _ _ (s n), neg_div] at h; exact neg_le.1 h.2
  exact ⟨Y', ((t.converges Λ Ω K l').congr (.of_forall r)).unique (l.congr_dist (squeeze_zero' (by simp) (d.mono fun _ => And.left) z))⟩

theorem eventually_long_chart_surjOn {s : Set (L'.Sub κ)} (h : TopologicalSpace.IsSeparable s) : ∀ᶠ t : Words C in long, ∀ Y ∈ s, Bdl Y → ∃ Z, t.chart Λ Ω K Z = Y := by
  have key (a : ℕ) : ∀ᶠ t : Words C in long, {Y ∈ s | Bdl Y ∧ ht Y < a} ⊆ closure {Y | (∃ Z, t.chart Λ Ω K Z = Y) ∧ ht Y < a} := by
    refine long_separable (h.mono fun _ => And.left) (fun _ => isClosed_closure) fun Y ⟨_, b, l⟩ => ?_
    obtain ⟨X, b⟩ := Ω.exists_best b
    choose w Z k d e using fun n : ℕ => K.dense (b.bdl n) (min (1 / (n + 1)) (ξ n).exp) (by positivity)
    refine (long_subset w).mono fun t m => subset_closure ⟨t.exists_eq Λ (a := a + 1) b.lim fun ε p => ?_, l⟩
    filter_upwards [m, b.tendsto_ht.eventually_le_const l, Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)] with n m l p
    exact ⟨Z n, K.has_mono (k n) (t n).2 m, (d n).le.trans (min_le_of_left_le p), by grw [e n, min_le_right, add_div, l, div_self_le_one]⟩
  refine (eventually_countable_forall.2 key).mono fun t h Y m b => ?_
  obtain ⟨⟨a, l⟩, X, x⟩ := And.intro (exists_nat_gt (ht Y)) (Ω.exists_to Y)
  refine t.exists_eq Λ (a := a) x fun ε p => ?_
  obtain ⟨_, ⟨⟨Z, rfl⟩, l⟩, d⟩ := Metric.mem_closure_iff.1 (h a ⟨m, b, l⟩) ε p
  obtain ⟨Z, s, e⟩ := exists_sat_eq (t.chart Λ Ω K) Z
  obtain ⟨X', b⟩ := Λ.exists_best s
  have b := e ▸ (t.converges Λ Ω K).best (fun _ => keeps_word ..) b
  filter_upwards [b.tendsto_ht.eventually_le_const l, (x.tendsto_dist b.lim).eventually_le_const d] with n l d
  exact ⟨_, ⟨_, _, rfl⟩, (dist_comm ..).trans_le d, l⟩

theorem long_closure {s : Set (L'.Sub κ)} (h : TopologicalSpace.IsSeparable s) : ∀ᶠ t : Words C in long, s ⊆ closure (.range (t.chart Λ Ω K ·)) :=
  long_separable h (fun _ => isClosed_closure) fun Y _ =>
    let ⟨X, b, l⟩ := mem_closure_iff_seq_limit.1 (Degrees.dense Y)
    (eventually_long_chart_surjOn Λ (Set.countable_range X).isSeparable).mono fun _ h => mem_closure_of_tendsto l (.of_forall fun n => h _ ⟨n, rfl⟩ (b n))

end GaussianFoundations.Cat.Frames
