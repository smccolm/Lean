-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Reduction.Defs
import GaussianModel.Foundations.Sheaves.Reduction.TorsionSheaves
import GaussianModel.Foundations.Sheaves.Reduction.Specialisation
import GaussianModel.Foundations.Ultralimits.SubquotientRank
import GaussianModel.Foundations.Ultralimits.Completeness
import GaussianModel.Foundations.Sites.Supports

noncomputable section
namespace GaussianFoundations.Reduction
open Lin.Sub Sheaf
variable {L K : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {X : L.Sub ι} {Y : L.Sub κ} {S T : Set Site}

theorem on_induction {p : L.Sub ι → Prop} (c : T.Countable) (h : On Tᶜ X) (cl : IsClosed {X | p X}) (H : ∀ X, Bdl X → On Tᶜ X → p X) : p X := by
  refine cl.closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨Y, b, d⟩ := Metric.mem_closure_iff.1 (Degrees.dense X) ε pos
  obtain ⟨S, s, cS, hS⟩ := On.exists_countable h
  obtain ⟨A, cA, dis, hA⟩ := exists_on_union S Y
  obtain ⟨g, fix, new⟩ := exists_copy cS cA c dis
  refine ⟨perm g Y, H _ ((subbundle_perm_iff g).2 b) (On.mono (On.copy hA fix) (Set.union_subset s new.subset_compl_left)), ?_⟩
  rwa [← On.fixed hS fix, Emb.dist_eq]

variable [Sheaves L] [Ranked K]

/-- Structure for reduction with fields `pos`, `im`, `im_map`, `rk_im`. See `Reduction.exists_images`. -/
structure Images (V : L.Div) (K : Lin) [Ranked K] where
  pos : PosDiv V
  /-- Field of `Images` used by `Reduction.Images.im_sup`, `Reduction.Images.im_inf`. -/
  im : Lax (Core.lin L) K
  im_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : im (F.map f) = (im F).map f
  rk_im {ι : Type} [Finite ι] (F : L.Sheaf ι) : rk (im F) = len F ((ideal V).pow ι) / ddeg V

theorem len_inf_comap {I : L.Sheaf Unit} (f : Mat ι κ) (F : L.Sheaf ι) {G : L.Sheaf κ} (l : I.pow κ ≤ G) :
    len (F ⊓ G.comap f) (I.pow ι) = len F (I.pow ι) - len (F.map f) G := by
  have := len_inf_eq F (G.comap f) (I.pow ι)
  rw [inf_eq_right.2 ((pow_le_comap I f).trans (comap_mono f l))] at this
  rw [len_map]; linarith

theorem exists_images (p : PosDiv V) : ∃ (K : Lin) (_ : Ranked K), Complete K ∧ Nonempty (Images V K) := by
  let Q : Subquot (Core.lin L) Unit := ⟨ideal V, ⊤, lt_top_iff_ne_top.2 fun e => p.pos.ne' (by rw [← height_ideal p.nonneg, e, height_top])⟩
  obtain ⟨r, hr⟩ : ∃ _ : Ranked Q.lin, ∀ {ι : Type} [Finite ι] (Y : Q.lin.Sub ι), rk Y = len (Q.raise Y) (Q.bot.pow ι) / ddeg V := by
    refine ⟨.of (fun {ι} _ Y => len (Q.raise Y) (Q.bot.pow ι) / ddeg V) ?_ ?_ ?_, fun Y => Ranked.rk_of ..⟩
    · simp [Q, height_ideal p.nonneg, p.pos.ne']
    · intro ι κ _ _ f Y
      rw [Q.raise_inf, Q.raise_comap, Q.raise_bot, Q.raise_map, len_sup_self, show Q.top = ⊤ from rfl, pow_top, inf_top_eq,
        len_inf_comap f _ le_rfl]; ring
    · intro ι _ Y Z h
      simp only [div_lt_div_iff_of_pos_right p.pos, len_of_ge (Q.le_raise _), sub_lt_sub_iff_left]
      exact height_lt (by simpa only [lt_iff_le_not_ge, Q.raise_le_iff] using h) (le_trans (by simp [Q]) (sat.mono (Q.le_raise Y)))
  have e {ι} [Finite ι] (F : L.Sheaf ι) : Q.raise (Q.lax F) = F ⊔ Q.bot.pow ι := by rw [Q.raise_lax]; simp [Q]
  let d := Ultra.diag (ultra (Filter.hyperfilter ℕ) fun _ => Q.lin)
  refine ⟨_, _, ?_, ⟨p, d.toLax.comp Q.lax, fun f F => ?_, fun F => ?_⟩⟩
  · infer_instance
  · rw [Lax.comp_apply, Lax.comp_apply, ← d.map_map, d.eq_iff, ← Q.raise_inj, Q.raise_map, e, e, Lin.Sub.map_sup, sup_assoc,
      sup_eq_right.2 (map_le_iff.2 (pow_le_comap _ f))]
  · rw [Lax.comp_apply, d.rk_eq, hr, e, len_sup_self]

namespace Images
variable (ψ : Images V K) (f : Mat ι κ) (F F' : L.Sheaf ι) {G : L.Sheaf κ}

theorem im_sup : ψ.im (F ⊔ F') = ψ.im F ⊔ ψ.im F' := by simp [Lin.Sub.sup_eq_map, ψ.im_map]

theorem im_sup_ideal : ψ.im (F ⊔ (ideal V).pow ι) = ψ.im F := by
  rw [im_sup, rk_eq_zero.1 (show rk (ψ.im ((ideal V).pow ι)) = 0 by rw [ψ.rk_im]; simp), sup_bot_eq]

theorem im_inf_comap (l : (ideal V).pow κ ≤ G) : ψ.im (F ⊓ G.comap f) = ψ.im F ⊓ (ψ.im G).comap f := by
  refine eq_of_le_of_rk_le (le_inf (ψ.im.mono inf_le_left) (ψ.im.le_comap inf_le_right)) (le_of_eq ?_)
  rw [rk_inf_comap, exc, ← ψ.im_map, ← im_sup]
  simp only [ψ.rk_im, len_inf_comap f F l, len_sup_eq, sup_eq_left.2 l]; ring

theorem im_inf {F'} (l : (ideal V).pow ι ≤ F') : ψ.im (F ⊓ F') = ψ.im F ⊓ ψ.im F' := by simpa using ψ.im_inf_comap 1 F l

theorem rk_sheaf (h : Bdl X) : rk (ψ.im (sheaf X)) = rk X := by
  rw [ψ.rk_im, len_reduction ψ.pos.nonneg h, mul_div_cancel_left₀ _ ψ.pos.pos.ne']

theorem exists_spec [Complete K] : ∃ φ : Spec L K, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → φ X = ψ.im (sheaf X) := by
  have H (ι : Type) [Finite ι] : ∃ g : L.Sub ι → K.Sub ι, Continuous g ∧ ∀ X, Bdl X → g X = ψ.im (sheaf X) := by
    have e {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) : exc (ψ.im (sheaf X)) (ψ.im (sheaf Y)) ≤ exc X Y := by
      have b := Bdl.sup h h'
      rw [exc, exc, ψ.rk_sheaf h', ← ψ.rk_sheaf b, ← im_sup]
      gcongr; exact sup_le (sheaf_mono b le_sup_left) (sheaf_mono b le_sup_right)
    have u := (LipschitzWith.mk_one (f := fun X : {X : L.Sub ι | Bdl X} => ψ.im (sheaf X.1))
      fun X Y => add_le_add (e X.2 Y.2) (e Y.2 X.2)).uniformContinuous
    exact ⟨_, (Degrees.dense.uniformContinuous_extend u).continuous, fun X h => Degrees.dense.extend_of_ind u ⟨X, h⟩⟩
  choose g c e using H
  refine ⟨⟨⟨g _, by simp [e], by simp [e], @fun ι κ _ _ f X Y l => ?_⟩, @fun ι _ => ?_⟩, e _ _⟩
  · suffices ∀ X Y, (g ι X).map f ≤ g κ (X.map f ⊔ Y) from map_le_iff.1 (by simpa only [sup_eq_right.2 (map_le_iff.2 l)] using this X Y)
    have := c ι; have := c κ
    refine fun X => isBundle_induction (isClosed_le (by fun_prop) (by fun_prop)) fun Y hY => ?_
    revert X
    refine isBundle_induction (isClosed_le (by fun_prop) (by fun_prop)) fun X hX => ?_
    rw [e _ _ hX, e _ _ (by in_class), ← ψ.im_map]
    exact ψ.im.mono (le_sheaf (by in_class) (by simp [hX]))
  · exact eq_of_eq_on_bundle₂ (fun X h => by simp only [e _ _ h, ψ.rk_sheaf h]) (continuous_rk.comp (c ι))

/-- Construction for reduction used in `Reduction.Images.closure_lying`, `Reduction.Images.rk_tens_sheaf`. -/
def lying (S : Set Site) : Class K where
  Mem {ι} _ Z := ∃ F, Lies S F ∧ (ideal V).pow ι ≤ F ∧ ψ.im F = Z
  top := ⟨⊤, by simp⟩
  inf := by rintro _ _ _ _ ⟨F, h, l, rfl⟩ ⟨G, h', l', rfl⟩; exact ⟨_, (Lies S).inf h h', le_inf l l', ψ.im_inf F l'⟩
  map := by
    rintro _ _ _ _ f _ ⟨F, h, l, rfl⟩
    have : Lies S (ideal V) := ⟨∅, by simp⟩
    exact ⟨F.map f ⊔ (ideal V).pow _, by in_class, le_sup_right, by rw [im_sup_ideal, im_map]⟩
  comap := by
    rintro _ _ _ _ f _ ⟨F, h, l, rfl⟩
    exact ⟨F.comap f, by in_class, (pow_le_comap _ f).trans (comap_mono f l), by simpa using ψ.im_inf_comap f ⊤ l⟩

theorem rk_tens_sheaf {Z : K.Sub ι} (h : ψ.lying Tᶜ Z) (b : Bdl Y) (o : On T Y) : rk (Z.tens (ψ.im (sheaf Y))) = rk Z * rk Y := by
  obtain ⟨F, h, l, rfl⟩ := h
  have i : Lies Tᶜ (ideal V) := ⟨∅, by simp⟩
  have o : Lies T (sheaf Y) := let ⟨A, s, c, e⟩ := o; ⟨A, s, c, fun g hg => by simp [e g hg]⟩
  have H {F : L.Sheaf ι} (h : Lies Tᶜ F) (l : (ideal V).pow ι ≤ F) : height ((sheaf Y).tens F) = Nat.card ι * ht Y + rk Y * height F := by
    rw [← sheaf_product ⟨T, o, h⟩, height_product ⟨T, o, h⟩, show sat F = ⊤ by simpa using sat.mono l]; simp [b]
  have l' := pow_right (ι := κ) (κ := ι) (ideal V) ▸ right_mono (κ := κ) l
  rw [← tens_comm, rk_reindex, tens, ← Lax.map_left, ← Lax.map_right, ← ψ.im_inf _ l', ψ.rk_im, ψ.rk_im, len_of_ge l, len_eq, inf_assoc,
    inf_eq_right.2 l', ← pow_right, ← tens, ← tens, H h l, H (by in_class) le_rfl]; ring

variable {φ : Spec L K} (e : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → φ X = ψ.im (sheaf X))
include e

theorem rk_map : ∀ X : L.Sub ι, rk ((φ X).map f) = lenAt V f X / ddeg V :=
  eq_of_eq_on_bundle₂ fun X h => by rw [e h, ← ψ.im_map, ψ.rk_im, lenAt_eq_len ψ.pos.nonneg f h]

theorem closure_lying (c : T.Countable) (h : On Tᶜ X) : (ψ.lying Tᶜ).closure (φ X) :=
  on_induction (p := fun X => (ψ.lying Tᶜ).closure (φ X)) c h ((Class.closed_closure _ ι).preimage φ.continuous) fun X b ⟨A, s, c, fix⟩ =>
    Class.le_closure _ ⟨sheaf X ⊔ (ideal V).pow ι, ⟨A, s, c, fun g hg => by simp [fix g hg]⟩, le_sup_right, by rw [im_sup_ideal, e b]⟩

theorem rk_tens {Z : K.Sub ι} (h : spanned φ.toLax (On S) Z) (o : On Sᶜ Y) : rk (Z.tens (φ Y)) = rk Z * rk Y := by
  let P : Class K := ⟨fun Z => ∃ A ⊆ S, A.Countable ∧ ∀ T : Set Site, T.Countable → A ⊆ Tᶜ → (ψ.lying Tᶜ).closure Z, ⟨∅, by simp⟩,
    fun ⟨A, s, c, h⟩ ⟨B, s', c', h'⟩ => ⟨A ∪ B, Set.union_subset s s', c.union c', fun T c l =>
      Class.inf _ (h T c (Set.union_subset_iff.1 l).1) (h' T c (Set.union_subset_iff.1 l).2)⟩,
    fun ⟨A, s, c, h⟩ => ⟨A, s, c, fun T c l => Class.map _ (h T c l)⟩, fun ⟨A, s, c, h⟩ => ⟨A, s, c, fun T c l => Class.comap _ (h T c l)⟩⟩
  have h := h P.closure ⟨P.closed_closure, fun _ _ X h => P.le_closure <|
    let ⟨A, s, c, h⟩ := On.exists_countable h; ⟨A, s, c, fun T c l => ψ.closure_lying e c (On.mono h l)⟩⟩
  have cl (Y : L.Sub κ) : IsClosed {Z : K.Sub ι | rk (Z.tens (φ Y)) = rk Z * rk Y} := isClosed_eq (by fun_prop) (by fun_prop)
  refine Class.closure_induction h (cl Y) fun Z ⟨A, s, c, h⟩ => ?_
  refine on_induction (p := fun Y => rk (Z.tens (φ Y)) = rk Z * rk Y) c (On.mono o (Set.compl_subset_compl.2 s))
    (isClosed_eq (by fun_prop) (by fun_prop)) fun Y b o => ?_
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  exact Class.closure_induction (h T c (Set.subset_compl_comm.1 l)) (cl Y) fun Z h => e b ▸ ψ.rk_tens_sheaf h b o

end Images

theorem exists_reduction (V : L.Div) : ∃ (K : Lin) (_ : Ranked K) (φ : Spec L K), Complete K ∧
    (∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι),
      (PosDiv V → rk ((φ X).map f) = lenAt V f X / ddeg V) ∧ (¬PosDiv V → rk ((φ X).map f) = rk (X.map f))) ∧
    ∀ {ι κ : Type} [Finite ι] [Finite κ] {S} {Z : K.Sub ι} {Y : L.Sub κ}, spanned φ.toLax (On S) Z → On Sᶜ Y → rk (Z.tens (φ Y)) = rk Z * rk Y := by
  by_cases p : PosDiv V
  · obtain ⟨K, _, c, ⟨ψ⟩⟩ := exists_images p
    obtain ⟨φ, e⟩ := ψ.exists_spec
    exact ⟨K, _, φ, c, fun f X => ⟨fun _ => ψ.rk_map f e X, absurd p⟩, ψ.rk_tens e⟩
  · exact ⟨L, inferInstance, (Emb.id L).toSpec, inferInstance, fun f X => ⟨fun h => absurd h p, fun _ => rfl⟩,
      fun h => Tensor.rk_tens (h _ ⟨On.closed _, fun _ _ _ h => h⟩)⟩

instance : Reductions L := Classical.choice <| by
  choose K r φ c m t using exists_reduction (L := L)
  exact ⟨⟨K, c, φ, fun h f X => (m _ f X).1 h, fun h f X => (m _ f X).2 h, t _⟩⟩

end GaussianFoundations.Reduction
