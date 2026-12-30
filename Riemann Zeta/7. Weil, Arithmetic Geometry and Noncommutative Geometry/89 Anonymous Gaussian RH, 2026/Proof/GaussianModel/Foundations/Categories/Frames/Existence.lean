-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Frames.IncreasingConstants

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Function Filter Topology Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} {Λ : LimitCategory (fun _ => C) ξ} (Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L')
  {κ I : Type} [Finite κ] (K : Completion C L) (N : Set Site) (t : Words C) {V V' : ConstSeq fun _ => C} {s : Site}

/-- Predicate for existence used in `Cat.Frames.exists_joint`, `Cat.Frames.exists_single`. -/
def Framed (d : Chart L' (Λ.strict.obj (V ⊗ t.obj))) : Prop :=
  ∃ (l : ℕ → _) (c : ∀ n, Chart L (V.obj n ⊗ word (factor C) (t n))), (∀ n, Over K N (l n) (c n)) ∧ Converges Ω c d

omit [MonoidalCategory C] [SymmetricCategory C] [Rules C] in
theorem exists_fresh (c : N.Countable) (l : ℕ → List (Letter C)) : ∃ s ∉ N, ∀ n W, (s, W) ∉ l n := by
  obtain ⟨s, -, h⟩ := Site.exists_new Unit (c.union (Set.countable_iUnion fun n => Colimit.countable_sites (l n)))
  exact ⟨s (), fun m => h () (.inl m), fun n _ m => h () (.inr (Set.mem_iUnion.2 ⟨n, _, m, rfl⟩))⟩

variable (Λ) {N} in
theorem exists_single (v : ∀ n, Spectator (V.obj n)) (o : s ∉ N) (h : ∀ n W, (s, W) ∉ (t n).1) :
    ∃ d : Chart L' (Λ.strict.obj (V ⊗ t.obj)), Framed Ω K N t d ∧ Converges Ω (fun n => K.φ ((s, ⟨_, v n⟩) :: t n) ((t n).2.cons (h n _))) d :=
  (exists_converges Λ Ω (V := V ⊗ t.obj) fun n => keeps_word K _ ((t n).2.cons (h n ⟨_, v n⟩))).imp fun _ k =>
    ⟨⟨_, _, fun n => over_single K (a := (s, ⟨_, v n⟩)) _ o, k⟩, k⟩

variable {Ω K N t}

theorem Over.spec {W : C} {l t c} (o : Over K N (V := W) (t := t) l c) : Spectator W := by
  obtain ⟨e, h, j, -⟩ := o; exact ((K.φ _ (j.eq ▸ h).of_append_left).pull e).spec

section
variable {l : ℕ → List (Letter C)} {c : ∀ n, Chart L (V.obj n ⊗ word (factor C) (t n))} {d : Chart L' (Λ.strict.obj (V ⊗ t.obj))}
  (o : ∀ n, Over K N (l n) (c n)) (h : Converges Ω c d)

include h in
theorem Converges.on {S} (o : ∀ n (X : SumSubobject _ κ), On S (c n (push (β_ _ _).hom (up _ X)))) (b : Spectator (Λ.strict.obj t.obj)) (X : SumSubobject _ κ) :
    On S (d (Pad.right b X)) := (Λ.exists_sumTo X).elim fun _ x => Ω.on_of_to (h.to_pad (.right b) x) fun n => o n _

include h in
theorem Converges.left {c' : ∀ n, Chart L ((V'.obj n ⊗ V.obj n) ⊗ word (factor C) (t n))} {d'} (k : Converges Ω (V := (V' ⊗ V) ⊗ t.obj) c' d')
    (e : ∀ n {κ : Type} [Finite κ] (X : SumSubobject _ κ), c' n (push (α_ _ _ _).inv (up _ X)) = c n X) (v) : ((Pad.left v).beside _).chart d' = d :=
  chart_ext (k.pad h _ (.of_forall fun n X => .trans (by dsimp only; rw [id_whiskerRight, Category.comp_id]; rfl) (e n X)))

include o h in
theorem exists_joint (v : ∀ n, Spectator (V'.obj n)) (x : s ∉ N) (y : ∀ n W, (s, W) ∉ l n) {z : ∀ _, _} {e : Chart L' (Λ.strict.obj (V' ⊗ t.obj))}
    (k : Converges Ω (fun n => K.φ ((s, ⟨_, v n⟩) :: t n) (z n)) e) : ∃ j, Framed Ω K N t j ∧ Joint (t.chart Λ Ω K) d e j := by
  choose c' o' r using fun n => (o n).cons (a := (s, ⟨_, v n⟩)) x (y n _)
  obtain ⟨j, q⟩ := exists_converges Λ Ω (V := (V' ⊗ V) ⊗ t.obj) fun n => (o' n).keeps
  exact ⟨j, ⟨_, _, o', q⟩, h.left q fun n => (r n).1, fun _ => chart_ext (q.pad k _ (.of_forall fun n => (r n).2 _)),
    fun X Y => On.indep (h.on (S := {s}ᶜ) (fun n X => On.mono ((o n).on X) (by rintro _ ⟨⟨a, m, rfl⟩, -⟩ rfl; exact y n _ m)) _ X)
      (k.on (S := {s}) (fun n X => (single_side K (z n) X).symm ▸ K.on_chart s (v n) X) _ Y) disjoint_compl_left⟩

end

variable (Λ K t) [Sheaves L'] {A : I → L'.Sub Unit} (σ : Sections Ω.constants A)

/-- Predicate for existence used in `Cat.Frames.reg_of_to`, `Cat.Frames.atlas`. -/
def Thin : Prop := ∀ ⦃κ : Type⦄ [Finite κ] (k) ⦃G : L'.Sheaf κ⦄, σ.Dom G →
  ∃ X, Ω.To X (σ.Γ k G) ∧ ∀ n, Neutral (X n) ∧ ∃ l, K.Has l (X n) ∧ ∀ a ∈ l, a.1 ∈ σ.sites → a ∈ (t n).1

variable {K t σ}

/-- Construction for existence used in `Cat.Frames.reg_of_to`. -/
def atlas (thin : Thin K t σ) : Atlas σ (t.chart Λ Ω K) where
  Mem := Framed Ω K σ.sites t
  keeps := fun ⟨_, _, o, h⟩ => h.keeps fun n => (o n).keeps
  const := fun ⟨_, _, o, h⟩ ⟨_, m, e⟩ => e ▸ h.strict (fun n => (o n).keeps) m
  off X := fun ⟨_, _, o, h⟩ => h.on (fun n X => On.mono ((o n).on X) fun _ => And.right) _ X
  base {_ _ V _} s X := fun ⟨_, c, o, h⟩ =>
    h.pad (t.converges Λ Ω K) (.left s) (.of_forall fun n X => (congrArg (c n ·) (push_id (up (V.obj n) X))).trans ((o n).base _ X)) X
  enough v := by
    obtain ⟨W, w, ⟨p⟩⟩ := exists_exact Λ v
    obtain ⟨s, x, y⟩ := exists_fresh _ σ.countable fun n => (t n).1
    exact ⟨_, p, (exists_single Λ Ω K t w x y).imp fun _ => And.left⟩
  joint := by
    rintro V V' _ _ ⟨l, _, o, h⟩ ⟨l', _, o', h'⟩
    obtain ⟨s, x, y⟩ := exists_fresh _ σ.countable fun n => l n ++ l' n
    simp only [List.mem_append, not_or, forall_and] at y
    have v n := (o' n).spec
    obtain ⟨e, -, k⟩ := exists_single Λ Ω K t v x fun n W m => y.1 n W ((o n).subset m)
    exact ⟨e, exists_joint o h v x y.1 k, exists_joint o' h' v x y.2 k⟩
  sections := by
    rintro κ _ V _ G ⟨_, _, o, h⟩ g
    choose X t' z using (thin · g)
    choose z l has sub using z
    choose Q _ c s o' mem e using fun n => (o n).append ((List.range n).flatMap (l · n))
    obtain ⟨d, q⟩ := exists_converges Λ Ω (V := (seq s ⊗ V) ⊗ t.obj) fun n => (o' n).keeps
    refine ⟨seq s, spec_strict Λ s, d, ⟨_, _, o', q⟩, h.left q e _, fun k => q.exists_strict (fun n => (o' n).keeps) (t' k) ?_⟩
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop k)] with n l
    exact ⟨z k n, (o' n).has (has k n) fun a m => mem n a (List.mem_flatMap.2 ⟨k, List.mem_range.2 l, m⟩) (sub k n a m)⟩

theorem reg_of_to (thin : Thin K t σ) (v : ∀ n, Spectator (V.obj n)) {X} {Y : SumSubobject _ κ} {Z} (x : Λ.SumTo (F := V.tame ξ) X Y)
    (z : Ω.To (fun n => K.chart s (v n) (X n)) Z) (r : Ω.constants.regular A Z) : (atlas Λ thin).Reg V Y := by
  obtain ⟨s', a, b⟩ := exists_fresh _ σ.countable fun n => (t n).1
  obtain ⟨d, f, h⟩ := exists_single Λ Ω K t v a b
  have e : d (Pad.right (t.chart Λ Ω K).spec Y) = perm (.swap s s') Z :=
    ((h.to_pad (V := V ⊗ t.obj) (.right (t.chart Λ Ω K).spec) x).congr (X' := fun n => K.chart s' (v n) (X n))
      (.of_forall fun n => single_side K ((t n).2.cons (b n ⟨_, v n⟩)) (X n))).unique (by simpa using Ω.to_perm (.swap s s') z)
  rw [(Atlas.Frame.mk (𝒜 := atlas Λ thin) (.of (𝟙 V)) f).reg, Pad.chart_apply, Pad.beside_right, Pad.of_apply, Λ.strict.map_id, push_id, e]
  exact Constants.regular_perm _ r

end GaussianFoundations.Cat.Frames
