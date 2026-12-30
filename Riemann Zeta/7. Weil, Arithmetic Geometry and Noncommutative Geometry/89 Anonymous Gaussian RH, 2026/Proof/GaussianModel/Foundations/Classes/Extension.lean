-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.NormalForm

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {L L' : Lin} [Ranked L] [Ranked L'] {ι κ : Type} [Finite ι] [Finite κ] {P C : Class L} {X : L.Sub κ}

/-- Structure for extension with fields including `Rel`, `top`, `inf`, `map`. See `Matching.unique`. -/
structure Matching (L L' : Lin) [Ranked L] [Ranked L'] where
  /-- Field of `Matching` used by `Matching.unique`, `Matching.dist_eq`. -/
  Rel : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι → Prop
  top {ι : Type} [Finite ι] : Rel (⊤ : L.Sub ι) ⊤
  inf {ι : Type} [Finite ι] {X Y : L.Sub ι} {X' Y'} : Rel X X' → Rel Y Y' → Rel (X ⊓ Y) (X' ⊓ Y')
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X X'} : Rel X X' → Rel (X.map f) (X'.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X X'} : Rel X X' → Rel (X.comap f) (X'.comap f)
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} {X'} : Rel X X' → rk X' = rk X

namespace Matching
variable (m : Matching L L') {Y : L.Sub κ} {X' Y' : L'.Sub κ}

/-- Construction for extension used in `Matching.exists_pEmb`, `Places.Thin.Values.made`. -/
def dom : Class L :=
  ⟨fun X => ∃ X', m.Rel X X', ⟨_, m.top⟩, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, m.inf h h'⟩, fun ⟨_, h⟩ => ⟨_, m.map _ h⟩, fun ⟨_, h⟩ => ⟨_, m.comap _ h⟩⟩

theorem dist_eq (h : m.Rel X X') (h' : m.Rel Y Y') : dist X' Y' = dist X Y := by
  linarith [rk_inf_eq_dist X Y, rk_inf_eq_dist X' Y', m.rk_eq h, m.rk_eq h', m.rk_eq (m.inf h h')]

theorem unique (h : m.Rel X X') (h' : m.Rel X Y') : X' = Y' := by simpa using m.dist_eq h h'

theorem exists_pEmb (l : P ≤ m.dom) : ∃ φ : PartialRankEmbedding P L', ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {X'}, m.Rel X X' → φ X = X' := by
  have e {ι : Type} [Finite ι] {X : L.Sub ι} {X'} (h : m.Rel X X') : Classical.epsilon (m.Rel X) = X' :=
    m.unique (Classical.epsilon_spec ⟨_, h⟩) h
  exact ⟨PartialRankEmbedding.restrict (P := m.dom) ⟨⟨fun X => Classical.epsilon (m.Rel X), fun ⟨_, h⟩ ⟨_, h'⟩ => by rw [e h, e h', e (m.inf h h')],
    fun f _ ⟨_, h⟩ => by rw [e h, e (m.map f h)], fun f _ ⟨_, h⟩ => by rw [e h, e (m.comap f h)]⟩,
    fun h => m.rk_eq (Classical.epsilon_spec h)⟩ l, e⟩

end Matching

theorem PartialRankEmbedding.exists_closure [Complete L'] (φ : PartialRankEmbedding P L') :
    ∃ ψ : PartialRankEmbedding P.closure L', ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → ψ X = φ X := by
  let m : Matching L L' :=
  { Rel X X' := ∃ Y : ℕ → L.Sub _, (∀ n, P (Y n)) ∧ Tendsto Y atTop (𝓝 X) ∧ Tendsto (fun n => φ (Y n)) atTop (𝓝 X')
    top := ⟨fun _ => ⊤, by simp⟩
    inf := fun ⟨Y, h, s, t⟩ ⟨Y', h', s', t'⟩ =>
      ⟨_, fun n => P.inf (h n) (h' n), s.inf_nhds s', (t.inf_nhds t').congr fun n => (φ.map_inf (h n) (h' n)).symm⟩
    map := fun f _ _ ⟨Y, h, s, t⟩ => ⟨_, fun n => P.map (h n), tendsto_mapSub f s, (tendsto_mapSub f t).congr fun n => (φ.map_map f (h n)).symm⟩
    comap := fun f _ _ ⟨Y, h, s, t⟩ =>
      ⟨_, fun n => P.comap (h n), tendsto_comapSub f s, (tendsto_comapSub f t).congr fun n => (φ.map_comap f (h n)).symm⟩
    rk_eq := fun ⟨Y, h, s, t⟩ =>
      tendsto_nhds_unique (((continuous_rk.tendsto _).comp t).congr fun n => φ.rk_eq (h n)) ((continuous_rk.tendsto _).comp s) }
  refine (m.exists_pEmb fun ι _ X h => ?_).imp fun ψ e _ _ X h => e ⟨fun _ => X, by simpa⟩
  obtain ⟨Y, h, s⟩ := Class.closure_iff_seq.1 h
  refine (cauchySeq_tendsto_of_complete ?_).imp fun _ t => ⟨Y, h, s, t⟩
  simpa only [Metric.cauchySeq_iff, φ.dist_eq (h _) (h _)] using s.cauchySeq

/-- `φ.exists_closure.choose`, as used in `PartialRankEmbedding.closure_apply`, `SameRanks.extend`. -/
def PartialRankEmbedding.closure [Complete L'] (φ : PartialRankEmbedding P L') : PartialRankEmbedding P.closure L' := φ.exists_closure.choose

@[simp] theorem PartialRankEmbedding.closure_apply [Complete L'] (φ : PartialRankEmbedding P L') (h : P X) : φ.closure X = φ X := φ.exists_closure.choose_spec h

variable {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)] {A : ∀ g, L.Sub (σ g)} {A' : ∀ g, L'.Sub (σ g)}

/-- Predicate for extension used in `SameRanks.comp`, `SameRanks.of_pi`. -/
def SameRanks (φ : PartialRankEmbedding C L') (A : ∀ g, L.Sub (σ g)) (A' : ∀ g, L'.Sub (σ g)) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] (g : α → G) (K : L.Sub (Σ a, σ (g a))), C K → rk ((sigma fun a => A' (g a)) ⊓ φ K) = rk ((sigma fun a => A (g a)) ⊓ K)

namespace SameRanks
variable {φ : PartialRankEmbedding C L'}

theorem of_pi {A : G → L.Sub ι} {A' : G → L'.Sub ι} (h : ∀ (n : ℕ) (g : Fin n → G) (K : L.Sub (Fin n × ι)), C K →
    rk ((pi fun k => A' (g k)) ⊓ φ K) = rk ((pi fun k => A (g k)) ⊓ K)) : SameRanks φ A A' := fun α _ g K c => by
  obtain ⟨n, k, e, r⟩ := exists_sigma_eq_pi α ι
  have := h n (fun i => g (k i)) (K.reindex e.symm) (C.reindex c)
  rw [← rk_reindex e, ← rk_reindex e (L := L), reindex_inf, reindex_inf] at this
  simpa [r, c] using this

theorem of_dist {A : G → L.Sub ι} {A' : G → L'.Sub ι} (h : ∀ (n : ℕ) (g : Fin n → G) (K : L.Sub (Fin n × ι)), C K →
    dist (pi fun k => A' (g k)) (φ K) = dist (pi fun k => A (g k)) K) : SameRanks φ A A' := of_pi fun n g K c => by
  have := h n g ⊥ C.bot
  rw [φ.map_bot, dist_bot, dist_bot] at this
  rw [rk_inf_eq_dist, rk_inf_eq_dist, h n g K c, this, φ.rk_eq c]

theorem of_tendsto {T : Type*} {l : Filter T} [l.NeBot] {B : T → ∀ g, L.Sub (σ g)} {B' : T → ∀ g, L'.Sub (σ g)} (h : ∀ t, SameRanks φ (B t) (B' t))
    (s : ∀ g, Tendsto (B · g) l (𝓝 (A g))) (s' : ∀ g, Tendsto (B' · g) l (𝓝 (A' g))) : SameRanks φ A A' := fun _ _ g K c =>
  tendsto_nhds_unique (((continuous_rk.tendsto _).comp ((tendsto_sigma fun a => s' (g a)).inf_nhds tendsto_const_nhds)).congr fun t => h t g K c)
    ((continuous_rk.tendsto _).comp ((tendsto_sigma fun a => s (g a)).inf_nhds tendsto_const_nhds))

theorem of_dense [TopologicalSpace G] {H : Type*} {e : H → G} {A : G → L.Sub ι} {A' : G → L'.Sub ι} (d : DenseRange e) (c : Continuous A)
    (c' : Continuous A') (h : SameRanks φ (fun h => A (e h)) fun h => A' (e h)) : SameRanks φ A A' := fun α _ g K k => by
  refine (DenseRange.piMap fun _ : α => d).induction_on (p := fun g : α → G => rk ((sigma fun a => A' (g a)) ⊓ φ K) = rk ((sigma fun a => A (g a)) ⊓ K))
    g (isClosed_eq (by fun_prop) (by fun_prop)) fun g => h g K k

theorem comp {H : Type*} (h : SameRanks φ A A') (e : H → G) : SameRanks φ (fun h => A (e h)) fun h => A' (e h) := fun _ _ g => h fun a => e (g a)

theorem rk_eval (h : SameRanks φ A A') (e : Expr C σ κ) : rk (e.eval φ.toPHom A') = rk (e.eval (.id C) A) := by
  rw [e.rk_eval, e.rk_eval, h e.g _ (C.map e.const), h e.g _ (C.comap e.const), φ.rk_eq (C.comap e.const)]; rfl

theorem exists_adjoin (h : SameRanks φ A A') :
    ∃ ψ : PartialRankEmbedding (C.adjoin A) L', (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, C X → ψ X = φ X) ∧ ∀ g, ψ (A g) = A' g := by
  let m : Matching L L' :=
  { Rel {ι} _ X X' := ∃ e : Expr C σ ι, e.eval (.id C) A = X ∧ e.eval φ.toPHom A' = X'
    top := (Expr.exists_const σ C.top).imp fun _ h => by simp [h]
    inf := fun ⟨e, a⟩ ⟨e', b⟩ => (e.exists_inf e').imp fun _ h => by simp only [h, a, b, and_self]
    map := fun f _ _ ⟨e, a⟩ => (e.exists_map f).imp fun _ h => by simp only [h, a, and_self]
    comap := fun f _ _ ⟨e, a⟩ => (e.exists_comap f).imp fun _ h => by simp only [h, a, and_self]
    rk_eq := fun ⟨e, a, b⟩ => a ▸ b ▸ h.rk_eval e }
  exact (m.exists_pEmb fun _ _ X x => (Class.adjoin_iff_expr.1 x).elim fun e a => ⟨_, e, a, rfl⟩).imp fun ψ e =>
    ⟨fun c => e ((Expr.exists_const σ c).imp fun _ h => by simp [h]), fun g => e ((Expr.exists_gen C σ g).imp fun _ h => by simp [h])⟩

variable [Complete L'] (h : SameRanks φ A A')

/-- `h.exists_adjoin.choose.closure`, as used in `SameRanks.extend_gen`, `SameRanks.extend_const`. -/
def extend : PartialRankEmbedding (C.span A) L' := h.exists_adjoin.choose.closure

@[simp] theorem extend_const (c : C X) : h.extend X = φ X := (PartialRankEmbedding.closure_apply _ (C.le_adjoin A c)).trans (h.exists_adjoin.choose_spec.1 c)
@[simp] theorem extend_gen (g : G) : h.extend (A g) = A' g := (PartialRankEmbedding.closure_apply _ (C.adjoin_self A g)).trans (h.exists_adjoin.choose_spec.2 g)

end SameRanks

namespace PartialRankEmbedding

theorem sameRanks (φ : PartialRankEmbedding P L') (l : C ≤ P) (h : ∀ g, P (A g)) : SameRanks (φ.restrict l) A fun g => φ (A g) := fun _ _ g K c => by
  have s := P.sigma fun a => h (g a)
  rw [← φ.rk_eq (P.inf s (l c)), φ.map_inf s (l c), φ.map_sigma fun a => h (g a)]; rfl

variable {T : Type*} {l : Filter T}

theorem tendsto_dist_span (φ ψ : T → PartialRankEmbedding (C.span A) L')
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → Tendsto (fun t => dist (φ t X) (ψ t X)) l (𝓝 0))
    (gen : ∀ g, Tendsto (fun t => dist (φ t (A g)) (ψ t (A g))) l (𝓝 0)) (h : C.span A X) : Tendsto (fun t => dist (φ t X) (ψ t X)) l (𝓝 0) := by
  have s := C.adjoin_le_span A
  have key {Y : L.Sub κ} (y : C.adjoin A Y) : Tendsto (fun t => dist (φ t Y) (ψ t Y)) l (𝓝 0) := by
    refine Class.adjoin_induction (p := fun Y => Tendsto (fun t => dist (φ t Y) (ψ t Y)) l (𝓝 0)) y const gen
      (fun X Y x y a b => squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) (add_zero (0 : ℝ) ▸ a.add b))
      (fun f X x => squeeze_zero (fun _ => dist_nonneg) fun t => ?_) fun f X x => squeeze_zero (fun _ => dist_nonneg) fun t => ?_
    · simp only [PHom.map_inf _ (s x) (s y), dist_inf_inf]
    · simp only [PHom.map_map _ f (s x), dist_map_le]
    · simp only [PHom.map_comap _ f (s x), dist_comap_le]
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨Y, y, d⟩ := Class.closure_iff.1 h (ε / 3) (by positivity)
  filter_upwards [(key y).eventually (gt_mem_nhds (by positivity : 0 < ε / 3))] with t e
  rw [Real.dist_0_eq_abs, abs_dist]
  linarith [dist_triangle4 (φ t X) (φ t Y) (ψ t Y) (ψ t X), (φ t).dist_eq h (s y), (ψ t).dist_eq (s y) h, dist_comm X Y]

theorem ext_span (φ ψ : PartialRankEmbedding (C.span A) L') (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → φ X = ψ X) (gen : ∀ g, φ (A g) = ψ (A g))
    (h : C.span A X) : φ X = ψ X := by
  simpa using tendsto_dist_span (l := atTop) (fun _ : ℕ => φ) (fun _ => ψ) (fun X c => by simp [const X c]) (by simp [gen]) h

theorem ext_closure (φ ψ : PartialRankEmbedding P.closure L') (e : ∀ X : L.Sub κ, P X → φ X = ψ X) (h : P.closure X) : φ X = ψ X :=
  Set.EqOn.of_subset_closure (s := {X | P X}) e φ.continuousOn ψ.continuousOn subset_closure le_rfl h

theorem tendsto_span (φ : T → PartialRankEmbedding (C.span A) L') (ψ : PartialRankEmbedding (C.span A) L')
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → Tendsto (fun t => φ t X) l (𝓝 (ψ X)))
    (gen : ∀ g, Tendsto (fun t => φ t (A g)) l (𝓝 (ψ (A g)))) (h : C.span A X) : Tendsto (fun t => φ t X) l (𝓝 (ψ X)) :=
  tendsto_iff_dist_tendsto_zero.2 <| tendsto_dist_span φ (fun _ => ψ) (fun X c => tendsto_iff_dist_tendsto_zero.1 (const X c))
    (fun g => tendsto_iff_dist_tendsto_zero.1 (gen g)) h

theorem continuous_span [TopologicalSpace T] (φ : T → PartialRankEmbedding (C.span A) L')
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → Continuous fun t => φ t X) (gen : ∀ g, Continuous fun t => φ t (A g))
    (h : C.span A X) : Continuous fun t => φ t X :=
  continuous_iff_continuousAt.2 fun t => tendsto_span φ (φ t) (fun X c => (const X c).tendsto t) (fun g => (gen g).tendsto t) h

theorem uniformContinuous_span [UniformSpace T] (φ : T → PartialRankEmbedding (C.span A) L')
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → UniformContinuous fun t => φ t X) (gen : ∀ g, UniformContinuous fun t => φ t (A g))
    (h : C.span A X) : UniformContinuous fun t => φ t X := by
  simp only [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero] at *
  exact tendsto_dist_span (fun p : T × T => φ p.1) (fun p => φ p.2) const gen h

theorem mem_of_span (φ : PartialRankEmbedding (C.span A) L') {P' : Class L'} (c : P'.Closed) (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → P' (φ X))
    (gen : ∀ g, P' (φ (A g))) (h : C.span A X) : P' (φ X) :=
  ((φ.closed_preimage (C.closed_span A) c).span_le.2 ⟨fun _ _ X x => ⟨C.le_span A x, const X x⟩, fun g => ⟨C.span_self A g, gen g⟩⟩ h).2

theorem range_span [Complete L] (φ : PartialRankEmbedding (C.span A) L') : φ.range = (φ.restrict (C.le_span A)).range.span fun g => φ (A g) := by
  refine le_antisymm ?_ ((φ.closed_range (C.closed_span A)).span_le.2
    ⟨fun _ _ _ ⟨X, x, e⟩ => ⟨X, C.le_span A x, e⟩, fun g => φ.range_self (C.span_self A g)⟩)
  rintro _ _ _ ⟨X, x, rfl⟩
  exact φ.mem_of_span (Class.closed_span _ _) (fun X x => Class.le_span _ _ ⟨X, x, rfl⟩) (Class.span_self _ fun g => φ (A g)) x

end PartialRankEmbedding

namespace SameRanks
variable [Complete L'] {φ : PartialRankEmbedding C L'} {T : Type*} {B : T → ∀ g, L'.Sub (σ g)} (h : ∀ t, SameRanks φ A (B t))

theorem continuous_extend [TopologicalSpace T] (c : ∀ g, Continuous (B · g)) (x : C.span A X) : Continuous fun t => (h t).extend X :=
  PartialRankEmbedding.continuous_span _ (fun X x => by simp [x, continuous_const]) (by simpa using c) x

theorem uniformContinuous_extend [UniformSpace T] (c : ∀ g, UniformContinuous (B · g)) (x : C.span A X) :
    UniformContinuous fun t => (h t).extend X :=
  PartialRankEmbedding.uniformContinuous_span _ (fun X x => by simp [x, uniformContinuous_const]) (by simpa using c) x

end SameRanks
end GaussianFoundations
