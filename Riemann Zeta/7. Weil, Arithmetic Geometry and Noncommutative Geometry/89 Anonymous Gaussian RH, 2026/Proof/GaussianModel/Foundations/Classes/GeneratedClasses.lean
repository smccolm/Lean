-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.LinearAlgebra.Homomorphisms

noncomputable section
namespace GaussianFoundations.Class
open Lin.Sub Filter Topology
variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {P Q C : Class L} {X : L.Sub ι} {I : Sort*}

@[ext] theorem ext (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), P X ↔ Q X) : P = Q := by
  cases P; cases Q; congr; ext; exact h ..

theorem le_def : P ≤ Q ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → Q X := .rfl

instance : PartialOrder (Class L) where
  le_antisymm _ _ h h' := ext fun _ _ _ => ⟨fun x => h x, fun x => h' x⟩

instance : InfSet (Class L) where
  sInf S := ⟨fun X => ∀ P ∈ S, P X, fun P _ => P.top, fun h h' P m => P.inf (h P m) (h' P m), fun h P m => P.map (h P m),
    fun h P m => P.comap (h P m)⟩

instance instCompleteLattice : CompleteLattice (Class L) where
  __ := completeLatticeOfInf (Class L) fun _ => ⟨fun P m _ _ _ h => h P m, fun _ h _ _ _ x _ m => h m x⟩
  inf P Q := ⟨fun X => P X ∧ Q X, ⟨P.top, Q.top⟩, fun h h' => ⟨P.inf h.1 h'.1, Q.inf h.2 h'.2⟩, fun h => ⟨P.map h.1, Q.map h.2⟩,
    fun h => ⟨P.comap h.1, Q.comap h.2⟩⟩
  inf_le_left _ _ _ _ _ h := h.1
  inf_le_right _ _ _ _ _ h := h.2
  le_inf _ _ _ h h' _ _ _ x := ⟨h x, h' x⟩
  top := ⟨fun _ => True, trivial, fun _ => id, id, id⟩
  le_top _ _ _ _ _ := trivial

@[simp] theorem top_apply : (⊤ : Class L) X := trivial
@[simp] theorem inf_apply : (P ⊓ Q) X ↔ P X ∧ Q X := .rfl
@[simp] theorem sInf_apply {S : Set (Class L)} : (sInf S) X ↔ ∀ P ∈ S, P X := .rfl
@[simp] theorem iInf_apply {P : I → Class L} : (⨅ i, P i) X ↔ ∀ i, P i X := by simp [iInf]

theorem iSup_apply [Nonempty I] {P : I → Class L} (d : Directed (· ≤ ·) P) : (⨆ i, P i) X ↔ ∃ i, P i X := by
  let U : Class L := ⟨fun X => ∃ i, P i X, by simp,
    fun ⟨i, h⟩ ⟨j, h'⟩ => (d i j).imp fun k l => (P k).inf (l.1 h) (l.2 h'), .imp fun i => (P i).map, .imp fun i => (P i).comap⟩
  exact ⟨fun h => iSup_le (a := U) (fun i _ _ _ h => ⟨i, h⟩) h, fun ⟨i, h⟩ => le_iSup P i h⟩

/-- Construction for generated classes used in `Class.preimage_apply`, `Class.Closed.preimage`. -/
def preimage (φ : Hom L' L) (P : Class L) : Class L' :=
  ⟨fun X => P (φ X), by simp, fun h h' => by simpa using P.inf h h', fun h => by simpa using P.map h, fun h => by simpa using P.comap h⟩

/-- Construction for generated classes used in `Class.image_apply`, `Class.Closed.image`. -/
def image (φ : Hom L L') (P : Class L) : Class L' where
  Mem Y := ∃ X, P X ∧ φ X = Y
  top := ⟨⊤, by simp⟩
  inf := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => ⟨_, P.inf h h', by simp [e, e']⟩
  map {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, P.map (f := f) h, by simp [e]⟩
  comap {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, P.comap (f := f) h, by simp [e]⟩

/-- Construction for generated classes used in `Class.equalizer_apply`, `Class.closed_equalizer`. -/
def equalizer (φ ψ : Hom L L') : Class L :=
  ⟨fun X => φ X = ψ X, by simp, fun h h' => by simp [h, h'], fun h => by simp [h], fun h => by simp [h]⟩

@[simp] theorem preimage_apply {φ : Hom L' L} {X : L'.Sub ι} : P.preimage φ X ↔ P (φ X) := .rfl
@[simp] theorem image_apply {φ : Hom L L'} {Y : L'.Sub ι} : P.image φ Y ↔ ∃ X, P X ∧ φ X = Y := .rfl
@[simp] theorem equalizer_apply {φ ψ : Hom L L'} : equalizer φ ψ X ↔ φ X = ψ X := .rfl

variable {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)] {A : ∀ g, L.Sub (σ g)}

/-- `sInf {P | ∀ g, P (A g)}`, as used in `Class.gen_le`, `Class.gen_self`. -/
def gen (A : ∀ g, L.Sub (σ g)) : Class L := sInf {P | ∀ g, P (A g)}

/-- `C ⊔ gen A`, as used in `Class.adjoin_le`, `Class.le_adjoin`. -/
def adjoin (C : Class L) (A : ∀ g, L.Sub (σ g)) : Class L := C ⊔ gen A

@[simp] theorem gen_self (A : ∀ g, L.Sub (σ g)) (g : G) : gen A (A g) := fun _ h => h g
theorem gen_le : gen A ≤ P ↔ ∀ g, P (A g) := ⟨fun h g => h (gen_self A g), fun h => sInf_le h⟩
theorem adjoin_le : C.adjoin A ≤ P ↔ C ≤ P ∧ ∀ g, P (A g) := by rw [adjoin, sup_le_iff, gen_le]
theorem le_adjoin (C : Class L) (A : ∀ g, L.Sub (σ g)) : C ≤ C.adjoin A := le_sup_left
@[simp] theorem adjoin_self (C : Class L) (A : ∀ g, L.Sub (σ g)) (g : G) : C.adjoin A (A g) := (adjoin_le.1 le_rfl).2 g
@[simp] theorem bot_adjoin : (⊥ : Class L).adjoin A = gen A := bot_sup_eq _
@[gcongr] theorem adjoin_mono (h : P ≤ Q) : P.adjoin A ≤ Q.adjoin A := sup_le_sup_right h _

section induction
variable {p : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop}

/-- Construction for generated classes used in `PHom.preimage`, `PHom.equalizer`. -/
def sep (P : Class L) (p : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop) (top : ∀ {ι : Type} [Finite ι], p (⊤ : L.Sub ι))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), P X → P Y → p X → p Y → p (X ⊓ Y))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), P X → p X → p (X.map f))
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), P X → p X → p (X.comap f)) : Class L :=
  ⟨fun X => P X ∧ p X, ⟨P.top, top⟩, fun h h' => ⟨P.inf h.1 h'.1, inf _ _ h.1 h'.1 h.2 h'.2⟩, fun h => ⟨P.map h.1, map _ _ h.1 h.2⟩,
    fun h => ⟨P.comap h.1, comap _ _ h.1 h.2⟩⟩

theorem adjoin_induction (h : C.adjoin A X) (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → p X) (gen : ∀ g, p (A g))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), C.adjoin A X → C.adjoin A Y → p X → p Y → p (X ⊓ Y))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), C.adjoin A X → p X → p (X.map f))
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), C.adjoin A X → p X → p (X.comap f)) : p X :=
  ((adjoin_le (P := (C.adjoin A).sep p (const _ C.top) inf map comap)).2
    ⟨fun _ _ _ h => ⟨C.le_adjoin A h, const _ h⟩, fun g => ⟨C.adjoin_self A g, gen g⟩⟩ h).2

theorem gen_induction (h : gen A X) (top : ∀ {ι : Type} [Finite ι], p (⊤ : L.Sub ι)) (self : ∀ g, p (A g))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), gen A X → gen A Y → p X → p Y → p (X ⊓ Y))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), gen A X → p X → p (X.map f))
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), gen A X → p X → p (X.comap f)) : p X :=
  ((gen_le (P := (gen A).sep p top inf map comap)).2 (fun g => ⟨gen_self A g, self g⟩) h).2

end induction

theorem exists_finset {P : G → Class L} (h : (⨆ g, P g) X) : ∃ s : Finset G, (⨆ g ∈ s, P g) X := by
  classical
  have m : Monotone fun s : Finset G => ⨆ g ∈ s, P g := fun s t h => biSup_mono fun _ m => h m
  rwa [iSup_eq_iSup_finset, iSup_apply m.directed_le] at h

theorem adjoin_finset (h : C.adjoin A X) : ∃ s : Finset G, C.adjoin (fun g : s => A g) X := by
  classical
  let P (s : Finset G) := C.adjoin fun g : s => A g
  have m : Monotone P := fun s t h => adjoin_le.2 ⟨le_adjoin .., fun g => C.adjoin_self (fun g : t => A g) ⟨g, h g.2⟩⟩
  refine (iSup_apply m.directed_le).1 ((adjoin_le (C := C) (A := A) (P := ⨆ s, P s)).2 ⟨le_iSup_of_le ∅ (le_adjoin _ _), fun g => le_iSup P {g} ?_⟩ h)
  exact C.adjoin_self (fun g' : ({g} : Finset G) => A g') ⟨g, by simp⟩

variable [Ranked L]

/-- Construction for generated classes used in `Class.le_closure`, `Class.closure_iff`. -/
def closure (P : Class L) : Class L where
  Mem X := X ∈ _root_.closure {Y | P Y}
  top := subset_closure P.top
  inf h h' := map_mem_closure₂ continuous_inf h h' fun _ h _ h' => P.inf h h'
  map h := map_mem_closure (continuous_map _) h fun _ => P.map
  comap h := map_mem_closure (continuous_comap _) h fun _ => P.comap

theorem closure_apply : P.closure X ↔ X ∈ _root_.closure {Y | P Y} := .rfl
theorem closure_iff : P.closure X ↔ ∀ ε > 0, ∃ Y, P Y ∧ dist X Y < ε := Metric.mem_closure_iff
theorem closure_iff_seq : P.closure X ↔ ∃ Y : ℕ → L.Sub ι, (∀ n, P (Y n)) ∧ Tendsto Y atTop (𝓝 X) := mem_closure_iff_seq_limit
theorem le_closure (P : Class L) : P ≤ P.closure := fun _ _ _ h => subset_closure h
theorem closed_closure (P : Class L) : P.closure.Closed := fun _ _ => isClosed_closure
theorem Closed.closure_le (c : Q.Closed) : P.closure ≤ Q ↔ P ≤ Q :=
  ⟨P.le_closure.trans, fun h _ _ _ x => closure_minimal (t := {X | Q X}) (fun _ x => h x) (c _) x⟩
theorem Closed.closure_eq (c : P.Closed) : P.closure = P := (c.closure_le.2 le_rfl).antisymm P.le_closure
@[simp] theorem closure_closure : P.closure.closure = P.closure := P.closed_closure.closure_eq
@[gcongr] theorem closure_mono (h : P ≤ Q) : P.closure ≤ Q.closure := Q.closed_closure.closure_le.2 (h.trans Q.le_closure)

theorem closed_top : (⊤ : Class L).Closed := fun _ _ => isClosed_univ
theorem Closed.inf (c : P.Closed) (c' : Q.Closed) : (P ⊓ Q).Closed := fun ι _ => (c ι).inter (c' ι)
theorem closed_iInf {P : I → Class L} (c : ∀ i, (P i).Closed) : (⨅ i, P i).Closed := fun ι _ => by
  convert isClosed_iInter fun i => c i ι; ext; simp
theorem Closed.of_tendsto (c : P.Closed) {T : Type*} {l : Filter T} [l.NeBot] {Y : T → L.Sub ι} (t : Tendsto Y l (𝓝 X))
    (h : ∀ᶠ n in l, P (Y n)) : P X := (c ι).mem_of_tendsto t h
theorem Closed.of_dist (c : P.Closed) (h : ∀ ε > 0, ∃ Y, P Y ∧ dist X Y < ε) : P X := c.closure_eq ▸ closure_iff.2 h
theorem Closed.preimage [Ranked L'] (c : P.Closed) (φ : Emb L' L) : (P.preimage φ.toHom).Closed := fun ι _ => (c ι).preimage φ.continuous
theorem Closed.image [Ranked L'] [Complete L] (c : P.Closed) (φ : Emb L L') : (P.image φ.toHom).Closed := fun ι _ =>
  φ.isometry.isClosedEmbedding.isClosedMap _ (c ι)
theorem closed_equalizer [Ranked L'] (φ ψ : Emb L L') : (equalizer φ.toHom ψ.toHom).Closed := fun _ _ => isClosed_eq φ.continuous ψ.continuous

theorem closure_induction {p : L.Sub ι → Prop} (h : P.closure X) (closed : IsClosed {X | p X}) (mem : ∀ X, P X → p X) : p X :=
  closure_minimal (t := {X | p X}) mem closed h

/-- `(C.adjoin A).closure`, as used in `Class.le_span`, `Class.span_self`. -/
def span (C : Class L) (A : ∀ g, L.Sub (σ g)) : Class L := (C.adjoin A).closure

theorem closed_span (C : Class L) (A : ∀ g, L.Sub (σ g)) : (C.span A).Closed := closed_closure _
theorem adjoin_le_span (C : Class L) (A : ∀ g, L.Sub (σ g)) : C.adjoin A ≤ C.span A := le_closure _
theorem le_span (C : Class L) (A : ∀ g, L.Sub (σ g)) : C ≤ C.span A := (C.le_adjoin A).trans (le_closure _)
@[simp] theorem span_self (C : Class L) (A : ∀ g, L.Sub (σ g)) (g : G) : C.span A (A g) := le_closure _ (C.adjoin_self A g)
theorem Closed.span_le (c : P.Closed) : C.span A ≤ P ↔ C ≤ P ∧ ∀ g, P (A g) := c.closure_le.trans adjoin_le
@[gcongr] theorem span_mono (h : P ≤ Q) : P.span A ≤ Q.span A := closure_mono (adjoin_mono h)

theorem span_le_span {H : Type*} {τ : H → Type} [∀ h, Finite (τ h)] {B : ∀ h, L.Sub (τ h)} (h : ∀ g, C.span B (A g)) : C.span A ≤ C.span B :=
  (C.closed_span B).span_le.2 ⟨C.le_span B, h⟩
theorem span_comp_le {H : Type*} (e : H → G) : (C.span fun h => A (e h)) ≤ C.span A := span_le_span fun _ => C.span_self A _
theorem span_comp {H : Type*} {e : H → G} (s : e.Surjective) : (C.span fun h => A (e h)) = C.span A :=
  (span_comp_le e).antisymm (span_le_span (s.forall.2 (C.span_self fun h => A (e h))))

theorem exists_countable {P : G → Class L} (h : (⨆ g, P g).closure X) : ∃ S : Set G, S.Countable ∧ (⨆ g ∈ S, P g).closure X := by
  obtain ⟨Y, h, t⟩ := closure_iff_seq.1 h
  choose s h using fun n => exists_finset (h n)
  refine ⟨⋃ n, s n, Set.countable_iUnion fun n => (s n).countable_toSet, closure_iff_seq.2 ⟨Y, fun n => ?_, t⟩⟩
  exact biSup_mono (f := P) (fun g m => Set.mem_iUnion_of_mem n m) (h n)

theorem span_countable (h : C.span A X) : ∃ S : Set G, S.Countable ∧ C.span (fun g : S => A g) X := by
  obtain ⟨Y, h, t⟩ := closure_iff_seq.1 h
  choose s h using fun n => adjoin_finset (h n)
  refine ⟨⋃ n, s n, Set.countable_iUnion fun n => (s n).countable_toSet, (closed_span _ _).of_tendsto t (.of_forall fun n => ?_)⟩
  exact span_comp_le (A := fun g : ⋃ n, (s n : Set G) => A g) (fun g : s n => ⟨g, Set.mem_iUnion_of_mem n g.2⟩) (le_closure _ (h n))

end GaussianFoundations.Class
