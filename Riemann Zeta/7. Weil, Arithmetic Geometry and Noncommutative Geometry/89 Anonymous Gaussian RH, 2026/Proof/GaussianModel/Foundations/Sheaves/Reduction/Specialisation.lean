-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.LinearRelations

noncomputable section
namespace GaussianFoundations.Reduction
open Lin.Sub
variable {L L' : Lin} [Ranked L] [Ranked L'] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {φ : Spec L L'} {f : Mat ι κ} {N X X' : L.Sub ι}
  {Y : L.Sub κ} {R : L.Sub (ι ⊕ κ)}

/-- `rk (X.map f) ≤ rk ((φ X).map f)`, as used in `Reduction.keeps_iff`, `Reduction.Keeps.of_le`. -/
def Keeps (φ : Spec L L') (f : Mat ι κ) (X : L.Sub ι) : Prop := rk (X.map f) ≤ rk ((φ X).map f)

theorem inf_comap_le (φ : Spec L L') : φ (X ⊓ Y.comap f) ≤ φ X ⊓ (φ Y).comap f := le_inf (φ.mono inf_le_left) (φ.le_comap inf_le_right)

theorem rk_inf_comap (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : rk (X ⊓ Y.comap f) = rk X - exc (X.map f) Y := by
  have := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

theorem keeps_iff : Keeps φ f X ↔ rk (φ X ⊓ ker f) ≤ rk (X ⊓ ker f) := by
  have := rk_exact f X; have := rk_exact f (φ X); have := φ.rk_eq X
  unfold Keeps; constructor <;> intro <;> linarith

namespace Keeps

theorem map_eq (h : Keeps φ f X) : φ (X.map f) = (φ X).map f := (eq_of_le_of_rk_le (φ.map_le ..) (by rwa [φ.rk_eq])).symm

theorem inf_comap (h : Keeps φ f X) (l : Y ≤ X.map f) : φ (X ⊓ Y.comap f) = φ X ⊓ (φ Y).comap f := by
  refine eq_of_le_of_rk_le (inf_comap_le φ) ?_
  rw [φ.rk_eq, rk_inf_comap, rk_inf_comap, ← h.map_eq, excess_of_ge₂ l, excess_of_ge₂ (φ.mono l)]; simp

theorem inf_ker (h : Keeps φ f X) : φ (X ⊓ ker f) = φ X ⊓ ker f := by simpa using h.inf_comap bot_le

theorem of_le (h : Keeps φ f N) (k : N ⊓ ker f ≤ X) (l : X ≤ N) : Keeps φ f X := by
  refine keeps_iff.2 ((rk_mono (inf_le_inf_right _ (φ.mono l))).trans ?_)
  rw [← h.inf_ker, φ.rk_eq]; exact rk_mono (le_inf k inf_le_right)

theorem relImage_le (h : Keeps φ .fst R) (l : X ≤ R.map .fst) : (φ R).relImage (φ X) ≤ φ (R.relImage X) := by
  rw [relImage, relImage, inf_comm _ R, inf_comm, ← h.inf_comap l]; exact φ.map_le ..

theorem relImage (h : Keeps φ .fst R) (h' : Keeps φ .snd R) (k : R.comap .inl ≤ X) (l : X ≤ R.map .fst) :
    φ (R.relImage X) = (φ R).relImage (φ X) := by
  rw [Lin.Sub.relImage, Lin.Sub.relImage, inf_comm, inf_comm _ (φ R), ← h.inf_comap l]
  refine (h'.of_le (X := R ⊓ X.comap .fst) (fun x m => ⟨m.1, k ?_⟩) inf_le_left).map_eq
  have e : (fun k => x (.inr k)) = 0 := by simpa using m.2
  simpa [e, Lin.Sub.Rel] using mem_iff_rel.1 m.1

theorem comap_inl (h : Keeps φ .snd R) : φ (R.comap .inl) = (φ R).comap .inl :=
  eq_of_le_of_rk_le (φ.comap_le ..) (by unfold Keeps at h; linarith [rk_map_snd_add R, rk_map_snd_add (φ R), φ.rk_eq R, φ.rk_eq (R.comap .inl)])

end Keeps

theorem dist_relImage_eq (h : X ∈ Set.Icc (R.comap .inl) (R.map .fst)) (h' : X' ∈ Set.Icc (R.comap .inl) (R.map .fst)) :
    dist (R.relImage X) (R.relImage X') = dist X X' := by
  have e {X} (h : X ∈ Set.Icc (R.comap .inl) (R.map .fst)) : R.relPreimage (R.relImage X) = X := by
    ext x; simp only [mem_relPreimage, mem_relImage]
    refine ⟨fun ⟨y, ⟨z, m, r⟩, r'⟩ => ?_, fun m => (mem_map_fst.1 (h.2 m)).imp fun y r => ⟨⟨x, m, r⟩, r⟩⟩
    simpa using add_mem (@h.1 (x - z) (by simpa [Lin.Sub.Rel] using r'.sub r)) m
  exact le_antisymm (by simpa using dist_relImage R R X X') (by simpa [e h, e h'] using dist_relPreimage R R (R.relImage X) (R.relImage X'))

theorem Keeps.dist_relImage (k : Keeps φ .fst R) (k' : Keeps φ .snd R) (h : X ∈ Set.Icc (R.comap .inl) (R.map .fst))
    (h' : X' ∈ Set.Icc (R.comap .inl) (R.map .fst)) : dist (φ (R.relImage X)) (φ (R.relImage X')) = dist (φ X) (φ X') := by
  rw [k.relImage k' h.1 h.2, k.relImage k' h'.1 h'.2, dist_relImage_eq] <;> rw [← k'.comap_inl, ← k.map_eq]
  exacts [h.imp φ.mono φ.mono, h'.imp φ.mono φ.mono]

/-- Predicate for specialisation used in `Reduction.Reduces.id`, `Reduction.Reduces.mat`. -/
def Reduces (φ : Spec L L') (u : (ι → L.M) → κ → L.M) (u' : (ι → L'.M) → κ → L'.M) : Prop :=
  ∃ R : L.Sub (ι ⊕ κ), (∀ x y, R.Rel x y ↔ u x = y) ∧ ∀ x y, (φ R).Rel x y ↔ u' x = y

variable {u v : (ι → L.M) → κ → L.M} {u' v' : (ι → L'.M) → κ → L'.M}

omit [Ranked L] in
theorem graph_map_fst (h : ∀ x y, R.Rel x y ↔ u x = y) : R.map .fst = ⊤ := top_unique fun _ _ => mem_map_fst.2 ⟨_, (h ..).2 rfl⟩

theorem rk_graph (h : ∀ x y, R.Rel x y ↔ u x = y) : rk R = Nat.card ι := by
  have : R.comap .inr = ⊥ := bot_unique fun y m => ((h 0 y).1 (by simpa [Lin.Sub.Rel] using m)).symm.trans ((h 0 0).1 .zero)
  simp [← rk_map_fst_add R, graph_map_fst h, this]

theorem Keeps.reduces (k : Keeps φ .fst R) (h : ∀ x y, R.Rel x y ↔ u x = y) : ∃ u' : (ι → L'.M) →+ κ → L'.M, Reduces φ u u' := by
  have t : (φ R).map .fst = ⊤ := by simp [← k.map_eq, graph_map_fst h]
  have b : (φ R).comap .inr = ⊥ := by simpa [t, rk_graph h] using rk_map_fst_add (φ R)
  choose u' r using fun x => mem_map_fst.1 (t.ge (mem_top (x := x)))
  have e {x y} (r' : (φ R).Rel x y) : u' x = y := sub_eq_zero.1 (b.le (by simpa [Lin.Sub.Rel] using (r x).sub r'))
  exact ⟨.mk' u' fun x y => e ((r x).add (r y)), R, h, fun x y => ⟨e, fun e => e ▸ r x⟩⟩

namespace Reduces

theorem of_rel (h : ∀ x y, R.Rel x y ↔ u x = y) (h' : ∀ x, (φ R).Rel x (u' x)) : Reduces φ u u' := by
  have t : (φ R).map .fst = ⊤ := top_unique fun x _ => mem_map_fst.2 ⟨_, h' x⟩
  obtain ⟨v, S, s, s'⟩ := Keeps.reduces (φ := φ) (by simp [Keeps, t, graph_map_fst h]) h
  obtain rfl : S = R := rel_ext (by simp [s, h])
  exact ⟨S, s, fun x y => by rw [s', (s' ..).1 (h' x)]⟩

theorem rel_iff (r : Reduces φ u u') (h : ∀ x y, R.Rel x y ↔ u x = y) (x y) : (φ R).Rel x y ↔ u' x = y := by
  obtain ⟨S, s, s'⟩ := r
  rw [← s', show S = R from rel_ext (by simp [s, h])]

theorem unique (r : Reduces φ u u') (r' : Reduces φ u v') : u' = v' :=
  let ⟨_, s, s'⟩ := r'; funext fun _ => (r.rel_iff s ..).1 ((s' ..).2 rfl)

theorem keeps (r : Reduces φ u u') (h : ∀ x y, R.Rel x y ↔ u x = y) : Keeps φ .fst R := by
  simp [Keeps, graph_map_fst h, graph_map_fst (r.rel_iff h)]

theorem mapsTo (r : Reduces φ u u') (h : ∀ x ∈ X, u x ∈ Y) : ∀ x ∈ φ X, u' x ∈ φ Y := fun x m => by
  have ⟨R, s, s'⟩ := r
  refine φ.mono (X := R.relImage X) (fun y m => ?_) ((r.keeps s).relImage_le (by simp [graph_map_fst s]) (mem_relImage.2 ⟨x, m, (s' ..).2 rfl⟩))
  obtain ⟨x, m, e⟩ := mem_relImage.1 m
  exact (s ..).1 e ▸ h x m

theorem mat (f : Mat ι κ) : Reduces φ f.app f.app :=
  of_rel (R := relOfMat f) (by simp) fun x => by
    simpa [Lin.Sub.Rel] using φ.le_comap (f := .pair (1 : Mat ι ι) f) (X := ⊤) (Y := relOfMat f) (fun x _ => by simp [relOfMat])
      (show x ∈ φ ⊤ by simp)

theorem comp {w : (κ → L.M) → μ → L.M} {w'} (s : Reduces φ w w') (r : Reduces φ u u') : Reduces φ (fun x => w (u x)) fun x => w' (u' x) := by
  have ⟨R, a, a'⟩ := r
  have ⟨S, b, b'⟩ := s
  have t {L : Lin} {R : L.Sub (ι ⊕ κ)} {S : L.Sub (κ ⊕ μ)} {w : (κ → L.M) → μ → L.M} (b : ∀ x y, S.Rel x y ↔ w x = y) :
      (R.prod S).map (Mat.fst.comp .snd - Mat.snd.comp .fst) = ⊤ :=
    top_unique fun y _ => ⟨Sum.elim 0 (Sum.elim y (w y)), by simpa [Lin.Sub.Rel] using (b y _).2 rfl, by ext; simp⟩
  have k : Keeps φ (Mat.fst.comp .snd - Mat.snd.comp .fst) (R.prod S) := by simp [Keeps, t b, t b']
  refine of_rel (R := S.relComp R) (by simp [a, b]) fun x => ?_
  have := φ.le_comap (f := .prod .fst .snd) (X := R.prod S ⊓ ker (Mat.fst.comp .snd - Mat.snd.comp .fst)) (Y := S.relComp R) fun z m => by
    have e : (fun k => z (.inr (.inl k))) = fun k => z (.inl (.inr k)) := by simpa [sub_eq_zero] using m.2
    rw [mem_comap, Mat.prod_app, Mat.pull_app, Mat.pull_app]
    exact rel_relComp.2 ⟨_, mem_iff_rel.1 (mem_prod.1 m.1).1, e ▸ mem_iff_rel.1 (mem_prod.1 m.1).2⟩
  rw [k.inf_ker] at this
  simpa [Lin.Sub.Rel] using @this (Sum.elim (Sum.elim x (u' x)) (Sum.elim (u' x) (w' (u' x)))) (by simpa using ⟨(a' ..).2 rfl, (b' ..).2 rfl⟩)

theorem prod {ν : Type} [Finite ν] {w : (μ → L.M) → ν → L.M} {w'} (r : Reduces φ u u') (s : Reduces φ w w') :
    Reduces φ (fun x => Sum.elim (u fun i => x (.inl i)) (w fun i => x (Sum.inr i)))
      fun x => Sum.elim (u' fun i => x (.inl i)) (w' fun i => x (.inr i)) := by
  obtain ⟨⟨R, a, a'⟩, S, b, b'⟩ := And.intro r s
  have e {L : Lin} (R : L.Sub (ι ⊕ κ)) (S : L.Sub (μ ⊕ ν)) : R.relProd S = (R.prod S).reindex (.sumSumSumComm ..) := by
    refine rel_ext fun x y => rel_relProd.trans (Iff.symm ?_)
    rw [Lin.Sub.Rel, mem_reindex, mem_prod, mem_iff_rel, mem_iff_rel]; rfl
  refine ⟨R.relProd S, by simp [a, b, funext_iff], ?_⟩
  rw [e, Lax.map_reindex, Lax.map_prod, ← e]; simp [a', b', funext_iff]

theorem pair {w : (ι → L.M) → μ → L.M} {w'} (r : Reduces φ u u') (s : Reduces φ w w') :
    Reduces φ (fun x => Sum.elim (u x) (w x)) fun x => Sum.elim (u' x) (w' x) := by simpa using (r.prod s).comp (mat (.pair (1 : Mat ι ι) (1 : Mat ι ι)))

theorem add (r : Reduces φ u u') (s : Reduces φ v v') : Reduces φ (fun x => u x + v x) fun x => u' x + v' x := by
  simpa using (mat (.fst + .snd)).comp (r.pair s)

theorem sub (r : Reduces φ u u') (s : Reduces φ v v') : Reduces φ (fun x => u x - v x) fun x => u' x - v' x := by
  simpa using (mat (.fst - .snd)).comp (r.pair s)

theorem zero : Reduces φ (fun (_ : ι → _) => (0 : κ → _)) fun _ => 0 := by simpa using (mat (φ := φ) (0 : Mat ι κ)).comp (mat 1)
theorem id : Reduces φ (fun x : ι → _ => x) fun x => x := by simpa using (mat (φ := φ) (1 : Mat ι ι)).comp (mat (1 : Mat ι ι))

theorem sum {β : Type*} {s : Finset β} {u : β → (ι → L.M) → κ → L.M} {u' : β → _} (r : ∀ a ∈ s, Reduces φ (u a) (u' a)) :
    Reduces φ (fun x => ∑ a ∈ s, u a x) fun x => ∑ a ∈ s, u' a x := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons a s _ ih => simpa using (r a (by simp)).add (ih fun b m => r b (by simp [m]))

theorem blocks {ι κ : Type} [Fintype ι] [Fintype κ] {u : κ → ι → L.M → L.M} {u' : κ → ι → L'.M → L'.M}
    (r : ∀ k i, Reduces φ (fun x (_ : Unit) => u k i (x ())) fun x _ => u' k i (x ())) :
    Reduces φ (fun x k => ∑ i, u k i (x i)) fun x k => ∑ i, u' k i (x i) := by
  classical
  convert sum (s := .univ) fun k _ => sum (s := .univ) fun i _ =>
    (mat (.of fun x l => if l = k then x () else 0)).comp ((r k i).comp (mat (.pull fun _ => i))) <;> simp

end Reduces

open Classical in
/-- Construction for specialisation used in `Reduction.Reduces.act_eq`, `Reduction.Reduces.to_act`. -/
def act (φ : Spec L L') (u : (ι → L.M) → κ → L.M) : (ι → L'.M) →+ κ → L'.M :=
  if h : ∃ u' : (ι → L'.M) →+ κ → L'.M, Reduces φ u u' then h.choose else 0

theorem Reduces.act_eq (r : Reduces φ u u') : act φ u = u' := by
  have ⟨_, s, _⟩ := r
  have h := (r.keeps s).reduces s
  rw [act, dite_eq_left h]; exact h.choose_spec.unique r

theorem Reduces.to_act (r : Reduces φ u u') : Reduces φ u (act φ u) := r.act_eq ▸ r

end GaussianFoundations.Reduction
