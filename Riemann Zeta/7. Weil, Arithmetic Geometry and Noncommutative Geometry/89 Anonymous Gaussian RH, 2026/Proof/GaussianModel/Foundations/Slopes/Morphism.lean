-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.Degree
import GaussianModel.Foundations.Classes.GraphMaps

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} [Ranked L] [Degrees L] {ι κ μ ν α β : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] [Finite α] [Finite β]
  {X : L.Sub ι} {Z : L.Sub κ} {D D' : ι → L.Div} {E E' : κ → L.Div} {F : μ → L.Div} {G : ν → L.Div}

/-- Conditions for morphism with fields `bdl`, `functional`, `degree`. See `IsMor.comp`. -/
structure IsMor (D : ι → L.Div) (E : κ → L.Div) (R : L.Sub (ι ⊕ κ)) : Prop where
  bdl : Bdl R
  functional (y) : R.Rel 0 y → y = 0
  degree : deg D (R.map .fst) ≤ deg (Sum.elim D E) R

namespace IsMor
variable {R R' : L.Sub (ι ⊕ κ)} (m : IsMor D E R)
include m

theorem deg_eq : deg (Sum.elim D E) R = deg D (R.map .fst) :=
  m.degree.antisymm' <| deg_le_map .fst m.bdl fun x hx z => by
    rw [Mat.pull_app] at z
    rw [mem_iff_rel, z] at hx
    ext (i | i); exacts [congrFun z i, congrFun (m.functional _ hx) i]

theorem restrict (h : Bdl R') (l : R' ≤ R) : IsMor D E R' := by
  refine ⟨h, fun y r => m.functional y (l r), ?_⟩
  have e : R ⊓ (R'.map .fst).comap .fst = R' := le_antisymm (rel_le_iff.2 fun x y r => by
    obtain ⟨r, z, r'⟩ : R.Rel x y ∧ ∃ z, R'.Rel x z := by simpa only [rel_inf, rel_comap_fst, mem_map_fst] using r
    rwa [sub_eq_zero.1 (m.functional (y - z) (by simpa using r.sub (l r')))]) (le_inf l (map_le_iff.1 le_rfl))
  have := deg_fibre (.fst (D := D) (E := E)) m.bdl (Bdl.map (f := .fst) h)
  rw [e, sup_eq_left.2 (map_mono _ l)] at this; linarith [m.degree]

theorem fibre (h : Bdl X) (l : X ≤ R.map .fst) (hZ : Bdl Z) : deg D X + deg E Z ≤ deg D (X ⊓ R.relPreimage Z) + deg E (R.relImage X ⊔ Z) := by
  have k := m.restrict (Bdl.inf (Bdl.comap (f := .fst) h) m.bdl) inf_le_right
  have := deg_fibre (.snd (D := D) (E := E)) k.bdl hZ
  rwa [k.deg_eq, (k.restrict (Bdl.inf k.bdl (Bdl.comap hZ)) inf_le_left).deg_eq, show (X.comap .fst ⊓ R).map .fst = X by
    rw [inf_comm, map_inf_comap, inf_eq_right.2 l], show (X.comap .fst ⊓ R ⊓ Z.comap .snd).map .fst = X ⊓ R.relPreimage Z by
    rw [inf_assoc, inf_comm, map_inf_comap, inf_comm, inf_comm R]; rfl] at this

omit m in
theorem comp {S : L.Sub (κ ⊕ μ)} (n : IsMor E F S) (m : IsMor D E R) : IsMor D F (S.relComp R) := by
  wlog l : ∀ x y, R.Rel x y → ∃ z, S.Rel y z generalizing R
  · convert this (m.restrict (R' := R ⊓ (S.map .fst).comap .snd) (Bdl.inf m.bdl (Bdl.comap (Bdl.map n.bdl))) inf_le_left)
      (by simp only [rel_inf, rel_comap_snd, mem_map_fst]; grind) using 1
    exact rel_ext (by simp only [rel_relComp, rel_inf, rel_comap_snd, mem_map_fst]; grind)
  refine ⟨Bdl.relComp n.bdl m.bdl, by simp only [rel_relComp]; grind [m.functional, n.functional], ?_⟩
  let g : Mat ((ι ⊕ κ) ⊕ (κ ⊕ μ)) κ := Mat.fst.comp .snd - Mat.snd.comp .fst
  have mem v : v ∈ R.prod S ⊓ ker g ↔ ∃ x y z, R.Rel x y ∧ S.Rel y z ∧ v = Sum.elim (Sum.elim x y) (Sum.elim y z) := by
    constructor
    · intro h
      have e k : v (.inr (.inl k)) = v (.inl (.inr k)) := by simp_all [g, funext_iff, sub_eq_zero]
      exact ⟨_, _, fun k => v (.inr (.inr k)), mem_iff_rel.1 (mem_prod.1 h.1).1, by simpa only [e] using mem_iff_rel.1 (mem_prod.1 h.1).2,
        by simp [funext_iff, e]⟩
    · rintro ⟨x, y, z, r, s, rfl⟩; exact ⟨mem_prod.2 ⟨r, s⟩, by simp [g]⟩
  have b := Bdl.prod m.bdl n.bdl
  have h1 := deg_exact (f := g) (D := Sum.elim (Sum.elim D E) (Sum.elim E F)) (.sub (.comp .fst .snd) (.comp .snd .fst)) b
  have h2 := deg_le_map (f := .prod .fst .snd) (D := Sum.elim (Sum.elim D E) (Sum.elim E F)) (X := R.prod S ⊓ ker g)
    (.pair (.comp .fst .fst) (.comp .snd .snd)) (by in_class) fun v hv e => by
      obtain ⟨x, y, z, r, s, rfl⟩ := (mem v).1 hv
      obtain ⟨rfl, rfl⟩ : x = 0 ∧ z = 0 := by simpa [funext_iff] using e
      simp [m.functional y r]
  have e1 : (R.prod S).map g = S.map .fst := by
    refine le_antisymm (map_le_iff.2 fun v h => ?_) fun _ ⟨v, h, e⟩ => ⟨Sum.elim 0 v, by simpa using h, by simp [g, ← e]⟩
    rw [mem_comap, Mat.sub_app, Mat.comp_app, Mat.comp_app]
    exact sub_mem (mem_map_of_mem _ h.2) (mem_map_fst.2 ((mem_map_snd.1 (mem_map_of_mem (X := R) _ h.1)).elim fun _ => l _ _))
  have e2 : (R.prod S ⊓ ker g).map (.prod .fst .snd) = S.relComp R := by
    refine le_antisymm (map_le_iff.2 fun v hv => ?_) (rel_le_iff.2 fun x z h => ?_)
    · obtain ⟨x, y, z, r, s, rfl⟩ := (mem v).1 hv
      rw [mem_comap, mem_iff_rel]; simpa using ⟨y, r, s⟩
    · obtain ⟨y, r, s⟩ := rel_relComp.1 h
      exact ⟨_, (mem _).2 ⟨x, y, z, r, s, rfl⟩, by simp⟩
  rw [deg_prod _ _ m.bdl n.bdl, e1] at h1
  rw [e2] at h2
  rw [show (S.relComp R).map .fst = R.map .fst by ext; simp only [mem_map_fst, rel_relComp]; grind]
  linarith [m.degree, n.degree]

theorem add_const (V : L.Div) : IsMor (fun i => D i + V) (fun k => E k + V) R := by
  refine ⟨m.bdl, m.functional, ?_⟩
  have := rk_map_fst_add R
  rw [← relImage_bot, show R.relImage ⊥ = ⊥ from le_bot_iff.1 fun y h => m.functional y (by simpa using h), rk_bot, add_zero] at this
  rw [show Sum.elim (fun i => D i + V) (fun k => E k + V) = fun p => Sum.elim D E p + V by funext p; cases p <;> rfl, deg_add_const, deg_add_const,
    m.deg_eq, this]

end IsMor

theorem isMor_of_neutral {R : L.Sub (ι ⊕ κ)} (n : Neutral R) (h : ∀ y, R.Rel 0 y → y = 0) : IsMor 0 0 R :=
  ⟨n.1, h, by simp [n.2, (Neutral.map n).2]⟩

/-- `IsMor D E f.graph`, as used in `Lin.Map.Mor.pi`, `Lin.Map.mor_iff`. -/
def Lin.Map.Mor (f : L.Map ι κ) (D : ι → L.Div) (E : κ → L.Div) : Prop := IsMor D E f.graph

namespace Lin.Map
variable {f f' : L.Map ι κ}

theorem mor_iff : f.Mor D E ↔ Bdl f.graph ∧ deg D ⊤ ≤ deg (Sum.elim D E) f.graph :=
  ⟨fun m => ⟨m.bdl, by simpa using m.degree⟩, fun h => ⟨h.1, by simp, by simpa using h.2⟩⟩

theorem mor_zero_iff : f.Mor 0 0 ↔ Neutral f.graph := by simp [mor_iff, neutral_iff_le]

namespace Mor

theorem bundle_graph₃ (m : f.Mor D E) : Bdl f.graph := IsMor.bdl m
theorem deg_eq (m : f.Mor D E) : deg (Sum.elim D E) f.graph = deg D ⊤ := by simpa using IsMor.deg_eq m
theorem congr (m : f.Mor D E) (e : ∀ x, f x = f' x) : f'.Mor D E := ext e ▸ m

theorem ofMat {f : Mat ι κ} (i : f.Integral D E) : (ofMat f : L.Map ι κ).Mor D E := by
  refine mor_iff.2 ⟨by simp [graph_ofMat], (deg_le_map (.pair (.refl D) i) Bdl.top fun x _ z => ?_).trans_eq ?_⟩
  · simp_all [funext_iff]
  · congr 1; refine rel_ext fun x y => ?_
    rw [rel_graph]; simp [Sub.Rel, Sum.elim_eq_iff]

theorem comp {g : L.Map κ μ} (n : g.Mor E F) (m : f.Mor D E) : (g.comp f).Mor D F := by rw [Mor, graph_comp]; exact IsMor.comp n m
theorem mul {f g : L.Map ι ι} {D''} (n : g.Mor D' D'') (m : f.Mor D D') : (g * f).Mor D D'' := n.comp m
theorem one (l : ∀ i, D i ≤ D' i) : (1 : L.Map ι ι).Mor D D' := (ofMat (.one l)).congr (by simp)
theorem zero : (0 : L.Map ι κ).Mor D E := (ofMat .zero).congr (by simp)
theorem mono (m : f.Mor D E) (l : ∀ i, D' i ≤ D i) (l' : ∀ k, E k ≤ E' k) : f.Mor D' E' := (one l').comp (m.comp (one l))
theorem add_const (m : f.Mor D E) (V : L.Div) : f.Mor (fun i => D i + V) fun k => E k + V := IsMor.add_const m V

theorem prod {g : L.Map μ ν} (m : f.Mor D E) (n : g.Mor F G) : (f.prod g).Mor (Sum.elim D F) (Sum.elim E G) := by
  have b := Bdl.prod m.bundle_graph₃ n.bundle_graph₃
  rw [mor_iff, show (f.prod g).graph = (f.graph.prod g.graph).reindex (.sumSumSumComm ι κ μ ν) by ext; simp [mem_graph, funext_iff],
    deg_reindex _ _ b, ← prod_top, deg_prod _ _ Bdl.top Bdl.top, ← m.deg_eq, ← n.deg_eq, ← deg_prod _ _ m.bundle_graph₃ n.bundle_graph₃]
  refine ⟨Bdl.reindex b, le_of_eq ?_⟩
  congr 1; funext p; rcases p with (_ | _) | _ | _ <;> rfl

theorem pi {f : α → L.Map ι κ} {D : α × ι → L.Div} {E : α × κ → L.Div} (m : ∀ a, (f a).Mor (fun i => D (a, i)) fun k => E (a, k)) :
    (pi f).Mor D E := by
  have := Fintype.ofFinite α
  have b := Bdl.pi fun a => (m a).bundle_graph₃
  rw [mor_iff, show (Map.pi f).graph = (Sub.pi fun a => (f a).graph).reindex (.prodSumDistrib α ι κ) by ext; simp [mem_graph, funext_iff],
    deg_reindex _ _ b, ← pi_top, deg_pi _ fun _ => Bdl.top, deg_pi _ fun a => (m a).bundle_graph₃]
  refine ⟨Bdl.reindex b, Finset.sum_le_sum fun a _ => (m a).deg_eq.ge.trans_eq ?_⟩
  congr 1; funext p; cases p <;> rfl

theorem pair {g : L.Map ι μ} (m : f.Mor D E) (n : g.Mor D F) : (f.pair g).Mor D (Sum.elim E F) := (m.prod n).comp (ofMat (.pair (.refl D) (.refl D)))
theorem copair {g : L.Map μ κ} (m : f.Mor D E) (n : g.Mor F E) : (f.copair g).Mor (Sum.elim D F) E := (ofMat (.add .fst .snd)).comp (m.prod n)
theorem add (m : f.Mor D E) (n : f'.Mor D E) : (f + f').Mor D E := ((ofMat (.add .fst .snd)).comp (m.pair n)).congr (by simp)
theorem sub (m : f.Mor D E) (n : f'.Mor D E) : (f - f').Mor D E := ((ofMat (.sub .fst .snd)).comp (m.pair n)).congr (by simp)
theorem neg (m : f.Mor D E) : (-f).Mor D E := by simpa using zero.sub m
theorem sum {σ : Type*} {s : Finset σ} {f : σ → L.Map ι κ} (m : ∀ a ∈ s, (f a).Mor D E) : (∑ a ∈ s, f a).Mor D E :=
  Finset.sum_induction f (Mor · D E) (fun _ _ => add) zero m

theorem tuple {f : α → L.Map ι κ} {E : α × κ → L.Div} (m : ∀ a, (f a).Mor D fun k => E (a, k)) : (tuple f).Mor D E :=
  ((pi (D := fun p => D p.2) m).comp (ofMat (.pull (e := Prod.snd) fun _ => le_rfl))).congr (by simp)

theorem cotuple {f : α → L.Map ι κ} {D : α × ι → L.Div} (m : ∀ a, (f a).Mor (fun i => D (a, i)) E) : (cotuple f).Mor D E :=
  have := Fintype.ofFinite α
  (sum (s := .univ) fun a _ => (m a).comp (ofMat (.pull (e := (a, ·)) fun _ => le_rfl))).congr (by simp [funext_iff])

theorem matrix {f : β → α → L.Map ι κ} {D : α × ι → L.Div} {E : β × κ → L.Div} (m : ∀ b a, (f b a).Mor (fun i => D (a, i)) fun k => E (b, k)) :
    (matrix f).Mor D E := tuple fun b => cotuple (m b)

theorem of_entries [Fintype ι] {a : κ → ι → L.Map Unit Unit} (m : ∀ k i, (a k i).Mor (fun _ => D i) fun _ => E k)
    (e : ∀ x k, f x k = ∑ i, a k i (fun _ => x i) ()) : f.Mor D E :=
  ((ofMat (.pull (e := (·, ())) fun _ => le_rfl)).comp ((matrix (D := fun p => D p.1) (E := fun p => E p.1) m).comp
    (ofMat (.pull (e := Prod.fst) fun _ => le_rfl)))).congr (by simp [funext_iff, e])

theorem bundle_image (m : f.Mor D E) (h : Bdl X) : Bdl (f.image X) := Bdl.relImage m.bundle_graph₃ h
theorem bundle_preimage₂ (m : f.Mor D E) (h : Bdl Z) : Bdl (f.preimage Z) := Bdl.relPreimage m.bundle_graph₃ h

theorem fibre (m : f.Mor D E) (h : Bdl X) (hZ : Bdl Z) : deg D X + deg E Z ≤ deg D (X ⊓ f.preimage Z) + deg E (f.image X ⊔ Z) :=
  IsMor.fibre m h (by simp) hZ

theorem exact (m : f.Mor D E) (h : Bdl X) : deg D X ≤ deg D (X ⊓ f.ker) + deg E (f.image X) := by
  simpa only [deg_bot, add_zero, sup_bot_eq] using m.fibre h Bdl.bot

theorem deg_image {g : L.Map κ ι} (m : f.Mor D E) (n : g.Mor E D) (h : Bdl X) (e : ∀ x ∈ X, g (f x) = x) : deg E (f.image X) = deg D X := by
  have h1 := m.exact h
  have h2 := n.exact (m.bundle_image h)
  have := map_zero f; have := map_zero g; have := zero_mem X
  rw [show X ⊓ f.ker = ⊥ by ext; simp; grind, deg_bot] at h1
  rw [show f.image X ⊓ g.ker = ⊥ by ext; simp; grind, show g.image (f.image X) = X by ext; simp only [mem_image]; grind, deg_bot] at h2
  linarith

end Mor

theorem ht_fibre (n : Neutral f.graph) (h : Bdl X) (hZ : Bdl Z) : ht (X ⊓ f.preimage Z) + ht (f.image X ⊔ Z) ≤ ht X + ht Z := by
  have := (mor_zero_iff.2 n).fibre h hZ
  simp only [deg_zero] at this; linarith

end Lin.Map

theorem ht_relImage_le {R : L.Sub (ι ⊕ κ)} (hR : Bdl R) (h : Bdl X) : ht (R.relImage X) ≤ ht X + ht R :=
  (ht_map_le _ (by in_class)).trans ((ht_inf_le (Bdl.comap h) hR).trans (add_le_add (ht_comap_le _ h) le_rfl))
theorem ht_relPreimage_le {R : L.Sub (ι ⊕ κ)} (hR : Bdl R) (h : Bdl Z) : ht (R.relPreimage Z) ≤ ht Z + ht R :=
  (ht_map_le _ (by in_class)).trans ((ht_inf_le (Bdl.comap h) hR).trans (add_le_add (ht_comap_le _ h) le_rfl))

end GaussianFoundations
