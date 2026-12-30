-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Frames.FrameIndependence

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Statement Bridge Sorts Lin.Sub
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {B Q U V V' W : S} {L : Lin} [World L] [Sheaves L] {κ ν : Type} [Finite κ] [Finite ν] {C : Constants L} {I : Type} {A : I → L.Sub Unit}
  (σ : Sections C A) (t : Chart L (ι.obj B)) {w w' : ℝ≥0} {j k : ℕ}

/-- Structure for direct sums with fields including `T`, `m`, `map_m`, `zero`. See `Cat.Frames.Atlas.Γ.inf`. -/
structure Widths where
  /-- Field of `Widths` used by `Cat.Frames.Widths.map_n`, `Cat.Frames.Widths.rk_view`. -/
  T : ℝ≥0 ⥤ S
  /-- Field of `Widths` used by `Cat.Frames.Widths.emb_back`, `Cat.Frames.Widths.n`. -/
  m (w : ℝ≥0) (i : ℕ) : T.obj w ⟶ B
  map_m {w w' : ℝ≥0} (h : w ⟶ w') (i) : T.map h ≫ m w' i = m w i
  zero {w : ℝ≥0} {i : ℕ} : w ≤ i → m w i = 0
  inj {w : ℝ≥0} {k : ℕ} : w ≤ k → Injective (ev fun i : Fin k => ι.map (m w i))
  chart {w : ℝ≥0} {k : ℕ} : w ≤ k → t (sim ι fun i : Fin k => m w i) = σ.T k w

variable {σ t} (𝒜 : Atlas σ t) (τ : Widths σ t) {c : Chart L (ι.obj (V ⊗ B))} {F F' : SumSubobject (ι.obj V) κ}

namespace Widths

/-- `(β_ _ _).hom ≫ V ◁ τ.m w i`, as used in `Cat.Frames.Widths.map_n`, `Cat.Frames.Atlas.Sec.exists_cuts`. -/
def n (w) (V : S) (i : ℕ) : τ.T.obj w ⊗ V ⟶ V ⊗ B := (β_ _ _).hom ≫ V ◁ τ.m w i

omit [HasFiniteBiproducts S] [ι.Additive] in
theorem inj_n (l : w ≤ k) : Injective (ev fun i : Fin k => ι.map (τ.n w V i)) := by
  simpa only [n, whisker_map, ι.map_comp] using ev_comp_inj (ι.map (β_ _ _).hom) (inj_whisker (τ.inj l) V)

/-- Construction for direct sums used in `Cat.Frames.Widths.rk_view`, `Cat.Frames.Widths.view_map`. -/
def view (c : Chart L (ι.obj (V ⊗ B))) (k) (X : SumSubobject (ι.obj (τ.T.obj w ⊗ V)) κ) := c (spread (fun i : Fin k => ι.map (τ.n w V i)) X)

variable (X X' : SumSubobject (ι.obj (τ.T.obj w ⊗ V)) κ)

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [HasFiniteBiproducts S] [ι.Braided] [ι.Additive] [Sorted ι] in
theorem view_map (f : Mat κ ν) : τ.view c k (X.map f) = (τ.view c k X).map (f.right _) := by simp only [view, spread_map, c.map_map]
omit [HasFiniteBiproducts S] [ι.Additive] in
theorem rk_view (l : w ≤ k) : rk (τ.view c k X) = rnk X := by rw [view, c.rk_eq, size_spread (τ.inj_n l)]

omit [HasFiniteBiproducts S] [ι.Additive] in
theorem excess_view_eq_rank_sub (c) (l : w ≤ k) : exc (τ.view c k X) (τ.view c k X') = rnk X - rnk (X ⊓ X') := by
  rw [excess_eq_rank_sub_rank_inf₂, τ.rk_view _ l, view, view, ← c.map_inf, ← spread_inf (τ.inj_n l), ← view, τ.rk_view _ l]

theorem view_top (h : 𝒜.Frame c) (l : w ≤ k) : τ.view (w := w) c k ⊤ = (σ.T k w).left κ := by
  rw [view, spread_top, c.map_left, ← τ.chart l, ← h.base ((Pad.right t.spec).chart c).spec, Pad.apply_sim]; congr 2
  exact im_eq_im (ι.map (β_ _ _).hom) (by simp [n, -Functor.map_braiding])

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [HasFiniteBiproducts S] [ι.Braided] [ι.Additive] [Sorted ι] in
theorem map_n (h : w ⟶ w') (i) : ι.map (τ.T.map h ▷ V) ≫ ι.map (τ.n w' V i) = ι.map (τ.n w V i) := by
  rw [← ι.map_comp]; congr 1; simp [n, ← τ.map_m h]

end Widths

namespace Atlas

/-- Predicate for direct sums used in `Cat.Frames.Atlas.Sec.exists_Γ`, `Cat.Frames.Atlas.Γ.inf`. -/
def Γ (w : ℝ≥0) (F : SumSubobject (ι.obj V) κ) (X : SumSubobject (ι.obj (τ.T.obj w ⊗ V)) κ) : Prop :=
  ∃ Y, 𝒜.Sec F Y ∧ ∀ k : ℕ, w ≤ k → Cuts (fun i : Fin k => ι.map (τ.n w V i)) (Y k) X

variable {𝒜}

theorem Sec.exists_cuts {Y} (h : 𝒜.Sec F Y) (w : ℝ≥0) : ∃ X, ∀ k : ℕ, w ≤ k → Cuts (fun i : Fin k => ι.map (τ.n w V i)) (Y k) X := by
  obtain ⟨X, -, e⟩ := exists_cut (fun i : Fin ⌈w⌉₊ => τ.n w V i) (h.strict _)
  refine ⟨X, fun k l x => ?_⟩
  obtain ⟨c, f⟩ := 𝒜.exists_frame h.spec
  obtain ⟨G, -, -, r⟩ := h.reads f
  have a : c ((Y k).comap ((Mat.widen (Nat.ceil_le.2 l)).left κ)) = c (Y _) := by rw [c.map_comap, r, r, σ.comap_widen]
  rw [e, (c.le_of_sat ((strict_sat (h.strict k)).comap_top _) le_top a.ge).antisymm (c.le_of_sat (strict_sat (h.strict _)) le_top a.le), mem_comap]
  congr! 1; ext p; simp only [Mat.left_app, Mat.widen_app]
  split_ifs with z; exacts [rfl, by simp [Widths.n, τ.zero (Nat.ceil_le.1 (not_lt.1 z)), Functor.Monoidal.map_whiskerLeft]]

theorem Sec.exists_Γ {Y} (h : 𝒜.Sec F Y) (w) : ∃ X, 𝒜.Γ τ w F X := (h.exists_cuts τ w).imp fun _ e => ⟨Y, h, e⟩

namespace Γ
variable {τ} {X X' : SumSubobject (ι.obj (τ.T.obj w ⊗ V)) κ}

theorem constant (w) (m : κ → (U ⟶ V)) (v : Spectator (ι.obj V)) : 𝒜.Γ τ w (sim ι m) (sim ι fun i => _ ◁ m i) := by
  have s := (Pad.right t.spec).strict (strict_sim m)
  refine ⟨_, ⟨v, fun _ => Class.right _ s, fun h => .const (strict_sat s) (h.const s) (h.off _)⟩, fun k l => cuts_of_spread (τ.inj_n l) ?_⟩
  have e := congrArg (reindex (.prodComm ..)) (subobjectTensor_sim t.spec (sim ι m) fun i : Fin k => τ.m w i)
  rw [ten_sim_sim, sim, reindex_im] at e
  rw [spread_top, im_eq_im (ι.map (β_ _ V).hom) (g := fun i : Fin k => ι.map (τ.n w V i)) fun _ => ι.map_comp .., sim, spread_im]
  refine (Eq.trans (im_eq_im (ι.map (β_ _ U).hom) fun p => ?_) e).trans (by ext; simp [sim])
  simp only [← ι.map_comp]; congr 1; simp [Widths.n, MonoidalCategory.tensorHom_def]

variable (h : 𝒜.Γ τ w F X)
include h

theorem spec : Spectator (ι.obj V) := h.choose_spec.1.spec

protected theorem strict : strict ι _ X := by
  obtain ⟨Y, h, e⟩ := h
  obtain ⟨X', s, e'⟩ := exists_cut (fun i : Fin ⌈w⌉₊ => τ.n w V i) (h.strict _)
  convert s; ext x; rw [e', e _ (Nat.le_ceil w)]

theorem view (f : 𝒜.Frame c) (l : w ≤ k) : ∃ G, Match c (Pad.right t.spec F) G ∧ σ.Dom G ∧ τ.view c k X = σ.Γw k w G := by
  obtain ⟨Y, h, e⟩ := h
  obtain ⟨G, m, d, r⟩ := h.reads f
  exact ⟨G, m, d, by rw [Widths.view, (e k l).spread, c.map_inf, r, ← spread_top, ← Widths.view, τ.view_top 𝒜 f l]; rfl⟩

theorem mono (h' : 𝒜.Γ τ w F' X') (l : F ≤ F') : X ≤ X' := by
  obtain ⟨c, f⟩ := 𝒜.exists_frame h.spec
  obtain ⟨⟨G, m, d, e⟩, G', m', d', e'⟩ := And.intro (h.view f (Nat.le_ceil w)) (h'.view f (Nat.le_ceil w))
  refine (strict_sat h'.strict).le_of_excess ?_
  rw [excess_eq, ← τ.excess_view_eq_rank_sub _ _ c (Nat.le_ceil w), e, e', excess_eq_zero₂.2 (σ.Γw_mono d d' (m.le f.keeps m' (Lax.mono _ l)) le_rfl)]

theorem inf (h' : 𝒜.Γ τ w F' X') : 𝒜.Γ τ w (F ⊓ F') (X ⊓ X') := by
  obtain ⟨⟨Y, h, e⟩, Y', h', e'⟩ := And.intro h h'
  exact ⟨_, ⟨h.spec, fun k => Class.inf _ (h.strict k) (h'.strict k), fun f => by rw [Hom.map_inf]; exact (h.reads f).inf f.keeps (h'.reads f)⟩,
    fun k l x => (e k l x).and (e' k l x)⟩

theorem comap (g : Mat ν κ) : 𝒜.Γ τ w (F.comap g) (X.comap g) := by
  obtain ⟨Y, h, e⟩ := h
  exact ⟨_, ⟨h.spec, fun k => Class.comap _ (h.strict k), fun f => by rw [Hom.map_comap]; exact (h.reads f).comap f.keeps g⟩,
    fun k l x => by simp [e k l _, Mat.app_natural]⟩

theorem tens {F' : SumSubobject _ ν} {X'} (h' : 𝒜.Γ τ w F' X') : 𝒜.Γ τ w (F.tens F') (X.tens X') := by
  have key {α : Type} (s : Finset α) {F : α → SumSubobject (ι.obj V) (κ × ν)} {X} (k : ∀ a, 𝒜.Γ τ w (F a) (X a)) : 𝒜.Γ τ w (s.inf F) (s.inf X) := by
    induction s using Finset.cons_induction with
    | empty => convert h.comap (0 : Mat (κ × ν) κ) <;> ext <;> simp
    | cons a s _ ih => simpa only [Finset.inf_cons] using (k a).inf ih
  exact (key _ fun _ => h.comap _).inf (key _ fun _ => h'.comap _)

theorem pad (p : Pad ι V V') (u : p.P ⊗ τ.T.obj w ⊗ V ⟶ τ.T.obj w ⊗ V') [IsIso (ι.map u)]
    (a : u ≫ (β_ _ _).hom = p.P ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫ p.u ▷ _) : 𝒜.Γ τ w (p F) (Pad.mk p.spec u X) := by
  obtain ⟨Y, h, e⟩ := h
  refine ⟨_, ⟨p.spec_iff.1 h.spec, fun k => (p.beside B).strict (h.strict k), fun f => p.beside_right t.spec F ▸ Pad.reads _ (h.reads (f.pull p))⟩,
    fun k l => cuts_of_spread (τ.inj_n l) ?_⟩
  have key {X : SumSubobject _ κ} : strict ι _ X →
      spread (fun i : Fin k => ι.map (τ.n w V' i)) (Pad.mk p.spec u X) = p.beside B (spread (fun i : Fin k => ι.map (τ.n w V i)) X) := by
    rintro ⟨U, m, rfl⟩
    simp only [Pad.apply_sim, spread_sim]; congr 1; ext1 i
    simp only [Widths.n, Category.assoc, reassoc_of% a, whiskerLeft_comp, ← whisker_exchange, associator_inv_naturality_right_assoc]
  rw [key (Γ.strict ⟨Y, h, e⟩), ← (Pad.mk p.spec u).hom.map_top, key (Class.top _), (e k l).spread, spread_top, Hom.map_inf]

theorem iso (e : V ≅ V') : 𝒜.Γ τ w (push (ι.map e.hom) F) (push (ι.map (_ ◁ e.hom)) X) := by
  rw [← Pad.of_apply, ← Pad.of_apply]; exact h.pad (.of e.hom) _ (by simp)

theorem product (m : ν → (U ⟶ V')) (s : Spectator (ι.obj V')) :
    𝒜.Γ τ w (subobjectTensor ι F (sim ι m)) (push (ι.map (α_ _ V V').hom) (subobjectTensor ι X (sim ι m))) := by
  rw [subobjectTensor_sim s, subobjectTensor_sim s]
  convert (h.pad (.right s) ((β_ _ _).hom ≫ (α_ _ _ _).hom) ?_).tens (constant w (fun i => V ◁ m i) (spec_tensor h.spec s))
  · simp only [Lin.Sub.tens, ← pushHom_apply, Hom.map_inf, Lax.map_left, Lax.map_right]; congr 2
    · simp only [Pad.apply_eq, pushHom_apply, push_push, ι.map_comp, Category.assoc]
    · simp only [sim, pushHom_apply, push_im]; exact im_eq_im (ι.map (α_ _ _ _).hom) fun _ => by simp only [← ι.map_comp, associator_naturality_right]
  · dsimp; rw [Category.assoc]
    simp [reassoc_of% BraidedCategory.yang_baxter V' (τ.T.obj w) V, ← whiskerLeft_comp_assoc]

omit h in
theorem H_eq {E G} (f : 𝒜.Frame c) (m : Match c (Pad.right t.spec F) G) (q : IsQuot ⊥ F E) (w) : Sheaf.H0 ⊥ G w = h₀ E w ∧ Sheaf.H1 ⊥ G w = h₁ E w := by
  obtain ⟨_, q, e⟩ := (Pad.right t.spec).isQuot (sat_bot (bundle V) ⊤) q
  rw [Lax.map_bot] at q; simp only [m.H0_eq f.keeps q, m.H1_eq f.keeps q, h₀, h₁, e, and_self]

theorem riemann_roch {E} (q : IsQuot ⊥ F E) : rnk X = h₀ E w := by
  obtain ⟨c, f⟩ := 𝒜.exists_frame h.spec
  obtain ⟨k, l⟩ := exists_nat_ge w
  obtain ⟨G, m, d, e⟩ := h.view f l
  rw [← τ.rk_view (c := c) X l, e, σ.rk_Γw d w.coe_nonneg l, (H_eq f m q w).1]

theorem generation {E} (g : Mat κ ν) (i : w' ⟶ w) (q : IsQuot ⊥ F E) :
    ((w : ℝ) - w') * rnk (F.map g) - (rnk (X.map g) - rnk (X.map g ⊓ push (ι.map (τ.T.map i ▷ V)) ⊤)) ∈ Set.Icc 0 (h₁ E w') := by
  obtain ⟨c, f⟩ := 𝒜.exists_frame h.spec
  obtain ⟨k, l⟩ := exists_nat_ge w
  obtain ⟨G, m, d, e⟩ := h.view f l
  have r : rnk (F.map g) = rk ((Sheaf.sat G).map g) := by rw [m.sat_eq f.keeps, ← c.map_map, ← Hom.map_map, c.rk_eq, Pad.rank_apply_eq_strict]
  have a : τ.view c k (push (ι.map (τ.T.map i ▷ V)) ⊤) = (σ.T k w').left ν := by
    simp only [← τ.view_top 𝒜 f (i.le.trans l), Widths.view, spread_push, τ.map_n]
  rw [← τ.excess_view_eq_rank_sub _ _ c l, τ.view_map, e, a, r, ← (H_eq f m q w').2]
  exact ⟨sub_nonneg.2 (σ.generation_le g d w'.2 i.le l), sub_le_comm.1 (σ.generation g d w'.2 i.le l)⟩

theorem exactness {E Y} {g : Mat κ ν} (h' : 𝒜.Γ τ w (F.map g) Y) (q : IsQuot ⊥ (F ⊓ ker g) E) : rnk Y - rnk (Y ⊓ X.map g) ≤ h₁ E w := by
  obtain ⟨c, f⟩ := 𝒜.exists_frame h.spec
  obtain ⟨k, l⟩ := exists_nat_ge w
  obtain ⟨⟨G, m, d, e⟩, G', m', -, e'⟩ := And.intro (h.view f l) (h'.view f l)
  rw [Hom.map_map] at m'
  rw [← τ.excess_view_eq_rank_sub _ _ c l, τ.view_map, e, e', m'.unique f.keeps (m.map g), ← (H_eq (G := G ⊓ ker g) f (by simpa using m.inf_ker f.keeps g) q w).2]
  exact σ.exc_weightedSections_map_le_H1 g d w.2 l

theorem map (g : Mat κ ν) (i : F ⊓ ker g = ⊥) : 𝒜.Γ τ w (F.map g) (X.map g) := by
  obtain ⟨Y, s, -⟩ := id h
  obtain ⟨X', k⟩ := Sec.exists_Γ (𝒜 := 𝒜) (F := F.map g) τ ⟨s.spec, fun k => Class.map _ (s.strict k), fun f => by
    rw [Hom.map_map]; exact (s.reads f).map f.keeps g (by simpa using congrArg (Pad.right t.spec ·) i)⟩ w
  obtain ⟨E, q⟩ := exists_quot (le_refl (⊥ : SumSubobject (ι.obj V) κ))
  have z : Statement.slopes E = 0 := by simpa [q.size rank] using Rules.slopes_mass (q.bundle_iff.2 (sat_self _))
  convert k
  exact (map_le_iff.2 (h.mono (k.comap g) (map_le_iff.1 le_rfl))).antisymm <|
    (strict_sat (Class.map _ h.strict)).le_of_excess (by simpa [excess_eq, h₁, z] using h.exactness (E := E) k (by rwa [i]))

end Γ

variable (𝒜) in
/-- Construction for direct sums in terms of `Statement.Numbers`, `Statement.Rules`. -/
def onSums {Z : Flow} {A' : Z → Subobject (ι.obj W)} (spec : Spectator (ι.obj W)) (code : ∀ z, 𝒜.Reg W (auxiliaryTransform (A' z))) : OnSums ι A' where
  T := τ.T
  increasing {_ w} h := mono_of_ev (f := fun i : Fin ⌈w⌉₊ => ι.map (τ.m w i)) <| by
    simpa only [← ι.map_comp, τ.map_m] using τ.inj (h.le.trans (Nat.le_ceil w))
  rank_T w := by rw [← size_im rank (τ.inj (Nat.le_ceil w)), ← sim, ← t.rk_eq, τ.chart (Nat.le_ceil w)]; exact σ.rk_T w.2 (Nat.le_ceil w)
  Reg := 𝒜.Reg
  spec := spec
  reg_code := code
  reg_sim m _ := reg_strict (strict_sim m)
  reg_closed := reg_closed
  reg_step _ r' r s' x s q q' ge lt c f :=
    have k := (Pad.right t.spec).keeps f.keeps
    (congrArg (C.regular A ·) (k.step_eq s' x s q q' ge lt)).mp (C.regular_step (k.isSubbundlePair_of_le (q.le.trans q'.le)) (r' c f) (r c f) _)
  regular_tensor := regular_tensor
  reg_iso e _ r := by rw [← Pad.of_apply]; exact reg_pad _ r
  Γ w := 𝒜.Γ τ w
  exists_Γ f v r x := by
    obtain ⟨Q, s, Y, h⟩ := exists_sec f v r x
    refine ⟨Q, s, fun w => (h.exists_Γ τ w).elim fun X k => ?_⟩
    rw [← im_epi (ι.map (𝟙 Q)), ← sim, subobjectTensor_sim s]; exact ⟨_, k.tens (.constant w _ h.spec)⟩
  strict := Γ.strict
  mono := Γ.mono
  inf := Γ.inf
  comap f h := h.comap f
  map f h := h.map f
  product m s h := h.product m s
  iso e h := h.iso e
  constant := Γ.constant
  width {_ _ w w' V X F} i := fun ⟨Y, h, e⟩ => by
    obtain ⟨X', e'⟩ := h.exists_cuts τ w
    refine ⟨X', ⟨Y, h, e'⟩, ?_⟩
    ext; simp only [mem_push, Lin.Sub.mem_inf, e' _ (i.le.trans (Nat.le_ceil _)) _, e _ (Nat.le_ceil _) _, ← τ.map_n i, elementMap_comp₂]
    exact ⟨fun ⟨x, h, e⟩ => ⟨e ▸ h, x, trivial, e⟩, by rintro ⟨h, x, -, rfl⟩; exact ⟨x, h, rfl⟩⟩
  riemann_roch h := h.riemann_roch
  generation f i h := h.generation f i
  exactness h := h.exactness

end Atlas
end GaussianFoundations.Cat.Frames
