-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Frames.Expressions
import GaussianModel.Foundations.Categories.Frames.DirectSums

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Filter Topology MeasureTheory Statement Bridge Sorts
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {B W : S} {L : Lin} [World L] {κ : Type} [Finite κ] {C : Constants L} {Z : Flow} {A' : Z → L.Sub Unit} {σ : Sections C A'}
  {t : Chart L (ι.obj B)} (τ : Widths σ t) {w w' : ℝ≥0} {j k : ℕ} {π : Primes Z} (K : ModelKernelFamily π σ) {ψ φ : Z → ℝ} {E F : D}

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] in
theorem rep_back (m : κ → (E ⟶ F)) (Y) : rep m (back m Y) = Y ⊓ im m := by ext; simp [mem_im]; grind

theorem dist_rep (c : Chart L F) {m : κ → (E ⟶ F)} (i : Injective (ev m)) (X Y) : distance X Y = dist (c (rep m X)) (c (rep m Y)) := by
  rw [dist_eq_rk, ← c.map_sup, ← c.map_inf, ← rep_sup, ← rep_inf i, c.rk_eq, c.rk_eq, rank_rep_of_injective i, rank_rep_of_injective i, distance]

namespace Widths

/-- Construction for kernels used in `Cat.Frames.Widths.ht_emb`, `Cat.Frames.Widths.emb_inf`. -/
def emb (k) (X : Subobject (ι.obj (τ.T.obj w))) := t (rep (fun i : Fin k => ι.map (τ.m w i)) X)

variable (l : w ≤ k) (X Y : Subobject (ι.obj (τ.T.obj w)))
include l

omit [MonoidalCategory S] [SymmetricCategory S] [HasFiniteBiproducts S] [ι.Braided] [ι.Additive] [Sorted ι] in
theorem dist_emb : distance X Y = dist (τ.emb k X) (τ.emb k Y) := dist_rep t (τ.inj l) X Y
omit [MonoidalCategory S] [SymmetricCategory S] [HasFiniteBiproducts S] [ι.Braided] [ι.Additive] [Sorted ι] in
omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem emb_inf : τ.emb k (X ⊓ Y) = τ.emb k X ⊓ τ.emb k Y := by simp only [emb, rep_inf (τ.inj l), t.map_inf]
omit [MonoidalCategory S] [SymmetricCategory S] [HasFiniteBiproducts S] [ι.Braided] [ι.Additive] [Sorted ι] in
omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem emb_back (Y) : τ.emb k (back (fun i : Fin k => ι.map (τ.m w i)) Y) = t Y ⊓ σ.T k w := by rw [emb, rep_back, t.map_inf, ← sim, τ.chart l]

omit [MonoidalCategory S] [SymmetricCategory S] [HasFiniteBiproducts S] [ι.Braided] [ι.Additive] [Sorted ι] in
omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem emb_preimg (h : w ⟶ w') (l' : w' ≤ k) (X) : τ.emb k (preimg (ι.map (τ.T.map h)) X) = τ.emb k X ⊓ σ.T k w := by
  refine .trans (congrArg _ (ext_elems fun a => ?_)) (τ.emb_back l _)
  simp [← τ.map_m h, (τ.inj l').eq_iff]

omit [MonoidalCategory S] [SymmetricCategory S] [HasFiniteBiproducts S] [ι.Braided] [Sorted ι] in
omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem emb_widen (h : k ≤ j) : τ.emb j X = (τ.emb k X).map (.widen h) := by
  obtain ⟨E, f, -, rfl⟩ := exists_eq_image X
  rw [emb, emb, ← t.map_map, rep_image, rep_image, map_im, Mat.widen_app]; congr; ext1 i
  split_ifs with z; exacts [rfl, by simp [τ.zero (l.trans (Nat.cast_le.2 (not_lt.1 z)))]]

omit [SymmetricCategory S] [ι.Braided] in
theorem ht_emb (h : Keeps t) (s : IsSubbundle X) : ht (τ.emb k X) = Statement.height X := by
  have q := (isQuot_ofSubobject_cokernel X).along (τ.inj l)
  rw [← auxiliaryTransform.map_top, ← rep, ← rep, rep_top] at q
  rw [emb, h.ht_eq ((q.bundle_iff.1 s).trans (strict_sat (strict_sim _))), Statement.height, (isQuot_rep (τ.inj l) X).size degree, size_bot, sub_zero]

end Widths

theorem separable_kernels (k) : TopologicalSpace.IsSeparable (K.K k '' {ψ | IsProfile ψ}) := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨_, l, c, d⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (.range fun ψ : {ψ : Z → ℝ // IsProfile ψ} => ψ.2.2.toL1)).exists_countable_dense_subset
  choose f e using l
  have := c.to_subtype
  refine ⟨_, Set.countable_range fun x => K.K k (f (Subtype.property x)), Set.forall_mem_image.2 fun ψ p => Metric.mem_closure_range_iff.2 fun ε z => ?_⟩
  obtain ⟨x, m, l⟩ := Metric.mem_closure_iff.1 (d ⟨⟨ψ, p⟩, rfl⟩) ε z
  refine ⟨⟨x, m⟩, lt_of_le_of_lt (le_of_le_of_eq ?_ (congrArg _ (e m))) l⟩
  dsimp only; obtain ⟨φ, q⟩ := f m
  have r {ψ} (p : IsProfile ψ) : rk (K.K k ψ) = max (k - ∫ z, ψ z) 0 := by simpa using K.rk_eq p k.cast_nonneg le_rfl
  have a : dist p.2.toL1 q.2.toL1 = Z.dist₁ ψ φ := by rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl
  have b : (∫ z, (ψ ⊔ φ) z) + ∫ z, (ψ ⊓ φ) z = (∫ z, ψ z) + ∫ z, φ z := by rw [← integral_add (p.sup q).2 (p.inf q).2, ← integral_add p.2 q.2]; simp
  have := integral_mono p.2 (p.sup q).2 le_sup_left
  have := integral_mono q.2 (p.sup q).2 le_sup_right
  rw [a, Z.dist₁_eq p.2 q.2, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← K.sup k p q, r p, r q, r (p.sup q)]; grind

/-- Conditions for kernels with fields `keeps`, `near`, `bdl`, `algebraic`. See `Cat.Frames.HasKernels.exists_tendsto`. -/
structure HasKernels (t : Chart L (ι.obj B)) (A : Z → Subobject (ι.obj W)) : Prop where
  keeps : Keeps t
  near {ψ : Z → ℝ} (k : ℕ) (w : ℝ) : IsProfile ψ → K.K k ψ ⊓ σ.T k w ∈ closure (.range (t ·))
  bdl {ψ : Z → ℝ} (k : ℕ) (w : ℝ) : IsProfile ψ → Bdl (K.K k ψ ⊓ σ.T k w) → ∃ X, t X = K.K k ψ ⊓ σ.T k w
  algebraic {ψ : Z → ℝ} (k : ℕ) : IsProfile ψ → ∀ ε > 0, ∃ (V : S) (p : Pad ι B V) (d : Chart L (ι.obj V)) (X : _), p.chart d = t ∧ IsExpr A X ∧
    ∀ u, dist (d (X u)) (K.K k fun z => ψ (z * u⁻¹)) < ε

variable {K} {A : Z → Subobject (ι.obj W)} (H : HasKernels K t A)
include H

theorem HasKernels.exists_tendsto : ∃ κ : Kernels ι A τ.T, ∀ {ψ w} {k : ℕ}, IsProfile ψ → w ≤ (k : ℝ≥0) →
    Tendsto (fun n => τ.emb k (κ.K ψ w n)) atTop (𝓝 (K.K k ψ ⊓ σ.T k w)) := by
  have key ψ (w : ℝ≥0) (p : IsProfile ψ) : ∃ X : ℕ → _, ∀ {k : ℕ}, w ≤ k → Tendsto (fun n => τ.emb (w := w) k (X n)) atTop (𝓝 (K.K k ψ ⊓ σ.T k w)) := by
    obtain ⟨_, m, h⟩ := mem_closure_iff_seq_limit.1 (H.near ⌈w⌉₊ w p)
    choose X e using m
    refine ⟨fun n => back (fun i : Fin _ => ι.map (τ.m w i)) (X n), fun l => ?_⟩
    have l := Nat.ceil_le.2 l
    simp only [τ.emb_widen (Nat.le_ceil w) _ l, τ.emb_back (Nat.le_ceil w), e]
    convert ((Lin.Sub.continuous_map (.widen l)).tendsto _).comp (h.inf_nhds (tendsto_const_nhds (x := σ.T _ w)))
    · rfl
    rw [inf_right_idem, ← K.comap_widen l p, inf_comm _ (σ.T ⌈w⌉₊ w), Lin.Sub.map_inf_comap, σ.map_T l (w := w) (Nat.le_ceil w), inf_comm]
  choose! X h using key
  have zero {I : Type} {f : Filter I} {k} {a b : I → L.Sub (Fin k)} {x y} (s : Tendsto a f (𝓝 x)) (t : Tendsto b f (𝓝 y)) (e : x = y) :
    Tendsto (fun n => dist (a n) (b n)) f (𝓝 0) := dist_eq_zero.2 e ▸ s.dist t
  have l (w : ℝ≥0) := Nat.le_ceil w
  refine ⟨⟨X, fun w p => ?_, fun w p ε e => ?_, fun w p => ?_, fun w p q => ?_, fun {ψ w w'} i p => ?_⟩, fun p => h _ _ p⟩
  · simp only [τ.dist_emb (l w), ← prod_atTop_atTop_eq]; exact zero ((h _ w p (l w)).comp tendsto_fst) ((h _ w p (l w)).comp tendsto_snd) rfl
  · obtain ⟨V, q, d, Y, rfl, x, y⟩ := H.algebraic ⌈w⌉₊ p ε e
    refine ⟨q.P, _, q.spec.rank, x.back fun i : Fin _ => (β_ _ _).hom ≫ q.P ◁ τ.m w i ≫ q.u, fun u => ?_⟩
    have i := ev_comp_inj (ι.map (β_ _ _).hom) (inj_comp (inj_whisker (τ.inj (l w)) q.P) (ι.map q.u))
    simp only [whisker_map, ← ι.map_comp] at i
    simp only [dist_rep d i, rep_back, ← rep_top, ← tensorSubobject_top ι q.P, ← q.apply_rep, d.map_inf]
    refine (tendsto_const_nhds.dist (h _ w (p.shift u) (l w))).eventually_lt_const ((dist_inf_inf ..).trans_lt ?_)
    rw [rep_top, ← τ.chart (l w), q.chart_apply, sim, dist_self, add_zero]; exact y u
  · rw [← K.rk_eq p w.coe_nonneg (l w)]; exact ((continuous_rk.tendsto _).comp (h _ w p (l w))).congr fun _ => (t.rk_eq _).trans (rank_rep_of_injective (τ.inj (l w)) _)
  · simp only [τ.dist_emb (l w), τ.emb_inf (l w)]
    exact zero (h _ w (p.sup q) (l w)) ((h _ w p (l w)).inf_nhds (h _ w q (l w))) (by rw [K.sup _ p q, inf_inf_distrib_right])
  · have k := i.le.trans (l w')
    simp only [τ.dist_emb k, τ.emb_preimg k i (l w')]
    exact zero (h _ w p k) ((h _ w' p (l w')).inf_nhds tendsto_const_nhds) (by rw [inf_assoc, inf_eq_right.2 (σ.T_mono _ (NNReal.coe_le_coe.2 i.le))])

theorem HasKernels.exists_kernels : ∃ κ : Kernels ι A τ.T, ∀ ψ, κ.IsBump ψ ↔ IsModelBumpKernel σ K.K ψ := by
  obtain ⟨κ, h⟩ := H.exists_tendsto τ
  have key {ψ} (p : IsProfile ψ) {w : ℝ≥0} {k : ℕ} (l : w ≤ k) (a) :
      (∃ Y, IsSubbundle Y ∧ Tendsto (fun n => distance (κ.K ψ w n) Y) atTop (𝓝 0) ∧ Statement.height Y ≤ a) ↔
        Bdl (K.K k ψ ⊓ σ.T k w) ∧ ht (K.K k ψ ⊓ σ.T k w) ≤ a := by
    simp only [τ.dist_emb l, ← tendsto_iff_dist_tendsto_zero]
    refine ⟨fun ⟨Y, s, e, b⟩ => ?_, fun ⟨b, e⟩ => ?_⟩
    · rw [tendsto_nhds_unique (h p l) e, τ.ht_emb l Y H.keeps s]; exact ⟨H.keeps.bdl _, b⟩
    obtain ⟨X, x⟩ := H.bdl k w p b
    obtain ⟨Y, s, y⟩ := exists_sat_eq t X
    have s := subbundle_iff.2 (s.back fun i : Fin k => ι.map (τ.m w i))
    refine ⟨_, s, ?_⟩
    rw [← τ.ht_emb l _ H.keeps s, τ.emb_back l, y, x, inf_right_idem]; exact ⟨h p l, e⟩
  exact ⟨κ, fun ψ => ⟨fun ⟨p, a, b, c, d, e⟩ => ⟨p, a, b, c, d, fun h q u k w l => (key ((p.shift u).smul q.le) (w := ⟨w, l.1⟩) l.2 _).1 (e h q u _)⟩,
    fun ⟨p, a, b, c, d, e⟩ => ⟨p, a, b, c, d, fun h q u w => (key ((p.shift u).smul q.le) (Nat.le_ceil w) _).2 (e h q u _ w ⟨w.2, Nat.le_ceil w⟩)⟩⟩⟩

end GaussianFoundations.Cat.Frames
