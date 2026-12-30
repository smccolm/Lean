-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.RatiosOfOrders
import GaussianModel.Foundations.MovingDivisors.Basic
import GaussianModel.Foundations.Curve.PurePlaces

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory
variable {L : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

theorem Graphs.excess_map_layer [Tensor L] {S} {A A' : L.Sub α} {X : L.Sub ι} {M : L.Sub (α × ι)} (o : On S A) (o' : On S A') (oX : On Sᶜ X)
    (l : A ≤ A') (m : M ≤ A'.left ι) {δ δ' : ℝ} (p : 0 ≤ δ') (h : exc M (A.left ι ⊔ X.right α) ≤ δ)
    (h' : (rk A' - rk A) * rk X - δ' ≤ exc M (A.left ι)) (f : Mat ι κ) :
    |(rk A' - rk A) * rk (X.map f) - exc (M.map (f.right α)) (A.left κ)| ≤ δ + δ' := by
  have r {ι : Type} [Finite ι] {X : L.Sub ι} (oX : On Sᶜ X) : exc (A'.tens X) (A.left ι) = (rk A' - rk A) * rk X := by
    have := left_mono (κ := ι) l
    rw [excess_eq_rank_sub_rank_inf₂, show A'.tens X ⊓ A.left ι = A.tens X by unfold tens; order, rk_tens ⟨S, o, oX⟩, rk_tens ⟨S, o', oX⟩, sub_mul]
  have h1 : exc M (A'.tens X ⊔ A.left ι) ≤ δ := by
    rwa [tens, inf_sup_assoc_of_le _ (left_mono l), excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 m, ← excess_eq_rank_sub_rank_inf₂, sup_comm]
  have h2 : exc (A'.tens X) (M ⊔ A.left ι) ≤ δ + δ' := by
    have := r oX; unfold exc at *; rw [sup_left_comm]; linarith
  have k (U V : L.Sub (α × ι)) : exc (U.map (f.right α)) (A.left κ) ≤ exc (V.map (f.right α)) (A.left κ) + exc U (V ⊔ A.left ι) := by
    have a := excess_triangle₄ (U.map (f.right α)) ((V ⊔ A.left ι).map (f.right α)) (A.left κ)
    have b := excess_sup_le₂ (V.map (f.right α)) ((A.left ι).map (f.right α)) (A.left κ)
    rw [← Lin.Sub.map_sup, show exc ((A.left ι).map (f.right α)) (A.left κ) = 0 from
      excess_eq_zero₂.2 (map_le_iff.2 (left_le_comap A f))] at b
    linarith [excess_map_le₃ (f.right α) U (V ⊔ A.left ι)]
  rw [← r ((On _).map oX), tens_map ⟨S, o', oX⟩, abs_le]
  constructor <;> linarith [k M (A'.tens X), k (A'.tens X) M]

namespace Curve
variable [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z)

/-- Construction for single sheet used in `Curve.isShift`, `Curve.one_ratio`. -/
abbrev trExpr (u : Z) : PartialRankEmbedding c.Expr L := (c.tr u).restrict fun _ _ _ => c.alg_of_expr

theorem isShift (u : Z) : IsShift (c.trExpr u) where
  bdl := c.isBundle_of_expr
  isBundleCondition h := c.isBundle_of_expr (c.expr_tr u h)
  copy g _ h := ⟨Constants.expr_perm g h, by simp⟩
  packing ι _ _ := let ⟨Φ, p, h⟩ := c.C.ample.packing ι; ⟨Φ, p, c.C.neutral h, Constants.expr_const h, c.tr_const h⟩

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c]

theorem Point.Pure.rk_map_near {c : Curve L Z} [MovingDivisors c] {y : c.Point} {v s} (p : y.Pure v s) {𝒟 : Set c.Div} (good : ∀ u : Z, ∀ D ∈ 𝒟, D.Good (u • y))
    {D' D} (m' : D' ∈ 𝒟) (m : D ∈ 𝒟) (l : D' ≤ D) {Y : L.Sub ι} (a : c.Alg Y) (b : Bdl Y) (o : On c.σ.sitesᶜ Y) {k : ℕ} {δ} (δ0 : 0 < δ)
    (hk : D.mass ≤ k) (h1 : H1 ⊥ (sheaf Y) (k - D.mass) < δ) (h2 : H1 ⊥ (sheaf Y) (k - D'.mass) < δ) (thin : D'.layer D Y Y k ≤ δ) (f : Mat ι κ) (u) :
    |(D.mass - D'.mass) * rk ((val v (c.tr u Y)).map f) -
      exc ((c.σ.Γ k (sheaf Y) ⊓ (y (c.tr (u * s) (D'.K k))).left ι).map (f.right _)) ((y (c.tr (u * s) (D.K k))).left κ)| ≤ 3 * δ := by
  set N := c.σ.Γ k (sheaf Y)
  have cN : c.C N := c.σ.const_Γ ..
  have nN := c.C.neutral cN
  have aN := c.alg_of_const cN
  let V (D : c.Div) (τ : Z) := y (c.tr τ (D.K k))
  have nV D τ : Neutral (V D τ) := y.neutral _
  have dom := c.σ.dom_sheaf (c.reg_of_alg a) o
  have rr {D} (m : D ∈ 𝒟) τ : exc N ((V D τ).left ι) ∈ Set.Icc (rk Y * D.mass - H1 ⊥ (sheaf Y) (k - D.mass)) (rk Y * D.mass) := by
    have h := c.σ.vanLaws.excess_le_lenMod dom (D.regular (τ • y)) k
    have h' := c.σ.vanLaws.lenMod_le dom (D.regular (τ • y)) k
    rw [← (good τ D m).apply_K, lenMod_sheaf (.of_forall (D.nonneg _)) b, (good τ D m).mass_eq] at h h'
    exact ⟨sub_le_iff_le_add.2 h', h⟩
  have d {D} (m : D ∈ 𝒟) : y.Dom (D.K k) := (good 1 D m).dom k
  have ex {ι : Type} [Finite ι] {X Y : L.Sub ι} (h : Neutral X) (h' : Neutral Y) : exc (val v X) (val v Y) = exc X Y := by
    simp only [exc, ← val_sup v h h', Spec.rk_eq]
  have le : V D (u * s) ≤ V D' (u * s) := y.emb.mono (y.dom_tr _ (d m)) (y.dom_tr _ (d m')) ((c.tr _).mono (D.alg_K k) (D'.alg_K k) (Div.K_anti l k))
  have r : rk (val v (V D' (u * s))) - rk (val v (V D (u * s))) = D.mass - D'.mass := by
    simp [V, d m, d m', Div.rk_K, hk, (Div.mass_mono l).trans hk]
  have := nV D (u * s); have := nV D' (u * s); have := D.alg_K k; have := D'.alg_K k
  have := excess_map_layer (M := val v (N ⊓ (V D' (u * s)).left ι)) (δ := 2 * δ)
    (on_val v (y.on (c.on_tr (u * s) (D.on_K k)))) (on_val v (y.on (c.on_tr (u * s) (D'.on_K k)))) (on_val v (c.on_tr u o))
    ((val v).mono le) (by rw [← Lax.map_left]; exact (val v).mono inf_le_right) δ0.le ?_ ?_ f
  · rw [r, ← val_map v _ (X := N ⊓ _) (by in_class), ← Lax.map_left, ex (by in_class) (Neutral.left (nV ..))] at this; linarith
  ·
    have h3 : exc (N ⊓ (c.tr u (D'.K k)).left ι) ((c.tr u (D.K k)).left ι ⊔ (c.tr u Y).right _) ≤ δ := by
      refine le_of_eq_of_le (.trans ?_ ((c.tr u).exc_apply_apply (X := N ⊓ (D'.K k).left ι) (Y := (D.K k).left ι ⊔ Y.right _) (by in_class) (by in_class))) thin
      simp (disch := in_class) only [PHom.map_inf, PHom.map_sup, PHom.map_left, PHom.map_right, c.tr_const cN]
    have h4 := ((val v).excess_spec_le _ _).trans h3
    rw [val_left_sup_right v ⟨_, c.on_tr u (D.on_K k), c.on_tr u o⟩, p.val_tr u (d m)] at h4
    have h5 : val v (N ⊓ (c.tr u (D'.K k)).left ι) ≤ val v (N ⊓ (V D' (u * s)).left ι) := by
      rw [val_inf v nN (Neutral.left (nV ..)), Lax.map_left, ← p.val_tr u (d m'), ← Lax.map_left]; exact Lax.inf_le ..
    have h6 := ((D'.tr u).exc_sections_mem_Icc₂ (c.reg_of_alg a) b o k).2
    have h7 := (rr m' (u * s)).1
    rw [Div.K_tr, Div.mass_tr] at h6; rw [excess_eq_rank_sub_rank_inf₂] at h6 h7
    refine (excess_triangle₄ _ (val v (N ⊓ (c.tr u (D'.K k)).left ι)) _).trans ?_
    rw [excess_of_ge₂ h5, Spec.rk_eq, Spec.rk_eq]; linarith
  · have h3 := (rr m (u * s)).1
    have h4 := (rr m' (u * s)).2
    rw [excess_eq_rank_sub_rank_inf₂] at h3 h4
    rw [r, ← Lax.map_left, ex (by in_class) (Neutral.left (nV ..)), excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (left_mono (κ := ι) le),
      Spec.rk_eq, rk_tr]; linarith

theorem one_sheet : ∀ᶠ y : c.Point in c.generic, ∀ {v v' s u}, y.Pure v (u * s) → y.Pure v' s →
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y : L.Sub ι}, c.Expr Y → rk ((val v Y).map f) = rk ((val v' (c.tr u Y)).map f) := by
  obtain ⟨𝒟, n, layer⟩ := c.exists_layer
  filter_upwards [c.eventually_smul ((eventually_countable_ball n).2 fun D _ => D.good)] with y good v v' s u p p' ι κ _ _ f Y e
  wlog o : On c.σ.sitesᶜ Y generalizing Y
  · obtain ⟨g, o⟩ := exists_on_compl c.σ.countable Y
    simpa only [tr_perm, val_perm, ← Hom.map_map, Emb.rk_eq] using this (Constants.expr_perm g e) o
  have a := c.alg_of_expr e
  have b := c.isBundle_of_expr e
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨D', m', D, m, l, lt, thin⟩ := layer a b o (ε := ε / 6) (by positivity)
  have μ0 := sub_pos.2 lt
  have δ0 : 0 < ε / 6 * (D.mass - D'.mass) := by positivity
  have t (D : c.Div) := ((tendsto_H1 (bot_le (a := sheaf Y))).comp (tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := -D.mass)))).eventually_lt_const δ0
  obtain ⟨k, h1, h2, hk⟩ := ((t D).and ((t D').and (tendsto_natCast_atTop_atTop.eventually_ge_atTop D.mass))).exists
  simp only [Function.comp, ← sub_eq_add_neg] at h1 h2
  have k1 := p.rk_map_near good m' m l a b o δ0 hk h1 h2 (thin k) f 1
  have k2 := p'.rk_map_near good m' m l a b o δ0 hk h1 h2 (thin k) f u
  rw [one_mul, tr_one] at k1
  rw [abs_le] at k1 k2
  rw [Real.dist_eq, abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ μ0 <;> linarith [k1.1, k1.2, k2.1, k2.2]

theorem one_ratio : ∀ᶠ y : c.Point in c.generic, ∀ {v v' s u}, y.Pure v (u * s) → y.Pure v' s → ∀ {J J' t}, Twin (c.trExpr u) J J' →
    Crosses J t v → Crosses J' t v' → ∃ r > 0, (∀ b, tail J v (r * b) = tail J' v' b) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, c.Alg X → ∀ b, tailOf f X v (r * b) = tailOf f (c.tr u X) v' b := by
  filter_upwards [c.one_sheet] with y h v v' s u p p' J J' t w x x'
  obtain ⟨r, r0, e⟩ := (c.isShift u).exists_ratio (by
    rintro _ _ _ _ ⟨_, _, Y, f, e, rfl, rfl⟩
    rw [share_map _ _ (c.isBundle_of_expr e), share_map _ _ ((c.isShift u).isBundleCondition e), h p p' f e]; rfl) w x x'
  refine ⟨r, r0, e w, fun f X a b => ?_⟩
  obtain ⟨Y, m, l⟩ := Class.closure_iff_seq.1 a
  refine tendsto_nhds_unique ((((continuous_tailOf f v _).tendsto _).comp l).congr fun n => ?_)
    (((continuous_tailOf f v' _).tendsto _).comp (((c.tr u).tendsto_iff (.of_forall fun n => c.alg_of_expr (m n)) a).2 l))
  simp only [Function.comp, tailOf_eq f (c.isBundle_of_expr (m n)), tailOf_eq f (c.isBundle_of_expr (c.expr_tr u (m n)))]
  exact e ⟨_, _, _, f, m n, rfl, rfl⟩ b

end Curve
end GaussianFoundations
