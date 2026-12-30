-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.DirectLimitDegrees
import GaussianModel.Foundations.Limit.Extensions
import GaussianModel.Foundations.Limit.LimitModel

noncomputable section
namespace GaussianFoundations.Limit
open Filter Lin.Sub Equiv
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {F G : Finset Site} {S A : Set Site}

/-- `(cell.permCongr (g.prodCongr (.refl _))).toEmbedding`, as used in `Limit.on_lift`, `Limit.lift_cell`. -/
def lift (g : Perm Site) : Site ↪ Site := (cell.permCongr (g.prodCongr (.refl _))).toEmbedding

@[simp] theorem lift_cell (g p) : lift g (cell p) = cell (g p.1, p.2) := by simp [lift, Prod.map]

theorem on_lift (g : Perm Site) (x : On (dom F) X) : On (dom (F.image g)) (along (lift g) X) := on_along x (cell.surjective.forall.2 (by simp))
theorem on_plain (F) (X : L.Sub ι) : On (dom F) (along plain X) := on_along (on_univ X) (by simp)

namespace Constant
variable (E : Constant L)

private theorem exists_move (g : Perm Site) : ∃ θ : Emb E.Direct E.Direct, ∀ {ι : Type} [Finite ι] {F} {X : L.Sub ι},
    On (dom F) X → θ (E.π X) = E.π (along (lift g) X) := E.exists_emb fun F => by
  refine .comp (along (lift g)) ?_ (E.induces F).bot (E.induces F).top (on_lift g)
  rw [E.along_lo (σ := g) (by simp), E.along_hi (σ := g) (by simp)]; exact E.induces _

instance : Sited E.Direct where
  perm g := (E.exists_move g).choose
  perm_one Y := by
    obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
    rw [(E.exists_move _).choose_spec x, along_self x (cell.surjective.forall.2 (by simp))]
  perm_mul g h Y := by
    obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
    rw [(E.exists_move _).choose_spec x, (E.exists_move _).choose_spec x, (E.exists_move _).choose_spec (on_lift h x),
      along_along (w := lift (g * h)) x (cell.surjective.forall.2 (by simp))]
  exists_fixed Y := by
    obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
    obtain ⟨A, a, o⟩ := exists_on X
    refine ⟨_, a.image owner, fun g f => ?_⟩
    rw [(E.exists_move _).choose_spec x, along_self o (cell.surjective.forall.2 fun p m => by simp [f p.1 ⟨_, m, block_index_cell p⟩])]

theorem perm_π (g) (x : On (dom F) X) : perm g (E.π X) = E.π (along (lift g) X) := (E.exists_move g).choose_spec x

theorem on_π (x : On (dom F) X) (o : On (owner ⁻¹' S) X) : On S (E.π X) := by
  obtain ⟨A, l, a, o⟩ := On.exists_countable o
  refine ⟨_, Set.image_subset_iff.2 l, a.image owner, fun g f => ?_⟩
  rw [E.perm_π g x, along_self o (cell.surjective.forall.2 fun p m => by simp [f p.1 ⟨_, m, block_index_cell p⟩])]

variable {E} in
protected theorem At.perm {Y} (h : E.At F X Y) (g : Perm Site) : E.At (F.image g) (along (lift g) X) (perm g Y) :=
  ⟨on_lift g h.mem, by simpa [E.along_lo (σ := g)] using (along (lift g)).mono h.ge,
    by simpa [E.along_hi (σ := g)] using (along (lift g)).mono h.le, by rw [← E.perm_π g h.mem, h.eq]⟩

instance : Invariant E.Direct where
  bdl_perm g Y := by obtain ⟨F, X, h⟩ := E.exists_at Y; rw [(h.perm g).bundle_iff_bundle, h.bundle_iff_bundle]; exact bundle_along.2
  ht_perm g Y b := by
    obtain ⟨F, X, h⟩ := E.exists_at Y
    rw [h.bundle_iff_bundle] at b; rw [(h.perm g).ht_eq (bundle_along.2 b), h.ht_eq b, ht_along b, E.mass_image (u := lift g) (by simp)]
  vol_perm g D Y := by
    obtain ⟨F, X, h⟩ := E.exists_at Y
    refine ((h.perm g).volume_eq D).trans (.trans ?_ (h.volume_eq D).symm)
    rw [E.mass_image (u := lift g) (by simp), ← E.along_lo (u := lift g) (by simp), ← Lax.map_pow, vol_along, vol_along]

/-- Construction for direct limit sites used in `Limit.Constant.keeps_ext`, `Limit.Constant.natural_ext`. -/
def ext : Ext L E.Direct where
  toHom := .mk' (fun X => E.π (along plain X)) (fun X Y => by simpa using (E.induces ∅).inf (on_plain _ X) (on_plain _ Y))
    (fun f X => by simpa using (E.induces ∅).map f (on_plain _ X)) fun f X => by simpa using (E.induces ∅).comap f (on_plain _ X)
  rk_eq X := by simpa [Hom.mk'] using (E.at_empty (on_plain _ X)).rk_eq
  bdl_iff := (E.at_empty (on_plain ..)).bundle_iff_bundle.trans bundle_along
  ht_eq b := ((E.at_empty (on_plain ..)).ht_eq (bundle_along.2 b)).trans (by simp [ht_along b])
  div := .id
  div_sup _ _ := rfl
  divisorDegree_div _ := rfl
  vol_eq D X := ((E.at_empty (on_plain _ X)).volume_eq D).trans (by simp [vol_bot])
  map_perm g X := .trans (congrArg E.π <| by
    rw [perm_eq_along, along_along (w := plain.trans (lift g)) (on_univ X) (by simp), along_along (w := plain.trans (lift g)) (on_univ X) (by simp)])
    (E.perm_π g (on_plain ∅ X)).symm

theorem keeps_ext : E.ext.Keeps := fun _ _ D _ _ _ R' R p h => (E.at_empty (on_plain _ R')).bound (D := D) (E.at_empty (on_plain _ R)) p fun X b => by
  obtain ⟨g, e⟩ := exists_perm_eq plain (R'.prod R)
  simp only [Lax.map_prod, Lin.Sub.prod_inj] at e
  obtain ⟨X, rfl⟩ : ∃ Y, perm g Y = X := ⟨_, perm_perm_inv g X⟩
  rw [subbundle_perm_iff] at b; simpa [e, deg_perm, b] using h X b

/-- Structure for direct limit sites with fields `sites`, `blocks`. See `Limit.Constant.Over.toAt`. -/
structure Over (A : Set Site) (F : Finset Site) (X : L.Sub ι) (Y : E.Direct.Sub ι) : Prop extends E.At F X Y where
  sites : On A X
  blocks : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A

variable {E} {Y Y' : E.Direct.Sub ι}

theorem exists_over (o : On S Y) (l : S ⊆ A) (i : (A \ S).Infinite) : ∃ F X, E.Over (owner ⁻¹' A) F X Y := by
  obtain ⟨F, X, h⟩ := E.exists_at Y
  obtain ⟨C, c, x⟩ := exists_on X
  obtain ⟨T, m, t, o⟩ := On.exists_countable o
  obtain ⟨g, f, r⟩ := exists_into t ((c.image owner).union F.countable_toSet) (i.mono (Set.sdiff_subset_sdiff_right m))
  replace r := Set.image_subset_iff.1 (r.trans (show _ ⊆ A by grind))
  exact ⟨_, _, On.fixed o f ▸ h.perm g, on_along x (cell.surjective.forall.2 fun p m => by simpa using r (.inl ⟨_, m, rfl⟩)),
    Finset.forall_mem_image.2 fun s m _ => by simpa using r (.inr m)⟩

theorem exists_over₂ (o' : On S Y') (o : On S Y) (l : S ⊆ A) (i : (A \ S).Infinite) :
    ∃ F X' X, E.Over (owner ⁻¹' A) F X' Y' ∧ E.Over (owner ⁻¹' A) F X Y := by
  obtain ⟨F, _, h', x', f⟩ := exists_over o' l i; obtain ⟨G, _, h, x, g⟩ := exists_over o l i
  have k := Finset.forall_mem_union.2 ⟨f, g⟩
  exact ⟨F ∪ G, _, _, ⟨h'.up (by simp), mem_ind (E.on_lo k) (E.on_hi k) x', k⟩, h.up (by simp), mem_ind (E.on_lo k) (E.on_hi k) x, k⟩

namespace Over
variable {U : L.Sub κ} {V : E.Direct.Sub κ} (h : E.Over A F X Y) (k : E.Over Aᶜ G U V)
include h k

theorem tens : E.At (F ∪ G) ((E.lo (F ∪ G)).pow _ ⊔ X.tens U) (Y.tens V) := by
  have t := E.times h.blocks k.blocks; have i := E.induces (F ∪ G); have := i.bot
  have f : F ⊆ F ∪ G := by simp
  have g : G ⊆ F ∪ G := by simp
  have := on_dom h.mem f; have := on_dom k.mem g; have := on_dom (E.induces F).top f; have := on_dom (E.induces G).top g
  have e : (E.hi (F ∪ G)).pow (ι × κ) = ((E.hi F).pow ι).tens ((E.hi G).pow κ) := by rw [Times.pow_tens, t.top]
  refine ⟨by in_class, le_sup_left, sup_le i.pow_le (e ▸ tens_mono h.le k.le), ?_⟩
  have key {ι α μ : Type} [Finite ι] [Finite α] [Finite μ] {F X} {Y : E.Direct.Sub ι} (h : E.At F X Y) (f : α → Mat μ ι) :
      (inter fun a => Y.comap (f a)) = E.π (inter fun a => X.comap (f a)) := by
    rw [(E.induces F).inter (fun _ => (On _).comap h.mem) fun _ => (pow_le_comap ..).trans (Lin.Sub.comap_mono _ h.ge)]
    simp only [(E.induces F).comap _ h.mem h.ge, h.eq]
  rw [t.bot_sup_tens h.ge h.le k.ge k.le, i.inf (by in_class) (by in_class) le_sup_left, i.bot_sup (by in_class), i.bot_sup (by in_class),
    show Y.tens V = E.π (X.left κ) ⊓ E.π (U.right ι) from congrArg₂ _ (key h.toAt _) (key k.toAt _),
    ← i.inf_top (X := X.left κ) (by in_class), ← i.inf_top (X := U.right ι) (by in_class), e, ← tens_top, ← top_tens, ← tens_inf, ← tens_inf]
  simp [h.le, k.le]

theorem rk_tens : rk (Y.tens V) = rk Y * rk V := by
  have t := E.times h.blocks k.blocks; have := t.b; have := t.b'; have := h.sites; have := k.sites
  have r := rk_sup_add_inf ((E.lo (F ∪ G)).pow _) (X.tens U)
  rw [t.bot_inf_tens h.ge h.le k.ge k.le, rk_tens_sup_tens (by indep) (by indep) (by indep) h.ge k.ge, GaussianFoundations.rk_tens (by indep), ← h.rk_eq, ← k.rk_eq] at r
  have m : E.mass (F ∪ G) = E.mass F * E.mass G := t.size
  exact mul_left_cancel₀ (E.mass_pos (F ∪ G)).ne' (by linear_combination (h.tens k).rk_eq + r - rk Y * rk V * m)

theorem deg_tens (D : ι → L.Div) (D' : κ → L.Div) (a : Bdl X) (b : Bdl U) :
    deg (L := E.Direct) (fun p => (D p.1 + D' p.2 : L.Div)) (Y.tens V) = rk V * deg (L := E.Direct) D Y + rk Y * deg (L := E.Direct) D' V := by
  have t := E.times h.blocks k.blocks; have := t.b; have := t.b'; have := h.sites; have := k.sites
  have r := (twisted_slopes_add_of_indep D D' ⟨E.finiteHeight_lo_pow, a, h.ge⟩ ⟨E.finiteHeight_lo_pow, b, k.ge⟩).degree_eq
  rw [← t.bot_inf_tens h.ge h.le k.ge k.le, ← t.deg_bot_sup h.ge h.le k.ge k.le D D' h.sites k.sites a b (Bdl.tens a b) inf_le_right le_rfl,
    ← (h.tens k).deg_eq _ (Bdl.sup E.finiteHeight_lo_pow (Bdl.tens a b)), ← h.deg_eq D a, ← k.deg_eq D' b, ← h.rk_eq, ← k.rk_eq,
    show E.mass (F ∪ G) = E.mass F * E.mass G from t.size] at r
  exact mul_left_cancel₀ (mul_pos (E.mass_pos F) (E.mass_pos G)).ne' (r.trans (by ring))

variable {X' U' V'} (h' : E.Over A F X' Y') (k' : E.Over Aᶜ G U' V') (D : ι → L.Div) (D' : κ → L.Div) (p : IsSubbundlePair X' X) (q : IsSubbundlePair U' U)
include h' k' p q

private theorem span : E.At (F ∪ G) ((E.lo (F ∪ G)).pow _ ⊔ (X'.tens U ⊔ X.tens U')) (Y'.tens V ⊔ Y.tens V') ∧
    (E.lo (F ∪ G)).pow _ ⊓ X.tens U ≤ X'.tens U ⊔ X.tens U' ∧ letI d := deg fun p : ι × κ => D p.1 + D' p.2
    d ((E.lo (F ∪ G)).pow _ ⊔ X.tens U) - d ((E.lo (F ∪ G)).pow _ ⊔ (X'.tens U ⊔ X.tens U')) = d (X.tens U) - d (X'.tens U ⊔ X.tens U') := by
  have t := E.times h.blocks k.blocks
  have low := (t.bot_inf_tens h.ge h.le k.ge k.le).trans_le (sup_le_sup (tens_mono h'.ge le_rfl) (tens_mono le_rfl k'.ge))
  have d {Z} := t.deg_bot_sup (Z := Z) h.ge h.le k.ge k.le D D' h.sites k.sites p.2 q.2
  refine ⟨by rw [sup_sup_distrib_left]; exact (h'.tens k).sup (h.tens k'), low, ?_⟩
  linear_combination d (Bdl.tens p.2 q.2) inf_le_right le_rfl -
    d (Bdl.sup (Bdl.tens p.1 q.2) (Bdl.tens p.2 q.1)) low (sup_le (tens_mono p.3 le_rfl) (tens_mono le_rfl q.3))

theorem deg_span : letI d := deg (L := E.Direct) fun p : ι × κ => (D p.1 + D' p.2 : L.Div)
    d (Y'.tens V ⊔ Y.tens V') = d (Y'.tens V) + d (Y.tens V') - d (Y'.tens V') := by
  obtain ⟨s, -, d⟩ := span h k h' k' D D' p q
  have r := twisted_slopes_add_of_indep D D' p q (On.indep_compl ((On _).prod h'.sites h.sites) ((On _).prod k'.sites k.sites))
  have e := r.degree_eq
  have e₁ := (h.tens k).deg_eq (fun p => D p.1 + D' p.2) (Bdl.sup E.finiteHeight_lo_pow r.pair.2)
  rw [show rk X - rk X' = E.mass F * (rk Y - rk Y') by linear_combination h'.rk_eq - h.rk_eq,
    show rk U - rk U' = E.mass G * (rk V - rk V') by linear_combination k'.rk_eq - k.rk_eq] at e
  have m : E.mass (F ∪ G) = E.mass F * E.mass G := (E.times h.blocks k.blocks).size
  rw [h.deg_tens k D D' p.2 q.2, m] at e₁
  refine mul_left_cancel₀ (E.mass_pos (F ∪ G)).ne' ((s.deg_eq _ (Bdl.sup E.finiteHeight_lo_pow r.pair.1)).trans ?_)
  rw [m, h'.deg_tens k D D' p.1 q.2, h.deg_tens k' D D' p.2 q.1, h'.deg_tens k' D D' p.1 q.1]
  linear_combination -d - e - e₁ + E.mass G * (rk V - rk V') * (h.deg_eq D p.2 - h'.deg_eq D p.1) +
    E.mass F * (rk Y - rk Y') * (k.deg_eq D' q.2 - k'.deg_eq D' q.1)

theorem slopes {a b m m'} (e : SlopesNear (L := E.Direct) D Y' Y a m) (e' : SlopesNear (L := E.Direct) D' V' V b m') :
    SlopesNear (L := E.Direct) (fun p => (D p.1 + D' p.2 : L.Div)) (Y'.tens V ⊔ Y.tens V') (Y.tens V) (a + b)
      ((rk V - rk V') * m + (rk Y - rk Y') * m') := by
  obtain ⟨s, low, d⟩ := span h k h' k' D D' p q
  have r := (twisted_slopes_add_of_indep D D' p q (On.indep_compl ((On _).prod h'.sites h.sites) ((On _).prod k'.sites k.sites))).pair
  refine (s.slopesNear_iff (h.tens k) (HarderNarasimhanLattice.Pair.sup (.refl E.finiteHeight_lo_pow) r)).2 fun Z c l l' => ?_
  have key := (PreModel₂.slopes_tens D D' h'.sites h.sites k'.sites k.sites p.1 p.2 q.1 q.2 p.3 q.3).2 _ _ _ _ ((h'.slopesNear_iff h.toAt p).1 e)
    ((k'.slopesNear_iff k.toAt q).1 e') _ (Bdl.inf c r.2) (le_inf (le_sup_right.trans l) r.3) inf_le_right
  have e := deg_sup_add_inf (fun p => D p.1 + D' p.2) c r.2; have r₁ := rk_sup_add_inf Z (X.tens U)
  have r₂ := rk_sup_add_inf ((E.lo (F ∪ G)).pow _) (X.tens U); have r₃ := rk_sup_add_inf ((E.lo (F ∪ G)).pow _) (X'.tens U ⊔ X.tens U')
  rw [(sup_le l' le_sup_right).antisymm (sup_le_sup_right (le_sup_left.trans l) _)] at e r₁
  rw [(inf_le_inf_left _ r.3).antisymm (le_inf inf_le_left low)] at r₃
  rw [show E.mass (F ∪ G) = E.mass F * E.mass G from (E.times h.blocks k.blocks).size]
  linear_combination key + e + d + (a + b) * (r₁ - r₂ + r₃) + E.mass F * m * (k'.rk_eq - k.rk_eq) + E.mass G * m' * (h'.rk_eq - h.rk_eq)

end Over

instance : Tensor E.Direct where
  rk_tens x y := by
    obtain ⟨_, _, A, -, x, -, y, l, l', i, j⟩ := exists_room x x y y
    obtain ⟨_, _, h⟩ := exists_over x l i; obtain ⟨_, _, k⟩ := exists_over y l' j
    exact h.rk_tens k

instance : PreModel₂ E.Direct where
  exists_packing ι _ _ := let ⟨_, p, n⟩ := World.exists_packing (L := L) ι; ⟨_, p.hom E.ext.toHom, E.ext.neutral_iff.2 n⟩
  deg_tens D D' _ _ _ x y a b := by
    obtain ⟨_, _, A, -, x, -, y, l, l', i, j⟩ := exists_room x x y y
    obtain ⟨_, _, h⟩ := exists_over x l i; obtain ⟨_, _, k⟩ := exists_over y l' j
    exact h.deg_tens k D D' (h.bundle_iff_bundle.1 a) (k.bundle_iff_bundle.1 b)
  slopes_tens {ι κ _ _} D D' _ Y' Y V' V x' x y' y a' a b' b p q := by
    obtain ⟨_, _, A, x', x, y', y, l, l', i, j⟩ := exists_room x' x y' y
    obtain ⟨F, X', X, h', h⟩ := exists_over₂ x' x l i; obtain ⟨G, U', U, k', k⟩ := exists_over₂ y' y l' j
    replace p : IsSubbundlePair X' X := ⟨h'.bundle_iff_bundle.1 a', h.bundle_iff_bundle.1 a, (h'.le_iff h.toAt).2 p⟩
    replace q : IsSubbundlePair U' U := ⟨k'.bundle_iff_bundle.1 b', k.bundle_iff_bundle.1 b, (k'.le_iff k.toAt).2 q⟩
    exact ⟨h.deg_span k h' k' D D' p q, fun _ _ _ _ => h.slopes k h' k' D D' p q⟩

end Constant
end GaussianFoundations.Limit
