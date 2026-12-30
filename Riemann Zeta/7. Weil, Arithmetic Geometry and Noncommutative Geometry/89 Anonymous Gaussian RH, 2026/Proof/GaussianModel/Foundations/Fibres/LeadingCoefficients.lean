-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Fibres.Defs
import GaussianModel.Foundations.Fibres.PlacesAsConstants
import GaussianModel.Foundations.Fibres.Words

noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset MeasureTheory Equiv
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {P β : Type} {T : Set Site} {g : P → Perm Site}

/-- `∃ z, X = c.A z ∨ ∃ y : c.Point, X = y (c.A z)`, as used in `Fibres.leading`, `Fibres.Letter.on`. -/
def Letter (c : Curve L Z) (X : L.Sub Unit) : Prop := ∃ z, X = c.A z ∨ ∃ y : c.Point, X = y (c.A z)

section
variable {X : L.Sub Unit} (h : Letter c X)
include h

theorem Letter.on (o : ∀ z, On T (c.A z)) : On T X := by obtain ⟨z, rfl | ⟨y, rfl⟩⟩ := h; exacts [o z, y.on (o z)]
theorem Letter.alg : c.Alg X := by obtain ⟨z, rfl | ⟨y, rfl⟩⟩ := h; exacts [c.alg_code z, c.alg_of_const (y.const _)]
theorem Letter.isBundle_subspace : Bdl X := by obtain ⟨z, rfl | ⟨y, rfl⟩⟩ := h <;> simp

theorem Letter.far {x : c.Point} {v} (d : x.Dom X) (n : ¬x.Near v) : rk (c.A 1) + c.gap / 4 ≤ rk (val v (x (c.A 1)) ⊔ val v X) := by
  suffices rk X = rk (c.A 1) ∧ c.gap / 2 ≤ dist (val v X) (val v (x (c.A 1))) by
    rw [rk_sup_eq_dist, Spec.rk_eq, Spec.rk_eq, x.emb.rk_eq (x.dom_code 1), dist_comm]; linarith
  obtain ⟨z, rfl | ⟨y, rfl⟩⟩ := h
  · exact ⟨c.rk_code z, not_lt.1 fun h => n ⟨_, _, h⟩⟩
  · rw [c.dist_val_const v (y.const _) (x.const _), ← x.map_const (y.const _), x.emb.dist_eq d (x.dom_code 1), x.emb.rk_eq d, dist_comm]
    exact ⟨(y.emb.rk_eq (y.dom_code z)).trans (c.rk_code z), (half_le_self c.gap_pos.le).trans (c.gap_le 1 (y.const _))⟩

end

theorem off_copy {τ : Sections c.C c.A} {X : L.Sub Unit} {g : Perm Site} (r : c.Reg X) (b : Bdl X) (o : On T X)
    (d : Disjoint τ.sites (g '' T)) : Off τ (perm g X) := ⟨c.C.regular_perm g r, (subbundle_perm_iff g).2 b, On.compl (On.image o g) d⟩

theorem image_finsetSup {ι : Type} [Finite ι] (v : L.Place) (s : Finset β) {Y : β → L.Sub ι} (b : ∀ a, Bdl (Y a)) :
    Places.image v (s.sup fun a => sheaf (Y a)) = s.sup fun a => val v (Y a) := by
  induction s using Finset.cons_induction <;> simp [*]

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c] [Fintype P] [DecidableEq P] [Fintype β] {B : β → Finset P} {j : ℕ}
  {X : P → L.Sub Unit} (cp : Copies c.σ.sites T g) (o : ∀ z, On T (c.A z)) (hX : ∀ p, Letter c (X p))
  (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (hj : ∀ i, #(B i) = j)
include cp o hX hB hj

theorem words_full {τ : Sections c.C c.A} (d : ∀ p, Disjoint τ.sites (g p '' T)) {J} (r : c.Regular J) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (1 - Fintype.card β * (1 - binTail (rk (c.A 1) + c.gap / 4) j K)) * ∫ v, J v ≤
      exc (wordSpan B K (fun s => (s.inf fun p => perm (g p) (c.A 1)).pow (Fin k)) fun t => sec τ k (t.inf fun p => perm (g p) (X p)))
        (τ.van k J) + ε := by
  have e : ∀ᶠ x in c.generic, (∀ p, x.Dom (X p)) ∧ (∀ p, x.Dom (perm (g p) (c.A 1))) ∧ (∀ k, x.Dom (τ.van k J)) ∧
      ∀ k (t : Finset P), x.Dom (sec τ k (t.inf fun p => perm (g p) (X p))) := by
    simp only [eventually_and, eventually_countable_forall]
    exact ⟨fun p => c.eventually_dom (hX p).alg, fun p => c.eventually_dom (by simp),
      fun k => c.eventually_dom (c.alg_of_const (τ.vanLaws.const ..)), fun k t => c.eventually_dom (c.alg_of_const (const_sec ..))⟩
  obtain ⟨x, ⟨dX, dA, dV, dS⟩, near⟩ := (e.and (c.regular_near r)).exists
  set a := fun p => perm (g p) (x (c.A 1))
  set b := fun p => perm (g p) (X p)
  have oa p : On (g p '' T) (a p) := On.image (x.on (o 1)) _
  have ob p : On (g p '' T) (b p) := On.image ((hX p).on o) _
  have ca p : c.C (a p) := c.const_perm.2 (x.const _)
  have ab p : c.Alg (b p) := c.alg_perm.2 (hX p).alg
  have fa (s : Finset P) : Off τ (s.inf a) := Class.finsetInf _ fun p _ => Off.const (ca p) (On.compl (oa p) (d p))
  have fb (s : Finset P) : Off τ (s.inf b) := Class.finsetInf _ fun p _ => off_copy (c.reg_of_alg (hX p).alg) (hX p).isBundle_subspace ((hX p).on o) (d p)
  have f (w : Finset P × Finset P) := Class.inf _ (fa w.1) (fb w.2)
  filter_upwards [lenMod_le_excess_add (s := level B K) (fun w _ => f w) r hε] with k h
  refine le_trans ?_ (h.trans_eq ?_)
  · obtain ⟨_, -, t⟩ := r
    refine (le_lenMod t.integrable t.nonneg (θ := Fintype.card β * (1 - binTail (rk (c.A 1) + c.gap / 4) j K))
      (near.mono fun v z n => ?_)).trans_eq' (by simp)
    refine (corank_wordSpan_le (k := K) cp.pairwise (fun p => on_val v (oa p)) (fun p => on_val v (ob p)) hB hj
      (add_nonneg (rk_nonneg _) (by linarith [c.gap_pos])) fun p => ?_).trans_eq' ?_
    · simpa only [a, b, val_perm, ← Hom.map_sup, Emb.rk_eq] using (hX p).far (dX p) (mt z n)
    rw [share, image_finsetSup v _ fun w => (f w).2.1, corank, wordSpan]
    congr 2; refine sup_congr rfl fun w m => ?_
    have i : Indep (w.1.inf a) (w.2.inf b) := .finsetInf fun p hp => .symm <| .finsetInf fun q hq =>
      On.indep (ob q) (oa p) (cp.pairwise ((mem_level.1 m).1.symm.forall_ne_finset hq hp))
    have aa p := c.alg_of_const (ca p)
    simp only [← c.place_apply]
    rw [PPoint.map_inf_of_indep _ (by in_class) (by in_class) i, PPoint.map_finsetInf _ aa fun p q n => On.indep (oa p) (oa q) (cp.pairwise n),
      PPoint.map_finsetInf _ ab fun p q n => On.indep (ob p) (ob q) (cp.pairwise n)]
  · rw [wordSpan, eq_comm, ← x.emb.exc_apply_apply (by in_class) (dV k), x.map_const (τ.vanLaws.const ..), x.emb.map_finsetSup (by intros; in_class)]
    congr 2; refine sup_congr rfl fun w _ => ?_
    rw [x.emb.map_inf (by in_class) (dS ..), x.map_const (const_sec ..), x.emb.map_pow (by in_class), x.emb.map_finsetInf fun p _ => dA p,
      sec_inf (fa _) (fb _), sec_const (X := w.1.inf a) (Class.finsetInf _ fun p _ => ca p) (fa _).2.2]
    simp only [x.map_perm, a]

theorem leading (cT : T.Countable) (K n : ℕ) {h w₀ : ℝ} {w : ℕ} (h0 : 0 ≤ h) (big : Fintype.card P * h ≤ w₀) (l : w₀ ≤ w) (v : L.Place) :
    corank (val v (c.σ.T w w₀) ⊔
      val v (wordSpan B K (fun s => sec c.σ w (s.inf fun p => perm (g p) (c.A 1))) fun t => (t.inf fun p => perm (g p) (X p)).pow (Fin w))) ≤
    (w - w₀) * (Fintype.card β * (1 - binTail (rk (c.A 1) + c.gap / 4) j (K + n)) +
      (1 + 2 * (rk (c.A 1) - rk (step ⊥ (c.A 1) (-h)))) ^ Fintype.card P / 2 ^ n) := by
  obtain ⟨g', d⟩ := c.σ.exists_copy (c.σ.countable.union (Set.countable_iUnion fun p => cT.image (g p)))
  generalize c.σ.copy g' = τ at d
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  have w0 : 0 ≤ w₀ := le_trans (by positivity) big
  have q : IsSubbundlePair ⊥ (c.A 1) := ⟨Bdl.bot, c.bdl 1, bot_le⟩
  have os := on_step q (Class.bot _) (o 1) (-h)
  have full {J} (r : c.Regular J) {ε} := words_full cp o hX hB hj d.2 r (K + n) (ε := ε)
  set θ := Fintype.card β * (1 - binTail (rk (c.A 1) + c.gap / 4) j (K + n))
  set a := fun p => perm (g p) (c.A 1)
  set a' := fun p => perm (g p) (step ⊥ (c.A 1) (-h))
  set b := fun p => perm (g p) (X p)
  have oa p : On (g p '' T) (a p) := On.image (o 1) _
  have oa' p : On (g p '' T) (a' p) := On.image os _
  have ob p : On (g p '' T) (b p) := On.image ((hX p).on o) _
  have le p : a' p ≤ a p := (perm _).mono (step_le q _)
  have fa (s : Finset P) : Off c.σ (s.inf a) := Class.finsetInf _ fun p _ => off_copy (by simp) (c.bdl 1) (o 1) (cp.shared p)
  have fa'' p : Off c.σ (a' p) := off_copy (c.C.regular_step q (by simp) (by simp) _) (bundle_step q _) os (cp.shared p)
  have fa' (s : Finset P) : Off c.σ (s.inf a') := by in_class
  have fb (s : Finset P) : Off τ (s.inf b) := Class.finsetInf _ fun p _ => off_copy (c.reg_of_alg (hX p).alg) (hX p).isBundle_subspace ((hX p).on o) (d.2 p)
  have sa (s : Finset P) : On τ.sitesᶜ (sec c.σ w (s.inf a)) :=
    On.mono (on_sec _ (Class.finsetInf _ fun p _ => On.compl (oa p) (d.2 p))) (Set.union_subset d.1.subset_compl_left le_rfl)
  have sb k (t : Finset P) {S} (d : Disjoint τ.sites S) (h : ∀ p ∈ t, Disjoint S (g p '' T)) : On Sᶜ (sec τ k (t.inf b)) :=
    On.mono (on_sec _ (Class.finsetInf _ fun p m => On.compl (ob p) (h p m))) (Set.union_subset d.subset_compl_right le_rfl)
  have oT := On.compl (c.σ.on_T w w₀) d.1
  have fG (u : Finset P × Finset P) : Off τ (sec c.σ w (u.1.inf a) ⊓ (u.2.inf b).pow (Fin w)) :=
    Class.inf _ (Off.const (const_sec ..) (sa _)) (Class.pow _ (fb _))
  have dT := τ.dom_const (c.σ.const_T ..) oT
  have dF := Class.sup _ dT (Class.finsetSup _ (s := level B K) fun u _ => Off.dom (fG u))
  refine le_trans ?_ (share_le_of_regular c dF.1 (fun J r => ?_) v)
  · rw [share, image_sup, image_finsetSup v _ fun u => (fG u).2.1, image_sheaf v (c.C.bundle_of_constant (c.σ.const_T ..))]
    exact corank_anti (sup_le_sup_left (Finset.sup_le fun u m => (val v).mono (by unfold wordSpan; exact le_sup_of_le m le_rfl)) _)
  set F := sheaf (c.σ.T w w₀) ⊔ _
  set θ' := (1 + 2 * (rk (c.A 1) - rk (step ⊥ (c.A 1) (-h)))) ^ Fintype.card P / 2 ^ n
  refine le_of_tendsto (x := 𝓝[>] 0) (f := fun ε => (w - w₀) * ((1 - θ - θ') * (∫ v, J v) - ε) + w₀ * ∫ v, J v)
    ((Continuous.tendsto' (by fun_prop) 0 _ (by rw [Nat.card_fin]; ring)).mono_left inf_le_left)
    (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨k, one, lk⟩ := ((full r hε).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ v, J v))).exists
  have oN := τ.vanLaws.on k J
  have rN : corank (τ.van k J) = ∫ v, J v := by simp [corank, τ.vanLaws.rk_eq r, lk]
  have sb' t := sb k t d.1 fun p _ => cp.shared p
  set W := wordSpan B K (fun s => (s.inf a').pow (Fin k)) fun t => sec τ k (t.inf b)
  have two : _ ≤ _ * θ' := excess_wordSpan_le (B := B) (k := K) cp.pairwise oa oa' le
    (fun t p n => sb k t (d.2 p) fun q m => cp.pairwise (ne_of_mem_of_not_mem m n).symm)
    (sub_nonneg.2 (rk_mono (step_le q (-h)))) (by simp [a, a']) n fun p => On.compl oN (d.2 p).symm
  replace two : (1 - θ - θ') * (∫ v, J v) - ε ≤ exc W (τ.van k J) := by
    grw [excess_triangle₄ _ (W ⊔ τ.van k J), two, excess_sup_le₂, excess_self₃, rN] at one; linarith
  have three := generation_sup (σ := c.σ) (s := level B K) (Y := fun u => (u.1.inf a').pow (Fin k) ⊓ sec τ k (u.2.inf b))
    (fun u _ => Class.inf _ (Class.pow _ (fa' _)) (Off.const (const_sec ..) (sb' _))) (fun u m => by
      have i : Indep (u.1.inf a') (sec τ k (u.2.inf b)) := .finsetInf fun p hp => On.indep_compl (oa' p) <|
        sb k _ (d.2 p) fun q hq => cp.pairwise ((mem_level.1 m).1.forall_ne_finset hp hq)
      refine H1_inf_pow (fa' _).2.1 (c.C.neutral (const_sec ..)) i (SlopesGe.product_sub (fun p _ => (fa'' p).2.1)
        ((cp.indep os os).set_pairwise _) (a := fun _ => -h) fun p _ => ?_) ?_
      · simpa [a', ← step_perm _ q] using slopesGe_step (Y' := ⊥) (Y := perm (g p) (c.A 1)) ⟨Bdl.bot, by simp, bot_le⟩ (-h)
      · grw [← big, ← card_le_univ u.1]; simp)
    (τ.vanLaws.const k J) (On.compl oN d.1.symm) w0 l
  simp only [Γ_inf_pow (const_sec ..) (sb' _) (fa' _)] at three
  set M := (level B K).sup fun u => (sec c.σ w (u.1.inf a')).tens (sec τ k (u.2.inf b))
  have sub : M ⊔ (c.σ.T w w₀).left (Fin k) ≤ (τ.Γ k F).reindex (prodComm ..) := by
    refine sup_le (Finset.sup_le fun u m => ?_) ?_
    · grw [← τ.Γ_mono (Off.dom (fG u)) dF (le_sup_of_le_right (le_sup_of_le m le_rfl)), inf_comm, Γ_inf_pow (const_sec ..) (sa _) (fb _),
        tens_comm, sec_mono (fa' _) (fa u.1) (inf_mono_fun fun p _ => le p)]
    · grw [← τ.Γ_mono dT dF le_sup_left, τ.Γ_const k (c.σ.const_T ..) oT, left_eq_right]
  have four := (excess_mono₃ sub (le_refl ((τ.van k J).right (Fin w)))).trans <| (τ.vanLaws.excess_le_lenMod dF r k).trans_eq' <| by
    rw [← excess_reindex _ _ (prodComm ..), ← tens_top, tens_comm, top_tens]
  have five := rk_left_sup_right (On.indep (c.σ.on_T w w₀) oN d.1.symm)
  rw [← corank.eq_1 (τ.van k J), rN, c.σ.rk_T w0 l] at five
  rw [exc, sup_assoc, rk_right, show rk (τ.van k J) = k - ∫ v, J v by simp [← rN, corank]] at four
  replace three := (mul_le_mul_of_nonneg_left two (sub_nonneg.2 l)).trans three
  rw [exc, five] at three
  simp only [Nat.card_fin] at three four
  linarith

end GaussianFoundations.Fibres
