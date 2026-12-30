import GaussianModel.Foundations.Sheaves.Slopes.Bundles
import GaussianModel.Foundations.Sheaves.MonoidAction
import GaussianModel.Foundations.Slopes.TensorSlopes02
import GaussianModel.Foundations.Classes.DirectSums

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub MeasureTheory
variable {L : Lin} [World L] {ι κ : Type} {β : Type*} [Finite ι] [Finite κ] {a b : ℝ}

@[reducible] private def both (p : Pres L ι) (q : Pres L κ) : Pres L (ι × κ) :=
  ⟨p.κ × q.κ, fun k => p.V k.1 + q.V k.2, p.X.tens q.X, p.f.tens q.f, fun _ => add_nonneg (p.nonneg _) (q.nonneg _), Bdl.tens p.bdl q.bdl⟩

variable [Sheaves L] {S : Set Site} {F' F : L.Sheaf ι} {G' G : L.Sheaf κ} {I' I J : L.Sheaf Unit}

private theorem push_both (p : Pres L ι) (q : Pres L κ) {X Y} (hX : Bdl X) (hY : Bdl Y) (i : Indep X Y) :
    p.push X ⊠ q.push Y = (both p q).push (X.tens Y) := by
  have := apart_sheaf i
  have h : Apart (sheaf X ⊓ ideals p.V) (sheaf Y ⊓ ideals q.V) := (this.inf_right .ideals_right).inf_left .ideals_left
  have t := Bdl.tens hX hY
  refine (map_product_map _ _ h).trans (congrArg _ (eq_of_le (le_inf (le_sheaf t (by simp [sat_product h, hX, hY])) ?_) ?_ ?_))
  · refine fun x hx => mem_ideals.2 fun k => ?_
    have m {μ : Type} [Finite μ] (H : L.Sheaf μ) (V : μ → L.Div) j : (H ⊓ ideals V).map (.pull fun _ => j) ≤ ideal (V j) :=
      map_le_iff.2 fun y hy => by simpa using mem_ideals.1 (mem_inf.1 hy).2 j
    have l := product_mono .ideal_left .ideal_left (m (sheaf X) p.V k.1) (m (sheaf Y) q.V k.2)
    rw [map_product_map _ _ h, ideal_product (p.nonneg _) (q.nonneg _), map_le_iff] at l
    simpa using l hx
  · simp [sat_product h, hX, hY, t]
  · rw [height_product h, height_inf_ideals p.nonneg hX, height_inf_ideals q.nonneg hY, height_inf_ideals (both p q).nonneg t]
    simp only [neg_add]
    rw [GaussianFoundations.deg_tens (fun k => -p.V k) (fun k => -q.V k) hX hY i]; simp [hX, hY]

section
variable (hF' : Lies S F') (hF : Lies S F) (hG' : Lies Sᶜ G') (hG : Lies Sᶜ G)
include hF' hF hG' hG

omit hF' hG' in
theorem quotProduct_le (l : F' ≤ F) (l' : G' ≤ G) : F' ⊠ G ⊔ F ⊠ G' ≤ F ⊠ G :=
  sup_le (product_mono_left ⟨S, hF, hG⟩ l) (product_mono_right ⟨S, hF, hG⟩ l')

theorem sat_quotProduct : sat (F' ⊠ G ⊔ F ⊠ G') = (sat F').tens (sat G) ⊔ (sat F).tens (sat G') := by
  rw [Hom.map_sup, sat_product ⟨S, hF', hG⟩, sat_product ⟨S, hF, hG'⟩]

theorem rk_quotProduct (l : F' ≤ F) (l' : G' ≤ G) :
    rk (sat (F ⊠ G)) - rk (sat (F' ⊠ G ⊔ F ⊠ G')) = (rk (sat F) - rk (sat F')) * (rk (sat G) - rk (sat G')) := by
  have e : sat (F' ⊠ G) ⊓ sat (F ⊠ G') = sat (F' ⊠ G') := by
    rw [sat_product ⟨S, hF', hG⟩, sat_product ⟨S, hF, hG'⟩, sat_product ⟨S, hF', hG'⟩]; ext; simp only [mem_inf, mem_tens]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, fun _ => sat.mono l' (h.2 _)⟩, fun _ => sat.mono l (h.1 _), h.2⟩⟩
  have r := rk_sup_add_inf (sat (F' ⊠ G)) (sat (F ⊠ G'))
  rw [e, rk_product ⟨S, hF', hG⟩, rk_product ⟨S, hF, hG'⟩, rk_product ⟨S, hF', hG'⟩] at r
  rw [Hom.map_sup, rk_product ⟨S, hF, hG⟩]; linarith

variable (s : F ⊓ sheaf (sat F') = F') (t : G ⊓ sheaf (sat G') = G')
include s t

theorem saturated_quotProduct : F ⊠ G ⊓ sheaf (sat (F' ⊠ G ⊔ F ⊠ G')) = F' ⊠ G ⊔ F ⊠ G' := by
  have e := product_inf_sheaf_sup ⟨S, hF, hG⟩ ⟨S, hF, lies_sheaf (Lies.on_sat hG')⟩ ⟨S, lies_sheaf (Lies.on_sat hF'), hG⟩ (Apart.indep ⟨S, hF', hG'⟩)
    (isBundle_sat F') (isBundle_sat G')
  rw [s, t] at e
  have b := Bdl.sup (Bdl.left (κ := κ) (isBundle_sat F')) (Bdl.right (isBundle_sat G'))
  exact le_antisymm ((inf_le_inf_left _ (sheaf_mono b ((le_sheaf_iff b).1 (e.ge.trans inf_le_right)))).trans e.le)
    (le_inf (e.ge.trans inf_le_left) (le_sheaf_sat _))

theorem height_quotProduct : height (F' ⊠ G ⊔ F ⊠ G') - height (F ⊠ G) =
    (rk (sat G) - rk (sat G')) * (height F' - height F) + (rk (sat F) - rk (sat F')) * (height G' - height G) := by
  have e := height_product_sup ⟨S, hF, hG⟩ ⟨S, hF', hG⟩ ⟨S, hF, lies_sheaf (Lies.on_sat hG')⟩ ⟨S, hF', lies_sheaf (Lies.on_sat hG')⟩ (le_of_saturated s)
  rw [t] at e
  rw [e, height_product ⟨S, hF, hG⟩, height_product ⟨S, hF', hG⟩, height_product ⟨S, hF, hG'⟩, height_product ⟨S, hF', hG'⟩]; ring

private theorem adds : Law (F' ⊠ G ⊔ F ⊠ G') (F ⊠ G) = Law F' F ∗ Law G' G ∧ ∀ v w, H0 (F' ⊠ G ⊔ F ⊠ G') (F ⊠ G) (v + w) ≤
    (rk (sat G) - rk (sat G')) * H0 F' F v + (rk (sat F) - rk (sat F')) * H0 G' G w := by
  obtain ⟨p, q, rfl, rfl, i, i₀, i₁, i₂⟩ : ∃ (p : Pres L ι) (q : Pres L κ), p.val = F ∧ q.val = G ∧
      Indep ((p.lift F').prod p.X) ((q.lift G').prod q.X) ∧ Indep p.X q.X ∧ Indep (p.lift F') q.X ∧ Indep p.X (q.lift G') := by
    obtain ⟨p, q, e, e', i⟩ := Apart.exists_pres ⟨S, Class.prod _ hF' hF, Class.prod _ hG' hG⟩
    have parts {ι : Type} [Finite ι] {p : Pres L (ι ⊕ ι)} {F' F : L.Sheaf ι} (e : p.val = F'.prod F) :
        sat F' = (p.X.map p.f).map .fst ∧ (p.map .snd).val = F := by
      rw [← p.sat_val, ← Hom.map_map, p.val_map, e, map_fst_prod, map_snd_prod]; simp
    refine ⟨p.map .snd, q.map .snd, (parts e).2, (parts e').2, ?_⟩
    simp only [Pres.lift, (parts e).1, (parts e').1]
    refine ⟨?_, i, ?_, ?_⟩ <;> indep
  have e : (both p q).val = p.val ⊠ q.val := (push_both p q p.bdl q.bdl i₀).symm
  have A := twisted_slopes_add_of_indep (fun k => -p.V k) (fun k => -q.V k) (p.alike s).source (q.alike t).source i
  rw [show (fun k : p.κ × q.κ => -p.V k.1 + -q.V k.2) = fun k => -(both p q).V k from funext fun _ => (neg_add ..).symm] at A
  have k := (both p q).alike (e ▸ saturated_quotProduct hF' hF hG' hG s t : (both p q).val ⊓ sheaf (sat (F' ⊠ q.val ⊔ p.val ⊠ G')) = _)
  rw [e] at k
  have rp := (p.alike s).rank_eq; have rq := (q.alike t).rank_eq
  rw [one_mul] at rp rq
  have z : (p.lift F').tens q.X ⊔ p.X.tens (q.lift G') = (both p q).lift (F' ⊠ q.val ⊔ p.val ⊠ G') := by
    refine eq_of_le_of_rk_le (le_inf A.pair.le (map_le_iff.1 ?_)) ?_
    · have e₁ := congrArg (fun H => sat H) (push_both p q (p.bundle_lift F') q.bdl i₁)
      have e₂ := congrArg (fun H => sat H) (push_both p q p.bdl (q.bundle_lift G') i₂)
      rw [p.push_lift, s, (both p q).sat_push (Bdl.tens (p.bundle_lift F') q.bdl)] at e₁
      rw [q.push_lift, t, (both p q).sat_push (Bdl.tens p.bdl (q.bundle_lift G'))] at e₂
      rw [Lin.Sub.map_sup, Hom.map_sup]; exact sup_le_sup e₁.ge e₂.ge
    · have r := rk_quotProduct hF' hF hG' hG (le_of_saturated s) (le_of_saturated t)
      rw [rp, rq, ← A.rk_eq, k.rank_eq] at r; linarith
  rw [← z] at k
  refine ⟨?_, fun v w => ?_⟩
  · simp only [Law, k.law_eq, (p.alike s).law_eq, (q.alike t).law_eq, ENNReal.ofReal_one, one_smul]; exact A.law_eq
  · have := A.h0_le_add (-v) (v + w)
    simp only [H0_eq, k.h0_eq, (p.alike s).h0_eq, (q.alike t).h0_eq, rp, rq, neg_neg, neg_add_cancel_left] at this ⊢; linarith

theorem Law_quotProduct : Law (F' ⊠ G ⊔ F ⊠ G') (F ⊠ G) = Law F' F ∗ Law G' G := (adds hF' hF hG' hG s t).1

theorem H0_quotProduct_le (v w : ℝ) : H0 (F' ⊠ G ⊔ F ⊠ G') (F ⊠ G) (v + w) ≤
    (rk (sat G) - rk (sat G')) * H0 F' F v + (rk (sat F) - rk (sat F')) * H0 G' G w := (adds hF' hF hG' hG s t).2 v w

omit s t

theorem H1_quotProduct_le (l : F' ≤ F) (l' : G' ≤ G) (v w : ℝ) : H1 (F' ⊠ G ⊔ F ⊠ G') (F ⊠ G) (v + w) ≤
    (rk (sat G) - rk (sat G')) * H1 F' F v + (rk (sat F) - rk (sat F')) * H1 G' G w := by
  have closure {ι : Type} [Finite ι] {S} {F' F : L.Sheaf ι} (h' : Lies S F') (h : Lies S F) (l : F' ≤ F) :
      ∃ K, Lies S K ∧ F' ≤ K ∧ sat K = sat F' ∧ F ⊓ sheaf (sat K) = K := by
    have e : sat (F ⊓ sheaf (sat F')) = sat F' := by simpa using sat.mono l
    exact ⟨_, Class.inf _ h (lies_sheaf (Lies.on_sat h')), le_inf l (le_sheaf_sat _), e, by rw [e]⟩
  obtain ⟨K, hK, m, e, s⟩ := closure hF' hF l
  obtain ⟨M, hM, m', e', t⟩ := closure hG' hG l'
  have u := le_of_saturated s; have u' := le_of_saturated t
  rw [← H1_quot_torsion m u e.le, ← H1_quot_torsion m' u' e'.le, ← e, ← e',
    ← H1_quot_torsion (sup_le_sup (product_mono_left ⟨S, hK, hG⟩ m) (product_mono_right ⟨S, hF, hM⟩ m')) (quotProduct_le hF hG u u')
      (by rw [sat_quotProduct hK hF hM hG, sat_quotProduct hF' hF hG' hG, e, e'])]
  simp only [H1, rk_quotProduct hK hF hM hG u u', height_quotProduct hK hF hM hG s t]
  linarith [H0_quotProduct_le hK hF hM hG s t v w]

theorem Below.quotProduct (l : F' ≤ F) (l' : G' ≤ G) (H : Below F' F a) (H' : Below G' G b) : Below (F' ⊠ G ⊔ F ⊠ G') (F ⊠ G) (a + b) := by
  rw [below_iff (quotProduct_le hF hG l l'), neg_add]
  simpa [H.H0_eq l, H'.H0_eq l'] using H0_quotProduct_le hF' hF hG' hG (H.saturated l) (H'.saturated l') (-a) (-b)

theorem Above.quotProduct (l : F' ≤ F) (l' : G' ≤ G) (H : Above F' F a) (H' : Above G' G b) : Above (F' ⊠ G ⊔ F ⊠ G') (F ⊠ G) (a + b) := by
  rw [above_iff (quotProduct_le hF hG l l'), neg_add]
  simpa [H.H1_eq l, H'.H1_eq l'] using H1_quotProduct_le hF' hF hG' hG l l' (-a) (-b)

end

theorem Law_product : Apart F G → Law ⊥ (F ⊠ G) = Law ⊥ F ∗ Law ⊥ G := fun ⟨_, h, h'⟩ => by
  simpa using Law_quotProduct (Class.bot _) h (Class.bot _) h' (by simp) (by simp)

theorem H0_product_le (F : L.Sheaf ι) (G : L.Sheaf κ) (v w : ℝ) : H0 ⊥ (F ⊠ G) (v + w) ≤ rk (sat G) * H0 ⊥ F v + rk (sat F) * H0 ⊥ G w := by
  by_cases h : Apart F G
  · obtain ⟨S, h, h'⟩ := h; simpa [rk_bot] using H0_quotProduct_le (Class.bot _) h (Class.bot _) h' (by simp) (by simp) v w
  · rw [product_of_not_apart h, H0_self]; apply add_nonneg <;> exact mul_nonneg (rk_nonneg _) (H0_nonneg bot_le _)

theorem H1_product_le (F : L.Sheaf ι) (G : L.Sheaf κ) (v w : ℝ) : H1 ⊥ (F ⊠ G) (v + w) ≤ rk (sat G) * H1 ⊥ F v + rk (sat F) * H1 ⊥ G w := by
  by_cases h : Apart F G
  · obtain ⟨S, h, h'⟩ := h; simpa [rk_bot] using H1_quotProduct_le (Class.bot _) h (Class.bot _) h' bot_le bot_le v w
  · rw [product_of_not_apart h, H1_self]; apply add_nonneg <;> exact mul_nonneg (rk_nonneg _) (H1_nonneg bot_le _)

theorem le_H0_product (h : Apart F G) (m : height G ≤ -a * rk (sat G)) (w : ℝ) : rk (sat G) * H0 ⊥ F (w + a) ≤ H0 ⊥ (F ⊠ G) w := by
  have k : Apart (Step ⊥ F (-(w + a))) G := h.imp fun _ h => ⟨Lies.Step (Class.bot _) h.1 _, h.2⟩
  refine le_trans ?_ (le_H0 bot_le (product_mono_left h (Step_le bot_le (-(w + a)))) w)
  have e := H0_Step (bot_le (a := F)) (-(w + a))
  rw [neg_neg] at e
  simp only [e, height_product k, rk_product k, height_bot, Lax.map_bot, rk_bot]
  linarith [mul_le_mul_of_nonneg_left m (rk_nonneg (sat (Step ⊥ F (-(w + a)))))]

theorem Below.product (H : Below ⊥ F a) (H' : Below ⊥ G b) : Below ⊥ (F ⊠ G) (a + b) := by
  rw [below_iff bot_le, neg_add]; simpa [H.H0_eq bot_le, H'.H0_eq bot_le] using H0_product_le F G (-a) (-b)

theorem Above.product (H : Above ⊥ F a) (H' : Above ⊥ G b) : Above ⊥ (F ⊠ G) (a + b) := by
  rw [above_iff bot_le, neg_add]; simpa [H.H1_eq bot_le, H'.H1_eq bot_le] using H1_product_le F G (-a) (-b)

theorem H0_smul (I : L.Sheaf Unit) (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ (I • F) w = H0 ⊥ (I ⊠ F) w := by
  rw [← H0_reindex (.punitProd ι) (bot_le (a := I ⊠ F)), reindex_eq_map _ ⊥, Lin.Sub.map_bot, smul_def]

theorem H1_smul (I : L.Sheaf Unit) (F : L.Sheaf ι) (w : ℝ) : H1 ⊥ (I • F) w = H1 ⊥ (I ⊠ F) w := by
  rw [← H1_reindex (.punitProd ι) (bot_le (a := I ⊠ F)), reindex_eq_map _ ⊥, Lin.Sub.map_bot, smul_def]

theorem H0_quotSmul (h : Apart I F) (l : I' ≤ I) (l' : F' ≤ F) (w : ℝ) : H0 (I' • F ⊔ I • F') (I • F) w = H0 (I' ⊠ F ⊔ I ⊠ F') (I ⊠ F) w := by
  simp only [← H0_reindex (.punitProd ι) (sup_le (product_mono_left h l) (product_mono_right h l')), smul_def, reindex_eq_map, Lin.Sub.map_sup]

theorem H1_quotSmul (h : Apart I F) (l : I' ≤ I) (l' : F' ≤ F) (w : ℝ) : H1 (I' • F ⊔ I • F') (I • F) w = H1 (I' ⊠ F ⊔ I ⊠ F') (I ⊠ F) w := by
  simp only [← H1_reindex (.punitProd ι) (sup_le (product_mono_left h l) (product_mono_right h l')), smul_def, reindex_eq_map, Lin.Sub.map_sup]

theorem Below.smul (H : Below ⊥ I a) (H' : Below ⊥ F b) : Below ⊥ (I • F) (a + b) := by
  rw [below_iff bot_le, H0_smul, ← below_iff bot_le]; exact H.product H'

theorem Above.smul (H : Above ⊥ I a) (H' : Above ⊥ F b) : Above ⊥ (I • F) (a + b) := by
  rw [above_iff bot_le, H1_smul, ← above_iff bot_le]; exact H.product H'

theorem Below.finsetProd {s : Finset β} {I : β → L.Sheaf Unit} {a : β → ℝ} (H : ∀ k ∈ s, Below ⊥ (I k) (a k)) :
    Below ⊥ (∏ k ∈ s, I k) (∑ k ∈ s, a k) := by
  induction s using Finset.cons_induction with
  | empty => exact below_bot _
  | cons k s _ ih => rw [Finset.forall_mem_cons] at H; rw [Finset.prod_cons, Finset.sum_cons]; exact H.1.smul (ih H.2)

theorem Above.finsetProd {s : Finset β} {I : β → L.Sheaf Unit} {a : β → ℝ} (H : ∀ k ∈ s, Above ⊥ (I k) (a k)) :
    Above ⊥ (∏ k ∈ s, I k) (∑ k ∈ s, a k) := by
  induction s using Finset.cons_induction with
  | empty => exact above_top _
  | cons k s _ ih => rw [Finset.forall_mem_cons] at H; rw [Finset.prod_cons, Finset.sum_cons]; exact H.1.smul (ih H.2)

variable {V : L.Div} (hV : 0 ≤ V)
include hV

theorem below_ideal : Below ⊥ (ideal V) (-ddeg V) := fun G _ l => by
  have := height_anti (le_inf (le_sheaf_sat G) (fun x h => mem_pow.2 fun _ => l h : G ≤ (ideal V).pow Unit)) (by simp)
  rw [height_inf_ideal hV (isBundle_sat G)] at this
  simp only [height_bot, Lax.map_bot, rk_bot]; linarith [ht_nonneg (isBundle_sat G)]

theorem H0_ideal_smul (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ (ideal V • F) w = H0 ⊥ F (w - ddeg V) := by
  rw [smul_eq_reindex, ← Lin.Sub.map_bot (.pull (Equiv.prodPUnit ι).symm), ← reindex_eq_map, H0_reindex _ bot_le]
  exact le_antisymm (by simpa [(below_ideal hV).H0_eq bot_le] using H0_product_le F (ideal V) (w - ddeg V) (ddeg V))
    (by simpa [sub_eq_add_neg] using le_H0_product (F := F) (a := -ddeg V) (.ideal_right (V := V)) (by simp [height_ideal hV]) w)

theorem H1_ideal_smul (F : L.Sheaf ι) (w : ℝ) : H1 ⊥ (ideal V • F) w = H1 ⊥ F (w - ddeg V) := by
  simp only [H1, H0_ideal_smul hV, height_ideal_smul hV, sat_ideal_smul, Lax.map_bot, rk_bot]; ring

end GaussianFoundations.Sheaf
