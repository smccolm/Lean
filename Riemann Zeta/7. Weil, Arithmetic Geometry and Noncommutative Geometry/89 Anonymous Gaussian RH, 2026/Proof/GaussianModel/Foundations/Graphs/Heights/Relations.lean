-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.TensorSlopes02
import GaussianModel.Foundations.Sheaves.MonoidAction

noncomputable section
namespace GaussianFoundations.Heights
open Lin.Sub Sheaf
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {P R : L.Sub ι} {P' : L.Sub κ} {Q : L.Sub Unit} {w₀ w : ℝ}

theorem h1_inf_pow (h : Bdl R) (h' : Bdl Q) (i : Indep R Q) (w) : h1 (R ⊓ Q.pow ι) R w ≤ (1 - rk Q) * h1 ⊥ R w := by
  have a := (adds_pow_quot (isSubbundlePair_bot h) h').symm.h0_le_add 0 w
  have b := h0_sub_h1 (R ⊓ Q.pow ι) R w
  have c := h0_sub_h1 ⊥ R w
  simp only [bot_sup_eq, neg_zero, h0_top h' le_rfl, zero_add, rk_top, rk_bot, ht_bot, Nat.card_unique, Nat.cast_one,
    ht_inf_pow h h' i, rk_inf_pow i] at a b c
  linear_combination a - b + (1 - rk Q) * c

theorem h1_ker_le (f : Mat ι Unit) (h : Bdl P) (s : SlopesGe 0 ⊥ P (-w₀)) (w0 : 0 ≤ w₀) (l : w₀ ≤ w) :
    (ht P - ht (P ⊓ ker f)) + h1 ⊥ (P ⊓ ker f) w ≤ w₀ := by
  have r : Bdl (P ⊓ ker f) := by in_class
  have a := h0_sub_le (isSubbundlePair_bot r) ⟨r, h, inf_le_left⟩ w₀
  have b := h0_sub_h1 ⊥ (P ⊓ ker f) w₀
  rw [s.h0_eq (isSubbundlePair_bot h) (by simp), ← rk_exact f P] at a
  linarith [h1_anti (isSubbundlePair_bot r) l, mul_le_mul_of_nonneg_left (rk_le_one (P.map f)) w0]

theorem h1_relations (f : Mat ι Unit) (f' : Mat κ Unit) (h : Bdl P) (h' : Bdl P') (i : Indep P P') (s : SlopesGe 0 ⊥ P (-w₀))
    (s' : SlopesGe 0 ⊥ P' (-w₀)) (l : 2 * w₀ ≤ w) : h1 ⊥ (P.prod P' ⊓ ker (f.copair f')) w ≤
      (1 - rk (P'.map f')) * h1 ⊥ (P ⊓ ker f) w + (1 - rk (P.map f)) * h1 ⊥ (P' ⊓ ker f') w := by
  let φ : Mat (ι × κ) (ι ⊕ κ) := .pair ((Mat.pull (·, ())).comp (f'.right ι)) (-(Mat.pull ((), ·)).comp (f.left κ))
  have app (u : ι × κ → L.M) : φ.app u = Sum.elim (fun i => f'.app (fun k => u (i, k)) ()) (-fun k => f.app (fun i => u (i, k)) ()) := by
    simp [φ]
  have mem (x : ι → L.M) (x' : κ → L.M) : Sum.elim x x' ∈ P.prod P' ⊓ ker (f.copair f') ↔ (x ∈ P ∧ x' ∈ P') ∧ f.app x + f'.app x' = 0 := by simp
  have comm (u : ι × κ → L.M) : f.app (fun i => f'.app (fun k => u (i, k)) ()) = f'.app fun k => f.app (fun i => u (i, k)) () :=
    funext fun _ => Mat.app_comm f f' (fun i k => u (i, k)) () ()
  have r : Bdl (P ⊓ ker f) := by in_class
  have r' : Bdl (P' ⊓ ker f') := by in_class
  have q : IsSubbundlePair ((P.tens P').map φ) (P.prod P' ⊓ ker (f.copair f')) := ⟨by in_class, by in_class, by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, b⟩ := mem_tens.1 hu
    rw [app, mem, map_neg, comm]
    exact ⟨⟨by simpa only [Mat.app_pi] using f'.app_mem a (), neg_mem (by simpa only [Mat.app_pi] using f.app_mem b ())⟩, by simp⟩⟩
  have a : h1 ⊥ ((P.tens P').map φ) w ≤ 0 := by
    have A := adds_tens_sub (isSubbundlePair_bot h) h'
    rw [show (⊥ : L.Sub ι).tens P' = ⊥ from isProduct_tens.bot P'] at A
    simpa [(A.ge s s').h1_eq (w := w) A.isSubbundlePair_tensor (by linarith)] using h1_map_le φ A.isSubbundlePair_tensor w
  have q₁ : IsSubbundlePair (P ⊓ ker f ⊓ (P'.map f').pow ι) (P ⊓ ker f) := ⟨by in_class, r, inf_le_left⟩
  have q₂ : IsSubbundlePair (P' ⊓ ker f' ⊓ (P.map f).pow κ) (P' ⊓ ker f') := ⟨by in_class, r', inf_le_left⟩
  have split (z : ι ⊕ κ → L.M) : ∃ x x', z = Sum.elim x x' := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  have b := h1_le_of_sup (HarderNarasimhanLattice.Pair.prod q₁ q₂) q (fun z hz => by
      obtain ⟨x, x', rfl⟩ := split z
      obtain ⟨hx, hx'⟩ := mem_prod.1 hz
      obtain ⟨u, hu, e⟩ := (tens_map (X := P ⊓ ker f) (Y := P') (by indep) f').le
        (show (fun p => x p.1) ∈ _ from mem_tens.2 ⟨fun _ => hx.1, mem_pow.1 hx.2⟩)
      obtain ⟨v, hv, e'⟩ := (map_tens (X := P) (Y := P' ⊓ ker f') (by indep) f).le
        (show (fun p => x' p.2) ∈ _ from mem_tens.2 ⟨mem_pow.1 hx'.2, fun _ => hx'.1⟩)
      replace hu := mem_tens.1 hu
      replace hv := mem_tens.1 hv
      simp only [mem_inf, mem_comap, mem_bot, forall_and] at hu hv
      refine ⟨u - v, sub_mem (mem_tens.2 ⟨hu.1.1, hu.2⟩) (mem_tens.2 ⟨hv.1, hv.2.1⟩), ?_⟩
      rw [map_sub, app, app]; ext (j | j)
      · simpa [hv.2.2] using congrFun e (j, ())
      · simpa [hu.1.2] using congrFun e' ((), j))
    (le_antisymm (sup_le (fun z hz => by simp_all) q.le) fun z hz => by
      obtain ⟨x, x', rfl⟩ := split z
      obtain ⟨⟨hx, hx'⟩, e⟩ := (mem ..).1 hz
      have : (fun _ => f.app x ()) ∈ (P.map f).tens (P'.map f') :=
        mem_tens.2 ⟨fun _ => ⟨x, hx, rfl⟩, fun _ => ⟨-x', neg_mem hx', (map_neg ..).trans (neg_eq_of_add_eq_zero_left e)⟩⟩
      rw [map_tens (by indep), tens_map i] at this
      obtain ⟨_, ⟨u, hu, rfl⟩, e'⟩ := this
      have e' : f.app (fun i => f'.app (fun k => u (i, k)) ()) = f.app x := funext fun _ => by simpa using congrFun e' ((), ())
      have d := sub_mem hz (q.le ⟨u, hu, rfl⟩)
      refine mem_sup.2 ⟨_, ?_, _, ⟨u, hu, rfl⟩, sub_add_cancel ..⟩
      rw [app, ← Sum.elim_sub_sub] at d ⊢
      have z := (map_sub f.app x _).trans (sub_eq_zero.2 e'.symm)
      rw [mem, z, zero_add] at d
      exact mem_prod.2 ⟨⟨d.1.1, z⟩, d.1.2, d.2⟩) w
  rw [h1_prod q₁ q₂] at b
  linarith [h1_subadd (isSubbundlePair_bot q.left) q w, h1_inf_pow r (Bdl.map (f := f') h') (by indep) w, h1_inf_pow r' (Bdl.map (f := f) h) (by indep) w]

theorem height_sup_le_of_small [Sheaves L] {S} {F F' I : L.Sheaf Unit} {r : ℝ} (o : Lies S F) (oI : Lies S I) (o' : Lies Sᶜ F') (r0 : 0 ≤ r)
    (h : len (I ⊓ sheaf (sat F')) (F ⊔ F') ≤ r * len (sheaf (sat F')) F') :
    height (F ⊔ F') ≤ height I + (1 - rk (sat F')) * height F + ((1 - rk (sat F)) + (1 - rk (sat I)) + r) * height F' := by
  have E {F G : L.Sheaf Unit} (a : Sheaf.Apart F (sheaf (sat G))) :
      height (F ⊓ sheaf (sat G)) = rk (sat G) * height F + rk (sat F) * ht (sat G) := by
    rw [← mul_sheaf a, height_mul a, sat_sheaf (isBundle_sat G), height_sheaf (isBundle_sat G)]
  have oX := lies_sheaf (Lies.on_sat o')
  have oJ := lies_sheaf (Lies.on_sat oI)
  have l := le_sheaf_sat F'
  have s (G : L.Sheaf Unit) := sat_sheaf (isBundle_sat G)
  have t (G : L.Sheaf Unit) := height_sheaf (isBundle_sat G)
  have a := len_triangle (F := sheaf (sat F')) (G := sheaf (sat I) ⊓ sheaf (sat F') ⊔ F') (H := F ⊔ F') (by simp [s])
    (by simp [s])
  have b := len_triangle (F := sheaf (sat I) ⊓ sheaf (sat F')) (G := I ⊓ sheaf (sat F')) (H := F ⊔ F') (by simp [s])
    (by simp [s, le_sup_of_le_right])
  have c := height_sup_add_inf (sheaf (sat I) ⊓ sheaf (sat F')) F'
  have d := height_sup_add_inf F (sheaf (sat F'))
  rw [len_sup_eq, len_of_le (le_sup_right : F' ≤ F ⊔ F'), sup_eq_right.2 (le_sup_right : F' ≤ F ⊔ F'), len_of_ge (sup_le inf_le_right l), len,
    show sheaf (sat F') ⊔ (F ⊔ F') = F ⊔ sheaf (sat F') by order] at a
  rw [len_of_ge (inf_le_inf_right _ (le_sheaf_sat I))] at b
  rw [show sheaf (sat I) ⊓ sheaf (sat F') ⊓ F' = F' ⊓ sheaf (sat I) by order] at c
  rw [len_of_ge l] at h
  simp only [E (Lies.apart_compl o oX), E (Lies.apart_compl oI oX), E (Lies.apart_compl oJ oX), E (Lies.apart_compl oJ o').symm, s, t] at a b c d h
  have x := ht_nonneg (isBundle_sat F')
  have k (G : L.Sheaf Unit) := sub_nonneg.2 (rk_le_one (sat G))
  linarith [mul_nonneg r0 x, mul_nonneg (k I) x, mul_nonneg (k F') (height_nonneg I), mul_nonneg (rk_nonneg (sat F')) (ht_nonneg (isBundle_sat I)),
    mul_le_mul_of_nonneg_left (ht_sat_le F') (k F)]

end GaussianFoundations.Heights
