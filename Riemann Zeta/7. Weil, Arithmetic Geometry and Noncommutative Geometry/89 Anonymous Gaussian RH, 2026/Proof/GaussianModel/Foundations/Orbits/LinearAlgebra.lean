import GaussianModel.Foundations.Sites.Independence
import GaussianModel.Foundations.Classes.Metric
import GaussianModel.Foundations.Fibres.Point

noncomputable section
namespace GaussianFoundations.Orbits
open Lin.Sub Finset

section
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem excess_sup_self₄ (a b : α) : exc (a ⊔ b) b = exc a b := by simp [exc]

theorem excess_sup_le_add (s : Finset β) (x y : β → α) (k : α) : exc (s.sup x) k ≤ exc (s.sup y) k + ∑ b ∈ s, exc (x b) (y b ⊔ k) := by
  have := excess_mono₃ (le_refl (s.sup x)) (Finset.sup_le fun b m => sup_le_sup_right (le_sup m) k : s.sup (y · ⊔ k) ≤ s.sup y ⊔ k)
  linarith [excess_triangle₄ (s.sup x) (s.sup y ⊔ k) k, excess_sup_self₄ (s.sup y) k, exc_finsetSup_le_sum s x (y · ⊔ k)]

theorem exc_top_sup_le_chain_step (e n l l' : α) : exc ⊤ (e ⊔ n) ≤ exc ⊤ n - exc l n + exc l (e ⊔ l') + exc l' n := by
  have a : exc ⊤ (l ⊔ n) = exc ⊤ n - exc l n := by simp [exc]
  have b := excess_sup_sup e l' e n
  have c := excess_sup_le₂ l n (e ⊔ n)
  rw [excess_eq_zero₂.2 (le_sup_right : n ≤ e ⊔ n)] at c
  linarith [excess_triangle₄ ⊤ (l ⊔ n) (e ⊔ n), excess_triangle₄ l (e ⊔ l') (e ⊔ n), excess_self₃ e]

end

variable {L F : Lin} {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ] [Fintype α] [Tensor L] [Tensor F] {S : Set Site}

theorem excess_top₂ (X : L.Sub ι) : exc ⊤ X = Nat.card ι - rk X := by simp [exc]

theorem excess_comap₂ (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : exc X (Y.comap f) = exc (X.map f) Y := by
  have := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

theorem abs_excess_sub_sum_le (s : Finset β) {K : α → F.Sub ι} {G : β → F.Sub ι} {Q : β → α → F.Sub Unit} {e d : ℝ} (d₀ : 0 ≤ d)
    (hK : ∀ a, On S (K a)) (hQ : ∀ b ∈ s, ∀ a, On Sᶜ (Q b a)) (land : ∀ b ∈ s, ∑ a, exc (G b) (K a ⊔ (Q b a).pow ι) ≤ e)
    (fill : ∀ b ∈ s, ∑ a, exc ⊤ (K a) * rk (Q b a) - d ≤ exc (G b) (inter K)) :
    |exc (s.sup G) (inter K) - ∑ a, exc ⊤ (K a) * rk (s.sup (Q · a))| ≤ #s * (e + d) := by
  let I b : F.Sub (α × ι) := (G b).map (.pull Prod.snd)
  let P (Q : α → F.Sub Unit) := Lin.Sub.pi fun a => (Q a).pow ι
  have rank Q (h : ∀ a, On Sᶜ (Q a)) : ∑ a, exc ⊤ (K a) * rk (Q a) = exc (P Q) (.pi K) := by
    rw [excess_pi₂]; refine sum_congr rfl fun a _ => ?_
    rw [excess_top₂, exc, sup_comm, rk_sup_pow (On.indep_compl (hK a) (h a))]; ring
  have sup : P (fun a => s.sup (Q · a)) = s.sup fun b => P (Q b) := by
    clear hQ land fill
    induction s using cons_induction with
    | empty => simp [P]
    | cons b s _ ih => simp only [sup_cons, ← ih, P, Lin.Sub.pow_sup, pi_sup]
  have one b (m : b ∈ s) : exc (I b) (P (Q b) ⊔ .pi K) ≤ e := by
    refine le_trans ?_ (land b m)
    rw [← excess_pi₂, pi_sup, sup_comm]
    exact excess_mono₃ (map_le_iff.2 fun x h => by simp [h]) le_rfl
  have two b (m : b ∈ s) : exc (P (Q b)) (I b ⊔ .pi K) ≤ e + d := by
    have a := fill b m
    have c := one b m
    rw [rank _ (hQ b m), inter_eq_comap, excess_comap₂] at a
    unfold exc at *
    rw [sup_left_comm]; linarith
  rw [rank _ fun a => (On _).finsetSup fun b m => hQ b m a, inter_eq_comap, excess_comap₂, Lin.Sub.map_finsetSup, sup, abs_le]
  have a := sum_le_card_nsmul _ _ _ one
  have b := sum_le_card_nsmul _ _ _ two
  rw [nsmul_eq_mul] at a b
  constructor
  · linarith [excess_sup_le_add s (fun b => P (Q b)) I (.pi K)]
  · linarith [excess_sup_le_add s I (fun b => P (Q b)) (.pi K), mul_nonneg (#s).cast_nonneg d₀]

theorem sum_jetCorank_le (E : F.Sub (ι × κ)) {N : F.Sub ι} {K : α → F.Sub ι} (le : ∀ a, N ≤ K a) :
    ∑ a, exc ⊤ (E ⊔ (K a).left κ) ≤ exc ⊤ (E ⊔ N.left κ) + Nat.card κ * (∑ a, exc ⊤ (K a) - exc ⊤ (inter K)) := by
  have coker (X : α → F.Sub (ι × κ)) : exc ⊤ (Lin.Sub.map (.pull Prod.snd) ⊤ ⊔ .pi X) = ∑ a, exc ⊤ (X a) - exc ⊤ (inter X) := by
    rw [← excess_pi₂, pi_top, inter_eq_comap, excess_comap₂]; simp only [exc, top_sup_eq]; ring
  have top (X : F.Sub ι) : exc ⊤ (X.left κ) = Nat.card κ * exc ⊤ X := by rw [← excess_left₂, left_top]
  have a := excess_mono₃ (le_refl ⊤) (sup_le_sup_left (pi_mono fun a => (le_sup_right : _ ≤ E ⊔ (K a).left κ)) (Lin.Sub.map (.pull Prod.snd) ⊤))
  rw [coker, coker, show (inter fun a => (K a).left κ) = (inter K).left κ from (left_finsetInf ..).symm] at a
  simp only [top, ← mul_sum] at a
  linarith [excess_mono₃ (le_refl ⊤) (le_inter_iff.2 fun a => sup_le_sup_left (left_mono (le a)) E)]

theorem left_sup_inf {X : L.Sub ι} {Y : β → L.Sub κ} (hX : On S X) (hY : ∀ b, On Sᶜ (Y b)) (s : Finset β) :
    s.inf (fun b => X.left κ ⊔ (Y b).right ι) = X.left κ ⊔ (s.inf Y).right ι := by
  induction s using cons_induction with
  | empty => simp
  | cons b s _ ih =>
    simpa [ih] using (isProduct_tens.flip.layer_inf (b := ⊤) Indep.top_left (On.indep_compl hX (hY b)) Indep.top_left
      (On.indep_compl hX ((On _).finsetInf (s := s) fun b _ => hY b)) le_top).symm

theorem staircase {C P : Class L} (φ : PPoint C P F) {N : L.Sub ι} {A : α → L.Sub ι} {K K' : α → L.Sub κ} {b : α → ℝ} {D D' : L.Sub (ι × κ)}
    (pN : P N) (pA : ∀ j, P (A j)) (pK : ∀ j, P (K j)) (pK' : ∀ j, P (K' j)) (pD : P D) (pD' : P D')
    (hA : ∀ j, On S (A j)) (hK : ∀ j, On Sᶜ (K j)) (hK' : ∀ j, On Sᶜ (K' j)) (chain : ∀ i j, A i ≤ A j ∨ A j ≤ A i) (le : ∀ j, N ≤ A j)
    (cork : ∀ s : Finset α, exc ⊤ (s.inf K) = ∑ j ∈ s, b j) (same : ∀ s : Finset α, φ (s.inf K') = φ (s.inf K)) :
    ∑ j, (exc ⊤ (A j) * b j - exc D ((A j).left κ ⊔ (K j).right ι) - exc D' ((A j).left κ ⊔ (K' j).right ι)) ≤
      exc ⊤ (φ D ⊔ φ D' ⊔ (φ N).left κ) := by
  classical
  let B (K : α → L.Sub κ) (s : Finset α) := φ (s.inf fun j => (A j).left κ ⊔ (K j).right ι)
  let M s := B K s ⊔ B K' s ⊔ (φ N).left κ
  have key (s : Finset α) : ∀ X, P X → On S X → (∀ j ∈ s, A j ≤ X) → ∑ j ∈ s, (rk X - rk (A j)) * b j ≤ exc ((φ X).left κ) (M s) := by
    induction s using induction_on_max_value (fun j => rk (A j)) with
    | empty => simp
    | insert j s n max ih =>
    intro X pX hX l
    replace max i (m : i ∈ s) : A i ≤ A j := (chain i j).elim id fun l => (eq_of_le_of_rk_le l (max i m)).ge
    have on {K : α → L.Sub κ} (hK : ∀ j, On Sᶜ (K j)) : On Sᶜ ((insert j s).inf K) := (On _).finsetInf fun j _ => hK j
    have mem {K : α → L.Sub κ} (pK : ∀ j, P (K j)) : P ((insert j s).inf K) := P.finsetInf fun j _ => pK j
    have box {K : α → L.Sub κ} (pK : ∀ j, P (K j)) (hK : ∀ j, On Sᶜ (K j)) :
        B K (insert j s) ≤ (φ (A j)).left κ ⊔ (φ ((insert j s).inf K)).right ι := by
      rw [← φ.map_left_sup_right (pA j) (mem pK) (On.indep_compl (hA j) (on hK)), ← left_sup_inf (hA j) hK]
      exact φ.mono (by in_class) (by in_class) (inf_mono_fun (forall_mem_insert .. |>.2 ⟨le_rfl, fun i m => sup_le_sup_right (left_mono (max i m)) _⟩))
    let Q := (φ (A j)).left κ ⊔ (φ ((insert j s).inf K)).right ι
    have MQ : M (insert j s) ≤ Q :=
      sup_le (sup_le (box pK hK) (by simpa only [same] using box pK' hK')) (le_sup_of_le_left (left_mono (φ.mono pN (pA j) (le j))))
    have MM : M (insert j s) ≤ M s := by
      refine sup_le_sup_right (sup_le_sup ?_ ?_) _ <;> exact φ.mono (by in_class) (by in_class) (inf_mono (subset_insert ..))
    have AX : (φ (A j)).left κ ≤ (φ X).left κ := left_mono (φ.mono (pA j) pX (l j (by simp)))
    have step : exc ((φ X).left κ) Q = (rk X - rk (A j)) * ∑ i ∈ insert j s, b i := by
      rw [exc, ← sup_assoc, sup_eq_left.2 AX, rk_left_sup_right (φ.indep pX (mem pK) (On.indep_compl hX (on hK))),
        rk_left_sup_right (φ.indep (pA j) (mem pK) (On.indep_compl (hA j) (on hK))), ← cork, excess_top₂, φ.rk_eq pX, φ.rk_eq (pA j), φ.rk_eq (mem pK)]
      ring
    have rest := (ih _ (pA j) (hA j) max).trans (excess_mono₃ (le_inf AX (le_sup_left : _ ≤ Q)) MM)
    rw [excess_eq_rank_sub_rank_inf₂] at step rest ⊢
    rw [inf_assoc, inf_eq_right.2 MQ] at rest
    simp only [sum_insert n, sub_mul, sum_sub_distrib, ← mul_sum] at step rest ⊢
    linarith
  have near {D : L.Sub (ι × κ)} {K : α → L.Sub κ} (pD : P D) (pK : ∀ j, P (K j)) : exc (φ D) (B K univ) ≤ ∑ j, exc D ((A j).left κ ⊔ (K j).right ι) :=
    (φ.exc_point_le₂ pD (by in_class)).trans ((excess_mono₃ le_inf_const le_rfl).trans (exc_finsetInf_le_sum₂ univ (fun _ => D) _))
  have a := key univ ⊤ (by simp) (by simp) (by simp)
  simp only [φ.map_top, left_top, ← excess_of_ge₂ le_top] at a
  simp only [sum_sub_distrib]
  linarith [excess_triangle₄ ⊤ (φ D ⊔ φ D' ⊔ (φ N).left κ) (M univ), near pD pK, near pD' pK',
    (excess_sup_right_le _ _ ((φ N).left κ)).trans (excess_sup_sup (φ D) (φ D') (B K univ) (B K' univ))]

end GaussianFoundations.Orbits
