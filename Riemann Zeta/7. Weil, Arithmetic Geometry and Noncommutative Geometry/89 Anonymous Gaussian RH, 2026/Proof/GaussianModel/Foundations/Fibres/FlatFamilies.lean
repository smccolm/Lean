-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sites.Independence
import GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Filter Topology Finset

section Lattice
variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {K N K' N' : α}

/-- `rk (K ⊓ K') - rk (N ⊓ K' ⊔ K ⊓ N')`, as used in `Fibres.overlap_eq`, `Fibres.overlap_top`. -/
def overlap (K N K' N' : α) : ℝ := rk (K ⊓ K') - rk (N ⊓ K' ⊔ K ⊓ N')

theorem overlap_comm : overlap K N K' N' = overlap K' N' K N := by
  rw [overlap, overlap, inf_comm K, sup_comm, inf_comm K, inf_comm N]

theorem overlap_eq (h : N ≤ K) (h' : N' ≤ K') :
    overlap K N K' N' = rk (K ⊓ K') - rk (K ⊓ N') - (rk (N ⊓ K') - rk (N ⊓ N')) := by
  have := rk_sup_add_inf (N ⊓ K') (K ⊓ N')
  rw [show N ⊓ K' ⊓ (K ⊓ N') = N ⊓ N' by order] at this
  rw [overlap]; linarith

theorem overlap_nonneg (h : N ≤ K) (h' : N' ≤ K') : 0 ≤ overlap K N K' N' := sub_nonneg.2 (rk_mono (by order))

@[simp] theorem overlap_top [OrderTop α] : overlap ⊤ N ⊤ N' = rk (⊤ : α) - rk (N ⊔ N') := by simp [overlap]

theorem excess_add_excess_le (h : N ≤ K) (h' : N' ≤ K') (l : N ≤ K') : exc K K' + exc N N' ≤ exc K N' := by
  have := excess_mono₃ (le_refl K) (sup_le l h')
  rw [exc, exc, ← sup_assoc, sup_eq_left.2 h] at this
  unfold exc; linarith

end Lattice

variable {F : Lin} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {b : ℝ}

section Ranked
variable [Ranked F] {Γ : F.Sub (κ × ι)} {N N' : F.Sub κ}

/-- `Nat.card κ - rk N`, as used in `Fibres.corank_top`, `Fibres.corank_anti`. -/
def corank (N : F.Sub κ) : ℝ := Nat.card κ - rk N

theorem corank_eq_excess_top (N : F.Sub κ) : corank N = exc ⊤ N := by simp [corank, exc]
@[simp] theorem corank_nonneg (N : F.Sub κ) : 0 ≤ corank N := sub_nonneg.2 (rk_le_card N)
@[simp] theorem corank_top : corank (⊤ : F.Sub κ) = 0 := by simp [corank]
@[gcongr] theorem corank_anti (h : N' ≤ N) : corank N ≤ corank N' := sub_le_sub_left (rk_mono h) _
theorem corank_sup_add_inf (N N' : F.Sub κ) : corank (N ⊔ N') + corank (N ⊓ N') = corank N + corank N' := by
  unfold corank; linarith [rk_sup_add_inf N N']
theorem corank_inf_le (N N' : F.Sub κ) : corank (N ⊓ N') ≤ corank N + corank N' := by
  linarith [corank_sup_add_inf N N', corank_nonneg (N ⊔ N')]
theorem corank_le_corank_add_excess₂ (N N' : F.Sub κ) : corank N' ≤ corank N + exc N N' := by simpa only [corank_eq_excess_top] using excess_triangle₄ ⊤ N N'
theorem corank_finsetInf_le {β : Type*} (s : Finset β) (N : β → F.Sub κ) : corank (s.inf N) ≤ ∑ i ∈ s, corank (N i) := by
  simpa [corank_eq_excess_top] using exc_finsetInf_le_sum₂ s (fun _ => ⊤) N

/-- `exc Γ (N.left ι) - b * corank N`, as used in `Fibres.defect_eq`, `Fibres.Enough.le_defect`. -/
def defect (Γ : F.Sub (κ × ι)) (b : ℝ) (N : F.Sub κ) : ℝ := exc Γ (N.left ι) - b * corank N

theorem defect_eq (Γ : F.Sub (κ × ι)) (b N) : defect Γ b N = rk Γ - rk (Γ ⊓ N.left ι) - b * corank N := by rw [defect, excess_eq_rank_sub_rank_inf₂]

theorem defect_sup_add_inf (Γ : F.Sub (κ × ι)) (b N N') :
    defect Γ b (N ⊔ N') + defect Γ b (N ⊓ N') ≤ defect Γ b N + defect Γ b N' := by
  have h := rk_sup_add_inf (Γ ⊓ N.left ι) (Γ ⊓ N'.left ι)
  rw [← inf_inf_distrib_left] at h
  have := rk_mono (le_inf_sup (a := Γ) (b := N.left ι) (c := N'.left ι))
  simp only [defect_eq, left_sup, left_inf]
  linarith [congrArg (b * ·) (corank_sup_add_inf N N')]

end Ranked

variable [Tensor F]

section Cell
variable {Γ : F.Sub (κ × ι)} {K N K' N' : F.Sub κ} {X X' : F.Sub ι}

theorem left_inf_sup_right (hN : On S N) (hK : On S K) (hX : On Sᶜ X) :
    (N ⊓ K).left ι ⊔ X.right κ = (N.left ι ⊔ X.right κ) ⊓ (K.left ι ⊔ X.right κ) := by
  simpa [sup_comm] using layer_tens_inf (Y := ⊤) .top_right (On.indep_compl hN hX) .top_right (On.indep_compl hK hX) le_top

theorem excess_cell_le (hK : On S K) (hN : On S N) (hK' : On S K') (hN' : On S N') (hX : On Sᶜ X) (l' : N' ≤ K') :
    exc (Γ ⊓ (K ⊓ K').left ι) ((N ⊓ K' ⊔ K ⊓ N').left ι ⊔ X.right κ) ≤
      exc (Γ ⊓ (K ⊓ K').left ι) (N.left ι ⊔ X.right κ) - exc (Γ ⊓ (K ⊓ N').left ι) (N.left ι ⊔ X.right κ) := by
  have e : N ⊓ K' ⊔ K ⊓ N' = (K ⊓ N' ⊔ N) ⊓ K' := by rw [sup_inf_assoc_of_le _ (by order), sup_comm]
  have h := excess_add_excess_le (K := Γ ⊓ (K ⊓ K').left ι) (N := Γ ⊓ (K ⊓ N').left ι) (K' := (K ⊓ N' ⊔ N).left ι ⊔ X.right κ)
    (N' := N.left ι ⊔ X.right κ) (by gcongr) (by gcongr; order) (by rw [left_sup]; order)
  rw [e, left_inf_sup_right (by in_class) hK' hX]
  refine (excess_inf_le₂ ..).trans ?_
  rw [excess_eq_zero₂ (b := K'.left ι ⊔ _) |>.2 (by rw [left_inf]; order)]
  linarith

theorem mul_excess_le₃ (hK : On S K) (hN : On S N) (hX : On Sᶜ X) (hX' : On Sᶜ X') (l : N ≤ K) (r : rk X = b) :
    (rk K - rk N) * exc X X' ≤ exc (Γ ⊓ K.left ι) (N.left ι ⊔ X.right κ) + exc (Γ ⊓ K.left ι) (N.left ι ⊔ X'.right κ) +
      (defect Γ b K - defect Γ b N) := by
  have p := (isProduct_tens (L := F) (ι := κ) (κ := ι)).flip
  have e := p.layer_inf (a := X) (a' := X') (b := ⊤) (b' := N) .top_left (by indep) .top_left (by indep) le_top
  have r' := p.rk_layer (a := X ⊓ X') (b := K) (b' := N) (by indep) (by indep) l
  simp only [tens_top, top_tens, rk_top] at e r'
  have h := excess_inf_le₂ (Γ ⊓ K.left ι) (N.left ι ⊔ X.right κ) (N.left ι ⊔ X'.right κ)
  rw [← e, excess_eq_rank_sub_rank_inf₂] at h
  have k : exc (Γ ⊓ K.left ι ⊓ (N.left ι ⊔ (X ⊓ X').right κ)) (N.left ι) ≤ exc (N.left ι ⊔ K.tens (X ⊓ X')) (N.left ι) := by
    refine excess_mono₃ ?_ le_rfl
    rw [tens, inf_comm (K.left ι), ← sup_inf_assoc_of_le _ (left_mono l)]; order
  have l' := left_mono (κ := ι) l
  rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ le_sup_left, r', rk_left, show _ ⊓ N.left ι = Γ ⊓ N.left ι by order] at k
  rw [defect_eq, defect_eq, excess_eq_rank_sub_rank_inf₂ X, r, corank, corank]
  linarith

theorem overlap_mul_le {K K' : ℕ → F.Sub κ} {X X' : ℕ → F.Sub ι} {n n' : ℕ} {d : ℝ} (hK : ∀ a, On S (K a)) (hK' : ∀ a, On S (K' a))
    (l : Antitone K) (l' : Antitone K') (hX : ∀ a < n, On Sᶜ (X a) ∧ rk (X a) = b) (hX' : ∀ c < n', On Sᶜ (X' c))
    (hd : ∀ a < n, ∀ c < n', d ≤ exc (X a) (X' c)) :
    overlap (K 0) (K n) (K' 0) (K' n') * d ≤ ∑ a ∈ range n, exc (Γ ⊓ (K a).left ι) ((K (a + 1)).left ι ⊔ (X a).right κ) +
      ∑ c ∈ range n', exc (Γ ⊓ (K' c).left ι) ((K' (c + 1)).left ι ⊔ (X' c).right κ) +
      ∑ a ∈ range n, ∑ c ∈ range n', (defect Γ b (K a ⊓ K' c) - defect Γ b (K (a + 1) ⊓ K' c ⊔ K a ⊓ K' (c + 1))) := by
  let f (K K' : ℕ → F.Sub κ) (X : ℕ → F.Sub ι) a c := exc (Γ ⊓ (K a ⊓ K' c).left ι) ((K (a + 1)).left ι ⊔ (X a).right κ)
  have row K K' X a m : ∑ c ∈ range m, (f K K' X a c - f K K' X a (c + 1)) ≤
      exc (Γ ⊓ (K a).left ι) ((K (a + 1)).left ι ⊔ (X a).right κ) := by
    rw [sum_range_sub']; exact (sub_le_self _ (exc_nonneg ..)).trans (excess_mono₃ (by gcongr; order) le_rfl)
  have e : overlap (K 0) (K n) (K' 0) (K' n') = ∑ a ∈ range n, ∑ c ∈ range n', overlap (K a) (K (a + 1)) (K' c) (K' (c + 1)) := by
    simp only [fun a c : ℕ => overlap_eq (l a.le_succ) (l' c.le_succ), sum_sub_distrib (f := fun _ => _ - _)]
    simp only [sum_range_sub' fun c => rk (K _ ⊓ K' c)]
    rw [sum_range_sub' fun a => rk (K a ⊓ K' 0) - rk (K a ⊓ K' n'), overlap_eq (l n.zero_le) (l' n'.zero_le)]
  grw [← sum_le_sum fun a _ => row K K' X a n', ← sum_le_sum fun c _ => row K' K X' c n]
  rw [e, sum_comm (s := range n')]
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun a ha => sum_le_sum fun c hc => ?_
  rw [mem_range] at ha hc
  have la : K (a + 1) ≤ K a := l a.le_succ
  have lc : K' (c + 1) ≤ K' c := l' c.le_succ
  have h := mul_excess_le₃ (Γ := Γ) (S := S) (K := K a ⊓ K' c) (N := K (a + 1) ⊓ K' c ⊔ K a ⊓ K' (c + 1)) (by in_class) (by in_class)
    (hX a ha).1 (hX' c hc) (by order) (hX a ha).2
  have h1 := excess_cell_le (Γ := Γ) (hK a) (hK (a + 1)) (hK' _) (hK' _) (hX a ha).1 lc
  have h2 := excess_cell_le (Γ := Γ) (hK' c) (hK' (c + 1)) (hK _) (hK _) (hX' c hc) la
  conv_lhs at h2 => rw [inf_comm (K' c), inf_comm (K' c), inf_comm (K' _), sup_comm (K a ⊓ _)]
  have := mul_le_mul_of_nonneg_left (hd a ha c hc) (overlap_nonneg la lc)
  simp only [f, overlap] at this ⊢
  linarith

end Cell

variable {Γ : ∀ w : ℕ, F.Sub (Fin w × ι)} {K N K' N' : ∀ w : ℕ, F.Sub (Fin w)}

/-- Predicate for flat families used in `Fibres.Flat.sup`, `Fibres.Flat.inf`. -/
def Enough (Γ : ∀ w : ℕ, F.Sub (Fin w × ι)) (b : ℝ) (S : Set Site) : Prop :=
  ∀ ε > 0, ∀ᶠ w in atTop, ∀ N, On S N → -(ε * (1 + corank N)) ≤ defect (Γ w) b N

/-- Conditions for flat families with fields `on`, `bounded`, `small`. See `Fibres.Flat.sup`. -/
structure Flat (Γ : ∀ w : ℕ, F.Sub (Fin w × ι)) (b : ℝ) (S : Set Site) (N : ∀ w : ℕ, F.Sub (Fin w)) : Prop where
  on (w) : On S (N w)
  bounded : ∃ C, ∀ w, corank (N w) ≤ C
  small : ∀ ε > 0, ∀ᶠ w in atTop, defect (Γ w) b (N w) ≤ ε

theorem Enough.le_defect (E : Enough Γ b S) (on : ∀ w, On S (N w)) (h : ∃ C, ∀ w, corank (N w) ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in atTop, -ε ≤ defect (Γ w) b (N w) := by
  obtain ⟨C, h⟩ := h
  have := (corank_nonneg _).trans (h 0)
  filter_upwards [E (ε / (1 + C)) (by positivity)] with w hw
  grw [← hw _ (on w), h w, div_mul_cancel₀ _ (by positivity)]

theorem Flat.tendsto (h : Flat Γ b S N) (E : Enough Γ b S) : Tendsto (fun w => defect (Γ w) b (N w)) atTop (𝓝 0) :=
  (Metric.nhds_basis_closedBall.tendsto_right_iff).2 fun ε hε => by
    simpa [abs_le] using (E.le_defect h.on h.bounded hε).and (h.small ε hε)

theorem Flat.sup_inf (h : Flat Γ b S N) (h' : Flat Γ b S N') (E : Enough Γ b S) : Flat Γ b S (N ⊔ N') ∧ Flat Γ b S (N ⊓ N') := by
  obtain ⟨C, c⟩ := h.bounded
  obtain ⟨C', c'⟩ := h'.bounded
  have os w := (On S).sup (h.on w) (h'.on w)
  have oi w := (On S).inf (h.on w) (h'.on w)
  have bs : ∃ C, ∀ w, corank (N w ⊔ N' w) ≤ C := ⟨C, fun w => (corank_anti le_sup_left).trans (c w)⟩
  have bi : ∃ C, ∀ w, corank (N w ⊓ N' w) ≤ C := ⟨_, fun w => (corank_inf_le ..).trans (add_le_add (c w) (c' w))⟩
  refine ⟨⟨os, bs, ?_⟩, oi, bi, ?_⟩ <;> intro ε hε <;> have p : 0 < ε / 3 := by positivity
  all_goals
    filter_upwards [h.small _ p, h'.small _ p, E.le_defect os bs p, E.le_defect oi bi p] with w _ _ _ _
    simp only [Pi.sup_apply, Pi.inf_apply]
    linarith [defect_sup_add_inf (Γ w) b (N w) (N' w)]

theorem Flat.sup (h : Flat Γ b S N) (h' : Flat Γ b S N') (E : Enough Γ b S) : Flat Γ b S (N ⊔ N') := (h.sup_inf h' E).1
theorem Flat.inf (h : Flat Γ b S N) (h' : Flat Γ b S N') (E : Enough Γ b S) : Flat Γ b S (N ⊓ N') := (h.sup_inf h' E).2

/-- Predicate for flat families used in `Fibres.Layered.inf`, `Fibres.Layered.tendsto_overlap`. -/
def Layered (Γ : ∀ w : ℕ, F.Sub (Fin w × ι)) (b : ℝ) (S : Set Site) (K N : ∀ w : ℕ, F.Sub (Fin w)) (𝒳 : Set (F.Sub ι)) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (C : ℕ → ∀ w : ℕ, F.Sub (Fin w)) (X : ℕ → F.Sub ι), C 0 = K ∧ C n = N ∧ Antitone C ∧ (∀ a, Flat Γ b S (C a)) ∧
    (∀ a < n, X a ∈ 𝒳) ∧ ∀ᶠ w in atTop, ∑ a ∈ range n, exc (Γ w ⊓ (C a w).left ι) ((C (a + 1) w).left ι ⊔ (X a).right (Fin w)) ≤ ε

theorem Layered.inf {𝒳 : Set (F.Sub ι)} (h : Layered Γ b S K N 𝒳) (f' : Flat Γ b S N') (E : Enough Γ b S) (hX : ∀ X ∈ 𝒳, On Sᶜ X) :
    Layered Γ b S (K ⊓ N') (N ⊓ N') 𝒳 := fun ε hε => by
  obtain ⟨n, C, X, rfl, rfl, l, f, m, s⟩ := h ε hε
  refine ⟨n, (C · ⊓ N'), X, rfl, rfl, l.inf antitone_const, fun a => (f a).inf f' E, m, s.mono fun w => le_trans (sum_le_sum fun a h => ?_)⟩
  simp only [Pi.inf_apply]
  rw [left_inf_sup_right ((f _).on w) (f'.on w) (hX _ (m a (mem_range.1 h))), left_inf, ← inf_assoc]
  exact (excess_inf_inf ..).trans (by rw [excess_eq_zero₂.2 le_sup_left, add_zero])

theorem Layered.tendsto_overlap {𝒳 𝒳' : Set (F.Sub ι)} (h : Layered Γ b S K N 𝒳) (h' : Layered Γ b S K' N' 𝒳') (E : Enough Γ b S)
    (hX : ∀ X ∈ 𝒳, On Sᶜ X ∧ rk X = b) (hX' : ∀ X ∈ 𝒳', On Sᶜ X) {d : ℝ} (d0 : 0 < d) (hd : ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳', d ≤ exc X X') :
    Tendsto (fun w => overlap (K w) (N w) (K' w) (N' w)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have p : 0 < ε * d / 3 := by positivity
  obtain ⟨n, C, X, rfl, rfl, l, f, m, s⟩ := h _ p
  obtain ⟨n', C', X', rfl, rfl, l', f', m', s'⟩ := h' _ p
  have i a c := (f a).inf (f' c) E
  have t := tendsto_finsetSum (range n) fun a _ => tendsto_finsetSum (range n') fun c _ =>
    ((i a c).tendsto E).sub (((i (a + 1) c).sup (i a (c + 1)) E).tendsto E)
  simp only [sub_self, sum_const_zero, Pi.sup_apply, Pi.inf_apply] at t
  filter_upwards [s, s', t.eventually_lt_const p] with w s s' t
  have := overlap_mul_le (Γ := Γ w) (K := (C · w)) (K' := (C' · w)) (fun a => (f a).on w) (fun a => (f' a).on w) (fun _ _ h => l h w)
    (fun _ _ h => l' h w) (fun a h => hX _ (m a h)) (fun a h => hX' _ (m' a h)) fun a h c h' => hd _ (m a h) _ (m' c h')
  rw [Real.dist_0_eq_abs, abs_of_nonneg (overlap_nonneg (l n.zero_le w) (l' n'.zero_le w))]
  exact lt_of_mul_lt_mul_right (by linarith) d0.le

end GaussianFoundations.Fibres
