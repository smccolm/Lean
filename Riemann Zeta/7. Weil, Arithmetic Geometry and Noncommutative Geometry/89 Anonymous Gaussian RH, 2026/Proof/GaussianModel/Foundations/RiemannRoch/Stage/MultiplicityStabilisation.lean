-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Stage.Block
import GaussianModel.Foundations.RiemannRoch.Stage.Hull

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Finset Real Filter Topology
variable {L : Lin} [World L] {η Q s D a : ℝ}

theorem Block.le_hull {R I : L.Sub Unit} (h : Block η Q s D I) (η0 : 0 < η) (η5 : η ≤ 1 / 5) (Q0 : 0 < Q) (s0 : 0 < s) (b : Bdl R)
    (sR : SlopesLe 0 R ⊤ s) (i : Indep R I) (p : 0 ≤ a) : D / s * hull a R ≤ (1 + 5 * η) * hull ((η + 1 + Q) / η * a) (R ⊔ I) := by
  obtain ⟨S, T, hS, hT, d, oR, oI⟩ := i.exists_countable
  obtain ⟨g, c, -⟩ := exists_copies ℕ hS hT hS d
  have D0 := h.pos
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, (1 + 2 * η) * s / D ≤ j ∧ j < (1 + 2 * η) * s / D + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  rw [div_le_iff₀ D0] at lo
  replace hi : j * D ≤ (1 + 3 * η) * s := by grw [hi, add_mul, div_mul_cancel₀ _ D0.ne']; linarith [h.le]
  have p' : 0 ≤ (η + 1 + Q) / η * a := by positivity
  have iR (d : Finset ℕ) : Indep (d.inf fun k => perm (g k) I) R := .finsetInf fun k _ => (c.indep_shared oR oI k).symm
  have cuts (j : ℕ) : hull ((η + 1 + Q) / η * a) (R ⊔ (range j).inf fun k => perm (g k) I) ≤ j * hull ((η + 1 + Q) / η * a) (R ⊔ I) := by
    induction j with
    | zero => simpa using hull_le (R := (⊤ : L.Sub Unit)) p' Neutral.top
    | succ j ih =>
      have := inf_sup_pow (c.indep_shared oR oI j).symm (iR (range j))
      simp only [show R.pow Unit = R by simp, sup_comm _ R] at this
      grw [range_add_one, inf_insert, this, hull_inf_le p', ih, hull_sup_perm p' i (c.indep_shared oR oI j)]
      push_cast; linarith
  have small := h.rk_step_le η0 (by linarith) s0 (c.indep oI oI) (d := range j) (by rw [card_range]; nlinarith only [hi, η5, s0])
  have high := SlopesLe.finsetInf (s := range j) (fun k _ => h.slopes.perm (isSubbundlePair_top h.bdl) (g k)) fun k _ => (isSubbundlePair_top h.bdl).perm (g k)
  simp only [Lax.map_top, Finset.inf_top, card_range] at high small
  have q := isSubbundlePair_bot (Bdl.finsetInf (s := range j) fun k _ => (subbundle_perm_iff (g k)).2 h.bdl)
  specialize cuts j; specialize iR (range j)
  generalize ((range j).inf fun k => perm (g k) I) = Y at *
  have i' := Indep.step .bot_left iR q (η * s - j * D)
  have : hull a (R ⊔ step ⊥ Y (η * s - j * D)) ≤ hull ((η + 1 + Q) / η * a) (R ⊔ Y) := RiemannRochFamily.le_hull fun X n => by
    have := excess_le_of_slopes₃ (δ := η * s) n b (subquotient_step_right q _) i' iR sR high ((slopesLe_step q _).mono (by linarith))
    rw [show R.pow Unit = R by simp, ← le_div_iff₀' (by positivity)] at this
    grw [hull_le p n, this]; apply le_of_eq; field_simp
  have H := hull_nonneg p R
  have H' := hull_nonneg p' (R ⊔ I)
  grw [← hull_sup p i'.symm, small, cuts] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 - η)
  linear_combination D * this + hull ((η + 1 + Q) / η * a) (R ⊔ I) * (hi + 5 * η * s * η5)

theorem hull_sup_subset {R : L.Sub Unit} {Y : ℕ → L.Sub Unit} {d t : Finset ℕ} {e : ℝ} (p : 0 ≤ a) (e0 : 0 ≤ e) (i : ∀ j, Indep R (Y j))
    (iY : Pairwise fun j k => Indep (Y j) (Y k)) (r : ∀ j ∈ d, e ≤ 1 - rk (Y j)) (l : t ⊆ d) :
    e ^ #(d \ t) * hull a (R ⊔ t.sup Y) ≤ hull a (R ⊔ d.sup Y) := by
  have := hull_sup (R := R ⊔ t.sup Y) (Y := (d \ t).sup Y) p <| .symm <| .finsetSup fun j m =>
    .symm <| (i j).sup_left <| .finsetSup fun k n => iY (ne_of_mem_of_not_mem n (mem_sdiff.1 m).2)
  rw [sup_assoc, ← sup_union, union_sdiff_of_subset l, rk_finsetSup_indep (iY.set_pairwise _), sub_sub_cancel] at this
  refine (mul_le_mul_of_nonneg_right ?_ (hull_nonneg p _)).trans this
  rw [← prod_const]; gcongr with j m; exact r j (mem_sdiff.1 m).1

variable {Z : Flow} {F : Family Z} {B : Bounds} {g : ℕ → Equiv.Perm Site}

/-- Conditions for multiplicity stabilisation with fields including `le`, `bdl`, `sites`, `slopes`. See `RiemannRochFamily.System.bot`. -/
structure System (F : Family Z) (S : Set Site) (g : ℕ → Equiv.Perm Site) (p q : ℕ) (lo hi s : ℝ) (R : F.L.Sub Unit) : Prop where
  le : p ≤ q
  bdl : Bdl R
  sites : On (⋃ k ∈ Set.Ico p q, g k '' S) R
  slopes : SlopesLe 0 R ⊤ s
  members (k) : p ≤ k → k < q → ∃ z, lo ≤ Z.pos z ∧ Z.pos z ≤ hi ∧ perm (g k) (F.A z) ≤ R

namespace System
variable {S : Set Site} {p q p' q' : ℕ} {lo hi lo' hi' s' : ℝ} {R T : F.L.Sub Unit}

theorem bot (h : 0 ≤ s) : System F S g p p lo hi s ⊥ := ⟨le_rfl, Bdl.bot, (On _).bot, (slopesLe_bot _).mono h, by omega⟩

theorem mono (h : System F S g p q lo hi s R) (l : lo' ≤ lo) (l' : hi ≤ hi') (k : s ≤ s') : System F S g p q lo' hi' s' R :=
  { h with slopes := h.slopes.mono k, members k a b := (h.members k a b).imp fun _ z => ⟨l.trans z.1, z.2.1.trans l', z.2.2⟩ }

variable (d : Pairwise fun j k => Disjoint (g j '' S) (g k '' S)) (h : System F S g p q lo hi s R)
include d h

protected theorem indep (h' : System F S g p' q' lo' hi' s' T) (l : q ≤ p') : Indep R T :=
  On.indep h.sites h'.sites <| Set.disjoint_iUnion₂_left.2 fun _ j => Set.disjoint_iUnion₂_right.2 fun _ k => d (j.2.trans_le (l.trans k.1)).ne

theorem sup (h' : System F S g q q' lo hi s' T) : System F S g p q' lo hi (s + s') (R ⊔ T) where
  le := h.le.trans h'.le
  bdl := Bdl.sup h.bdl h'.bdl
  sites := by rw [← Set.Ico_union_Ico_eq_Ico h.le h'.le, Set.biUnion_union]; exact (On _).sup (On.inl h.sites) (On.inr h'.sites)
  slopes := (adds_quot_quot h.bdl h'.bdl (h.indep d h' le_rfl)).le h.slopes h'.slopes
  members k a b := (lt_or_ge k q).elim (fun l => (h.members k a l).imp fun _ z => ⟨z.1, z.2.1, le_sup_of_le_left z.2.2⟩)
    fun l => (h'.members k l b).imp fun _ z => ⟨z.1, z.2.1, le_sup_of_le_right z.2.2⟩

end System

theorem exists_slow (h : F.Obeys B) (d : Pairwise fun j k => Disjoint (g j '' B.S) (g k '' B.S)) {k : ℝ → ℕ} {T : ℝ → ℕ → F.L.Sub Unit}
    {k₁ : ℕ} {G θ N w : ℝ} (G1 : 1 ≤ G) (θ1 : 1 < θ) (N0 : 0 < N) (w0 : 0 ≤ w) (hk : ∀ ξ, 0 < k ξ ∧ k ξ ≤ k₁)
    (hT : ∀ ξ p, System F B.S g p (p + k ξ) (ξ - w) (ξ + w) ((G - 1) * exp ξ) (T ξ p)) :
    ∃ ξ p Λ R, 0 < Λ ∧ System F B.S g 0 p (-w) (ξ + w) (exp ξ) R ∧ 0 < hull Λ R ∧
      hull (N * Λ) (R ⊔ T ξ p) ≤ θ * G * (1 - B.r) ^ k ξ * hull Λ R := by
  by_contra! fast
  have E0 := h.corank_pos
  obtain ⟨ℓ, ℓ0, rfl⟩ : ∃ ℓ ≥ 0, exp ℓ = G := ⟨_, log_nonneg G1, exp_log (by positivity)⟩
  have stages (i : ℕ) : ∃ p R, i ≤ p ∧ p ≤ i * k₁ ∧ System F B.S g 0 p (-w) (i * ℓ + w) (exp (i * ℓ)) R ∧
      (θ * exp ℓ) ^ i * (1 - B.r) ^ p ≤ hull (N ^ i) R := by
    induction i with
    | zero => exact ⟨0, ⊥, le_rfl, by simp, .bot (exp_pos _).le, le_hull (by simp)⟩
    | succ i ih =>
      obtain ⟨p, R, lo, hi, r, l⟩ := ih
      have iℓ : 0 ≤ i * ℓ := by positivity
      refine ⟨p + k (i * ℓ), _, by linarith [(hk (i * ℓ)).1], by linarith [(hk (i * ℓ)).2],
        (r.sup d ((hT (i * ℓ) p).mono (by linarith) le_rfl le_rfl)).mono le_rfl (by push_cast; linarith) ?_, ?_⟩
      · rw [Nat.cast_succ, add_one_mul, exp_add]; linarith
      · grw [pow_succ' N, ← fast _ p _ R (by positivity) r (lt_of_lt_of_le (by positivity) l), ← l]
        apply le_of_eq; ring
  obtain ⟨δ, ⟨δθ, δN⟩, δ0 : 0 < δ⟩ := ((((Continuous.tendsto' (f := fun δ => exp (k₁ * δ)) (by fun_prop) 0 1 (by simp)).eventually_lt_const θ1
    |>.filter_mono nhdsWithin_le_nhds).and ((tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop N)).and self_mem_nhdsWithin).exists
  obtain ⟨i, big⟩ := pow_unbounded_of_one_lt (|B.Γ δ| * exp (2 * w) + 1) ((one_lt_div (exp_pos _)).2 δθ)
  obtain ⟨p, R, lo, hi, r, l⟩ := stages i
  choose! z z0 z1 zR using fun j => r.members j j.zero_le
  obtain ⟨K, n, rK, eK⟩ := h.growth δ δ0 (range p) g z (exp (-w)) (exp (2 * w + i * ℓ)) d (exp_pos _) (one_le_exp (by positivity)) fun j m =>
    ⟨exp_le_exp.2 (z0 j (mem_range.1 m)), by rw [← exp_add]; exact exp_le_exp.2 (by linarith [z1 j (mem_range.1 m)])⟩
  rw [card_range] at rK eK
  have price : N ^ i * exp (-(p / δ)) ≤ exp (i * ℓ) * exp (i * (k₁ * δ)) := by
    grw [show N ≤ exp δ⁻¹ from δN, ← lo, ← exp_nat_mul, ← exp_add, ← exp_add, ← div_eq_mul_inv, add_neg_cancel, exp_le_exp]; positivity
  have size : exp (δ * p) ≤ exp (i * (k₁ * δ)) := by grw [hi]; push_cast; apply le_of_eq; ring_nf
  grw [le_abs_self (B.Γ δ), size, exp_add] at rK
  grw [Finset.sup_le fun j m => zR j (mem_range.1 m)] at eK
  grw [hull_le (by positivity) n, Nat.card_unique, Nat.cast_one, rK, eK, ← mul_assoc (N ^ i), price, mul_pow, ← exp_nat_mul] at l
  rw [div_pow, lt_div_iff₀ (by positivity), ← exp_nat_mul] at big
  linarith [mul_lt_mul_of_pos_left big (by positivity : 0 < exp (i * ℓ) * (1 - B.r) ^ p)]

/-- Conditions for multiplicity stabilisation with fields including `bdl`, `le`, `sites`, `rk_le`. See `RiemannRochFamily.trims_step`. -/
structure Trims (η : ℝ) (A Y : L.Sub Unit) : Prop where
  bdl : Bdl Y
  le : A ≤ Y
  sites {S} : On S A → On S Y
  rk_le : rk Y - rk A ≤ η
  ht_le : ht Y ≤ ht A

theorem trims_step {A : L.Sub Unit} (b : Bdl A) (p : 0 < a) (l : ht A ≤ a * η) : Trims η A (step A ⊤ a) :=
  have q := isSubbundlePair_top b
  ⟨bundle_step q _, le_step q _, fun o => on_step q o (On _).top _, le_of_mul_le_mul_left ((mul_step_le_ht q a).trans l) p,
    (ht_step_le_left q a).trans (sub_le_self _ (mul_nonneg p.le (sub_nonneg.2 (rk_mono (le_step q _)))))⟩

theorem exists_sharp (h : F.Obeys B) (robust : F.HasRobustPositions) {ε : ℝ} (ε0 : 0 < ε) (z : ℕ → Z) (n : ℕ) : ∃ Q > 0, ∃ M : ℝ, ∀ N > 0,
    ∃ (ξ Λ D : ℝ) (R I : F.L.Sub Unit), 0 < Λ ∧ Bdl R ∧ SlopesLe 0 R ⊤ ξ.exp ∧ Indep R I ∧ Block ε Q ξ.exp D I ∧ ξ.exp / D ≤ M ∧ 0 < hull Λ R ∧
      hull (N * Λ) (R ⊔ I) ≤ (1 + ε) * (D / ξ.exp * hull Λ R) ∧ ∀ j < n, ∃ Y g, Trims ε (F.A (z j * Z.real ξ)) Y ∧ Indep (R ⊔ I) (perm g Y) ∧
        hull (N * Λ) (R ⊔ I ⊔ perm g Y) ≤ (1 - B.r) * ((1 + ε) * (D / ξ.exp * hull Λ R)) := by
  have E0 := h.corank_pos
  have E1 := sub_le_self 1 h.r_pos.le
  obtain ⟨η, η0, ηε, η2, ηn⟩ : ∃ η > (0 : ℝ), η ≤ ε ∧ η ≤ 1 / 2 ∧ (1 + η) ^ 2 < (1 + ε) * (1 - η) ^ (n + 1) :=
    ((eventually_le_nhds ε0).and <| (eventually_le_nhds one_half_pos).and <| ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  have η1 : 0 < 1 - η := by linarith
  obtain ⟨t, t0, large⟩ := ((eventually_gt_atTop (0 : ℝ)).and <| (eventually_all_finset (range n)).2 fun j _ =>
    (eventually_ge_atTop |Z.pos (z j)|).and (eventually_ge_atTop (B.C * Z.exp (z j) / (η * (1 - B.r))))).exists
  obtain ⟨Q, Q0, hQ⟩ : ∃ Q > 0, η * Q = 1 + n * t := ⟨(1 + n * t) / η, by positivity, by field_simp⟩
  obtain ⟨k₁, blocks⟩ := exists_blocks h robust η0 η2 Q0
  choose x k hx k0 hk blocks using blocks
  obtain ⟨g, ⟨-, -, d⟩, -⟩ := exists_copies ℕ Set.countable_empty B.countable B.countable (Set.empty_disjoint _)
  replace blocks ξ p : ∃ I, Block η Q ξ.exp ((1 - η) * (Q * ξ.exp) * (1 - B.r) ^ k ξ) I ∧
      System F B.S g p (p + k ξ) (ξ - (k₁ + t)) (ξ + (k₁ + t)) (Q * ξ.exp) I := by
    have q := isSubbundlePair_top (Bdl.finsetSup (s := Ico p (p + k ξ)) fun j _ => (subbundle_perm_iff (g j)).2 (h.bdl (Z.real (x ξ))))
    refine ⟨_, blocks ξ g (Ico p (p + k ξ)) (by simp) d, by simp, bundle_step q _, on_step q ((On _).finsetSup fun j m => ?_) (On _).top _,
      slopesLe_step q _, fun j a b => ⟨Z.real (x ξ), ?_, ?_, le_trans (le_sup_of_le (mem_Ico.2 ⟨a, b⟩) le_rfl) (le_step q _)⟩⟩
    · exact On.mono (On.image (h.on_A _) _) (Set.subset_iUnion₂_of_subset j (mem_Ico.1 m) le_rfl)
    all_goals linarith [abs_le.1 (hx ξ), Z.pos_real (x ξ)]
  choose I block hI using blocks
  let Y (ξ : ℝ) j := step (F.A (z j * Z.real ξ)) ⊤ (t * ξ.exp)
  have oY ξ j : On B.S (Y ξ j) := on_step (isSubbundlePair_top (h.bdl _)) (h.on_A _) (On _).top _
  have trims ξ j (m : j ∈ range n) : Trims (η * (1 - B.r)) (F.A (z j * Z.real ξ)) (Y ξ j) := trims_step (h.bdl _) (by positivity) <| by
    grw [h.ht_le, ← (large j m).2, Z.exp_mul, Z.exp_real]; apply le_of_eq; field_simp
  have hY ξ p m (l : m ≤ n) : System F B.S g p (p + m) (ξ - (k₁ + t)) (ξ + (k₁ + t)) (m * (t * ξ.exp))
      ((range m).sup fun j => perm (g (p + j)) (Y ξ j)) := by
    induction m with
    | zero => exact .bot (by simp)
    | succ m ih =>
      have y := trims ξ m (mem_range.2 l)
      rw [range_add_one, sup_insert, sup_comm, Nat.cast_succ, add_one_mul]
      refine (ih (by omega)).sup d ⟨by simp, (subbundle_perm_iff _).2 y.bdl, On.mono (On.image (oY ξ m) _) (Set.subset_iUnion₂_of_subset (p + m) (by simp) le_rfl),
        by simpa using (slopesLe_step (isSubbundlePair_top (h.bdl _)) _).perm (isSubbundlePair_top y.bdl) (g (p + m)),
        fun j a b => ⟨z m * Z.real ξ, ?_, ?_, by simpa [show j = p + m by omega] using y.le⟩⟩
      all_goals rw [Z.pos_mul, Z.pos_real]; linarith [abs_le.1 (large m (mem_range.2 l)).1, k₁.cast_nonneg (α := ℝ)]
  refine ⟨Q, Q0, 1 / ((1 - η) * Q * (1 - B.r) ^ k₁), fun N N0 => ?_⟩
  obtain ⟨ξ, p, Λ, R, Λ0, r, H0, slow⟩ := exists_slow h d (k := fun ξ => k ξ + n) (k₁ := k₁ + n) (G := (1 + η) * Q) (θ := 1 + η) (w := k₁ + t)
    (T := fun ξ p => I ξ p ⊔ (range n).sup fun j => perm (g (p + k ξ + j)) (Y ξ j))
    (by linarith [show 0 ≤ n * t by positivity]) (by linarith) N0 (by positivity) (fun ξ => by simp [k0, hk]) fun ξ p =>
      add_assoc p _ n ▸ ((hI ξ p).sup d (hY ξ _ n le_rfl)).mono le_rfl le_rfl (by linear_combination ξ.exp * hQ.ge)
  have i j : Indep (R ⊔ I ξ p) (perm (g (p + k ξ + j)) (Y ξ j)) := by
    refine .sup_left (On.indep r.sites (On.image (oY ξ j) _) ?_) (On.indep (hI ξ p).sites (On.image (oY ξ j) _) ?_) <;>
      exact Set.disjoint_iUnion₂_left.2 fun _ ⟨_, _⟩ => d (by omega)
  have sharp u (l : u ⊆ range n) : hull (N * Λ) (R ⊔ I ξ p ⊔ u.sup fun j => perm (g (p + k ξ + j)) (Y ξ j)) ≤
      (1 - B.r) ^ #u * ((1 + ε) * ((1 - η) * (Q * ξ.exp) * (1 - B.r) ^ k ξ / ξ.exp * hull Λ R)) := by
    have := hull_sup_subset (a := N * Λ) (e := (1 - η) * (1 - B.r)) (by positivity) (by positivity) i
      (fun a b n => On.indep (On.image (oY ξ a) _) (On.image (oY ξ b) _) (d (by simpa)))
      (fun j m => by rw [Emb.rk_eq]; linarith [(trims ξ j m).rk_le, h.rk_eq (z j * Z.real ξ)]) l
    have c := card_range n ▸ card_sdiff_add_card_eq_card l
    generalize #(range n \ u) = v at this c
    refine le_of_mul_le_mul_left (this.trans ?_) (by positivity)
    grw [sup_assoc, slow, ← mul_assoc (1 + η), ← sq, ηn, mul_pow, ← pow_le_pow_of_le_one η1.le (by linarith) (by omega : v ≤ n)]
    rw [← c]; apply le_of_eq; field_simp; ring
  refine ⟨ξ, Λ, _, R, _, Λ0, r.bdl, r.slopes, r.indep d (hI ξ p) le_rfl, (block ξ p).mono η0 (exp_pos _) ηε, ?_, H0,
    by simpa using sharp ∅ (by simp), fun j l => ⟨_, _, ?_, i j, by simpa using sharp {j} (by simpa)⟩⟩
  · grw [← pow_le_pow_of_le_one E0.le E1 (hk ξ)]; apply le_of_eq; field_simp
  · have y := trims ξ j (mem_range.2 l)
    exact { y with rk_le := y.rk_le.trans ((mul_le_of_le_one_right η0.le E1).trans ηε) }

end GaussianFoundations.RiemannRochFamily
