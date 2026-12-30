-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Tower
import GaussianModel.Foundations.RiemannRoch.Stage.Hull

noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ] {ε δ : ℝ} (Ω : Tower)

/-- `(Ω.P n).price / Ω.u n * exc X ((Ω.P n).R.pow ι ⊔ G)`, as used in `RiemannRochFamily.Tower.err_nonneg`, `RiemannRochFamily.Tower.negl_err_of_eventually_le`. -/
def err {n} (X G : (Ω.L n).Sub ι) : ℝ := (Ω.P n).price / Ω.u n * exc X ((Ω.P n).R.pow ι ⊔ G)

theorem rate_pos (n) : 0 < (Ω.P n).price / Ω.u n := div_pos (Ω.P n).price_pos (Ω.u_pos n)
theorem err_nonneg {n} (X G : (Ω.L n).Sub ι) : 0 ≤ Ω.err X G := mul_nonneg (Ω.rate_pos n).le (by simp)

theorem negl_err_of_eventually_le {X G : Ω.Seq Unit} (h : ∀ᶠ n in 𝓤ₙ, Ω.M n ^ n * (Ω.P n).price * exc (X n) ((Ω.P n).R ⊔ G n) ≤ Ω.u n) :
    Ω.IsNegligibleSequence fun n => Ω.err (X n) (G n) :=
  .of_slow tendsto_index <| h.mono fun n h => by convert (div_le_one (Ω.u_pos n)).2 h using 1; rw [err, pow_unit]; ring

/-- Conditions for values with fields `neutral`, `off`, `negl`. See `RiemannRochFamily.Tower.val_K`. -/
structure Val (X G : Ω.Seq ι) : Prop where
  neutral (n) : Neutral (X n)
  off (n) : On (Ω.P n).baseᶜ (G n)
  negl : Ω.IsNegligibleSequence fun n => Ω.err (X n) (G n)

theorem val_K₀ : Ω.Val (fun n => (Ω.P n).K₀) fun _ => ⊥ :=
  ⟨fun n => (Ω.P n).neutral_K₀, by simp, Ω.negl_err_of_eventually_le (.of_forall fun n => by simpa using (Ω.P n).mul_excess_K0_le)⟩

theorem val_K (i : ℕ → ℕ) : Ω.Val (fun n => (Ω.P n).K (i n)) fun n => (Ω.P n).I (i n) :=
  ⟨fun n => (Ω.P n).neutral_K _, fun n => Ω.off_I n _, Ω.negl_err_of_eventually_le (.of_forall fun n => (Ω.P n).exc_K _)⟩

theorem le_cod {n} {X Y : (Ω.L n).Sub ι} {Q : (Ω.L n).Sub Unit} {H : ℝ} (h : Neutral X) (i : Indep Y ((Ω.P n).R ⊔ Q))
    (l : Ω.u n * H ≤ hull (Ω.P n).price ((Ω.P n).R ⊔ Q)) : (Nat.card ι - rk Y) * H ≤ Ω.cod X + Ω.err X (Y ⊔ Q.pow ι) := by
  have p := (Ω.P n).price_pos.le
  have := ((mul_le_mul_of_nonneg_left l (sub_nonneg.2 (rk_le_card Y))).trans (hull_pow_sup p i)).trans (hull_le p h)
  rw [pow_sup, sup_assoc, sup_comm _ Y] at this
  rw [cod, err, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (Ω.u_pos n)]; linarith

variable {Ω} {X X' G G' : Ω.Seq ι}

namespace Val

theorem indep (h : Ω.Val X G) (n) : Indep (G n) (Ω.P n).R := (On.indep_compl (Ω.P n).on_R (h.off n)).symm

theorem of_le (h : ∀ n, Neutral (X n)) (o : ∀ n, On (Ω.P n).baseᶜ (G n)) (l : ∀ n, X n ≤ G n) : Ω.Val X G :=
  ⟨h, o, fun k => .of_forall fun n => by simp [err, excess_eq_zero₂.2 (le_sup_of_le_right (l n))]⟩

theorem value_of_excess_le (h : Ω.Val X G) {X' G' : Ω.Seq κ} (c : ∀ n, Neutral (X' n)) (o : ∀ n, On (Ω.P n).baseᶜ (G' n))
    (l : ∀ n, exc (X' n) ((Ω.P n).R.pow κ ⊔ G' n) ≤ exc (X n) ((Ω.P n).R.pow ι ⊔ G n)) : Ω.Val X' G' :=
  ⟨c, o, h.negl.of_le fun n => mul_le_mul_of_nonneg_left (l n) (Ω.rate_pos n).le⟩

theorem mono (h : Ω.Val X G) (o : ∀ n, On (Ω.P n).baseᶜ (G' n)) (l : ∀ n, G n ≤ G' n) : Ω.Val X G' :=
  h.value_of_excess_le h.neutral o fun n => by grw [l n]

theorem anti (h : Ω.Val X G) (c : ∀ n, Neutral (X' n)) (l : ∀ n, X' n ≤ X n) : Ω.Val X' G := h.value_of_excess_le c h.off fun n => by grw [l n]

theorem sup (h : Ω.Val X G) (h' : Ω.Val X' G') : Ω.Val (fun n => X n ⊔ X' n) fun n => G n ⊔ G' n :=
  ⟨fun n => Neutral.sup (h.neutral n) (h'.neutral n), fun n => Class.sup _ (h.off n) (h'.off n), (h.negl.add h'.negl).of_le fun n => by
    simp only [err, ← mul_add]; rw [sup_sup_distrib_left]; exact mul_le_mul_of_nonneg_left (excess_sup_sup ..) (Ω.rate_pos n).le⟩

theorem inf (h : Ω.Val X G) (h' : Ω.Val X' G') : Ω.Val (fun n => X n ⊓ X' n) fun n => G n ⊓ G' n :=
  ⟨fun n => Neutral.inf (h.neutral n) (h'.neutral n), fun n => Class.inf _ (h.off n) (h'.off n), (h.negl.add h'.negl).of_le fun n => by
    simp only [err, ← mul_add, sup_comm ((Ω.P n).R.pow ι), inf_sup_pow (h.indep n) (h'.indep n)]
    exact mul_le_mul_of_nonneg_left (excess_inf_inf ..) (Ω.rate_pos n).le⟩

theorem map (h : Ω.Val X G) (f : Mat ι κ) : Ω.Val (fun n => (X n).map f) fun n => (G n).map f :=
  h.value_of_excess_le (fun n => Neutral.map (h.neutral n)) (fun n => Class.map _ (h.off n)) fun n => by
    grw [← excess_map_le₃ f (X n), Lin.Sub.map_sup, map_le_iff.2 (pow_le_comap _ f)]

theorem comap (h : Ω.Val X G) (f : Mat κ ι) : Ω.Val (fun n => (X n).comap f) fun n => (G n).comap f :=
  h.value_of_excess_le (fun n => Neutral.comap (h.neutral n)) (fun n => Class.comap _ (h.off n)) fun n => by
    rw [sup_comm, ← comap_sup_pow (h.indep n), sup_comm]; exact excess_comap_le₄ ..

theorem pow {X G : Ω.Seq Unit} (h : Ω.Val X G) (ι : Type) [Finite ι] : Ω.Val (fun n => (X n).pow ι) fun n => (G n).pow ι :=
  ⟨fun n => Neutral.pow (h.neutral n), fun n => Class.pow _ (h.off n), h.negl.of_mul 1 <|
    (Ω.tendsto_M.eventually_ge_atTop (Nat.card ι)).mono fun n l => by
      have := mul_le_mul_of_nonneg_right l (Ω.err_nonneg (X n) (G n))
      simp only [err, ← pow_sup, excess_pow, pow_unit] at *; linarith⟩

protected theorem perm (h : Ω.Val X G) {g : ℕ → Equiv.Perm Site} (e : ∀ n, ∀ s ∈ (Ω.P n).base, g n s = s) :
    Ω.Val (fun n => perm (g n) (X n)) fun n => perm (g n) (G n) :=
  h.value_of_excess_le (by simpa using h.neutral) (fun n => by
    simpa only [Set.image_compl_eq (g n).bijective, Site.image_of_fix (e n)] using On.image (h.off n) (g n)) fun n => by
    rw [← (perm (g n)).excess_hom_eq (X n), Hom.map_sup, Lax.map_pow, On.fixed (Ω.P n).on_R (e n)]

theorem finsetInf {X G : ∀ n, ℕ → (Ω.L n).Sub ι} {d : ℕ → Finset ℕ} (h : ∀ i : ℕ → ℕ, Ω.Val (fun n => X n (i n)) fun n => G n (i n))
    (l : ∀ᶠ n in 𝓤ₙ, (d n).card * Ω.D n ≤ 2 * Ω.s n) : Ω.Val (fun n => (d n).inf (X n)) fun n => (d n).inf (G n) := by
  obtain ⟨i, w⟩ := exists_worst (fun n j => Ω.err (X n j) (G n j)) d
  refine ⟨fun n => Neutral.finsetInf fun j _ => (h fun _ => j).neutral n, fun n => Class.finsetInf _ fun j _ => (h fun _ => j).off n,
    (h i).negl.of_mul 2 ?_⟩
  filter_upwards [l, Ω.tendsto_M.eventually_ge_atTop 2] with n l m
  refine le_trans ?_ ((w n).trans (mul_le_mul_of_nonneg_right ?_ (Ω.err_nonneg ..)))
  · simp only [err, ← Finset.mul_sum, sup_comm ((Ω.P n).R.pow ι)]
    rw [finsetInf_sup_pow fun j => (h fun _ => j).indep n]
    exact mul_le_mul_of_nonneg_left (exc_finsetInf_le_sum₂ ..) (Ω.rate_pos n).le
  · rw [← le_div_iff₀ (Ω.D_pos n), mul_div_assoc] at l
    nlinarith [(Ω.P n).le_M]

theorem of_slopes (h : Ω.Val X G) (q : ∀ n, IsSubbundlePair (G' n) (G n)) (o : ∀ n, On (Ω.P n).baseᶜ (G' n)) (p : 0 < δ)
    (a : ∀ n, SlopesLe 0 (G n) ⊤ (Ω.c n * (2 * Ω.M n))) (b : ∀ᶠ n in 𝓤ₙ, SlopesLe 0 (G' n) (G n) (Ω.c n * (-Ω.s n - δ))) : Ω.Val X G' := by
  refine ⟨h.neutral, o, h.negl.of_mul 2 ?_⟩
  filter_upwards [b, Ω.tendsto_M.eventually_ge_atTop ((δ + 3) / δ)] with n b m
  have k := excess_le_of_slopes₃ (δ := Ω.c n * δ) (h.neutral n) (Ω.P n).isBundle_R (q n) (On.indep_compl (Ω.P n).on_R (o n)).symm (h.indep n)
    (Ω.P n).slopes_R (a n) (b.mono (by linarith))
  have c := Ω.c_pos n
  rw [div_le_iff₀ p] at m
  have m : δ + Ω.s n + 2 * Ω.M n ≤ δ * Ω.M n ^ 2 := by nlinarith [Ω.s_le_M n, Ω.one_le_M n]
  rw [err, err, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (k.trans ?_) (mul_pos c p)) (Ω.rate_pos n).le
  rw [← mul_assoc _ (Ω.M n ^ 2)]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by simp)

theorem drop {J : Ω.Seq Unit} (h : Ω.Val X fun n => G n ⊔ (J n).pow ι) (o : ∀ n, On (Ω.P n).baseᶜ (G n))
    (i : ∀ n, Indep ((Ω.P n).R.pow ι ⊔ G n) (J n)) (r : ∀ᶠ n in 𝓤ₙ, Ω.s n * rk (J n) ≤ stageTolerance n) : ∃ X', Ω.Val X' G ∧ Ω.Near X X' := by
  obtain ⟨X', k, c, t, e⟩ := diag (T := fun n => (Ω.L n).Sub ι) (q := fun _ K => Neutral K)
    (p := fun k n K => Ω.M n ^ k * Ω.err K (G n) ≤ 1 ∧ Ω.gap (X n) K ≤ 2 * stageTolerance k + 3 * Nat.card ι * stageTolerance n) (fun _ => ⟨⊥, Neutral.bot⟩) fun k => by
    filter_upwards [r, h.negl.small (k + 2) (tolerance_pos₂ k), tendsto_index.eventually_ge_atTop (k + 2),
      Ω.tendsto_M.eventually_ge_atTop (3 * Nat.card ι + 1)] with n r ρ l m
    have u := Ω.u_pos n
    have M := Ω.M_pos n
    have pr := (Ω.P n).price_pos
    have s := Ω.one_le_s n
    have N : (0 : ℝ) ≤ Nat.card ι := by simp
    set a := Ω.M n ^ (k + 2) * (Ω.P n).price
    have p : 0 ≤ a := by positivity
    have ea (K G : (Ω.L n).Sub ι) : a * exc K ((Ω.P n).R.pow ι ⊔ G) = Ω.u n * (Ω.M n ^ (k + 2) * Ω.err K G) := by unfold err a; field_simp
    set R := (Ω.P n).R.pow ι ⊔ G n
    have H : hull a R ≤ Nat.card ι * (Ω.u n * (3 * Ω.s n)) := by
      have : a * exc (Ω.P n).K₀ (Ω.P n).R ≤ Ω.u n :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Ω.one_le_M n) l) pr.le) (by simp)) (Ω.P n).mul_excess_K0_le
      grw [hull_le p (Neutral.pow (κ := ι) (Ω.P n).neutral_K₀), excess_mono₃ le_rfl (le_sup_left : _ ≤ R), excess_pow, rk_pow]
      linear_combination (Nat.card ι : ℝ) * (this + (Ω.P n).rk_K₀ + Ω.u n * (tolerance_le₂ n + 2 * s))
    obtain ⟨K, c, near⟩ : ∃ K, Neutral K ∧ Nat.card ι - rk K + a * exc K R < hull a R + Ω.u n * stageTolerance k := by
      by_contra! b; linarith [le_hull b, mul_pos u (tolerance_pos₂ k)]
    refine ⟨K, c, ?_, ?_⟩
    · rw [ea] at near
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < Ω.u n * Ω.M n ^ 2)
      linear_combination near.le + H + rk_le_card K + Ω.u n * (tolerance_le₂ k + Ω.one_le_M n + (3 * Nat.card ι : ℝ) * Ω.s_le_M n + Ω.M n * m)
    have b := (hull_sup_pow p (i n)).trans (hull_le p (Neutral.sup (h.neutral n) c))
    grw [excess_sup_le₂, excess_mono₃ (le_refl K) (le_sup_left : R ≤ _), mul_add, sup_assoc, ea] at b
    rw [gap, div_le_iff₀ u, exc]
    have := mul_le_mul_of_nonneg_left H (rk_nonneg (J n))
    linear_combination b + near.le + this + Ω.u n * (ρ + (3 * Nat.card ι : ℝ) * r)
  exact ⟨X', ⟨c, o, .of_slow t (e.mono fun _ => And.left)⟩, squeeze_zero' (.of_forall fun _ => Ω.gap_nonneg ..) (e.mono fun _ => And.right)
    (by simpa using ((tendsto_tolerance_atTop.comp t).const_mul 2).add (tendsto_tolerance.const_mul (3 * Nat.card ι : ℝ)))⟩

end Val
end GaussianFoundations.RiemannRochFamily.Tower
