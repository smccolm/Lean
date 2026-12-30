-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.FirstLimit.Basic
import GaussianModel.Foundations.Categories.RescaledCodes.BoundedColength

noncomputable section
namespace GaussianFoundations.Cat.LimitCategory
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) {P Q : Type} (τ : ∀ n, Twists (C n) P)

theorem exists_twists {V : Q → ℕ → DivisorGroup P} (v : ∀ q n, 0 ≤ V q n) (t : ∀ q, Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 1))
    (d : Pairwise fun q q' => ∀ᶠ n in hyperfilter ℕ, ∀ p, 0 < (V q n).1 p → ¬0 < (V q' n).1 p) :
    ∃ τ' : Twists Λ.D Q, ∀ q, ∀ Δ > 0, Λ.IdealTo (fun n => ideal (τ n) ((Δ * (ξ n).exp) • V q n)) (auxiliaryTransform (τ'.O q Δ)) := by
  have pos q {Δ : ℝ} (h : 0 < Δ) n : 0 ≤ (Δ * (ξ n).exp) • V q n := fun p => mul_nonneg (by positivity) (v q n p)
  have len q {Δ : ℝ} (h : 0 < Δ) : Tendsto (fun n => dgr (ideal (τ n) ((Δ * (ξ n).exp) • V q n)) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (-Δ * 1)) :=
    ((t q).const_mul _).congr fun n => by rw [(size_ideal _ (pos q h n)).2, map_smul, smul_eq_mul]; field_simp
  have shallow q {Δ : ℝ} (h : 0 < Δ) : Shallow ξ fun n => ideal (τ n) ((Δ * (ξ n).exp) • V q n) :=
    ⟨fun n => (size_ideal _ (pos q h n)).1, _, (len q h).eventually_const_le (sub_one_lt _)⟩
  choose! J j using fun q Δ (h : 0 < Δ) => Λ.exists_idealTo (shallow q h)
  have rk q {Δ} (h : 0 < Δ) : rnk (J q Δ) = 1 := tendsto_nhds_unique (j q Δ h).tendsto.1 (by simp only [(shallow q h).1, tendsto_const_nhds])
  refine ⟨⟨fun q Δ => auxiliaryTransform.symm (J q Δ), fun q Δ h => ?_, fun q Δ Δ' h h' => auxiliaryTransform.injective ?_, fun {q q' Δ Δ'} n h h' => ?_⟩, by simpa⟩
  · simp [(isQuot_ofSubobject_cokernel _).size rank, (isQuot_ofSubobject_cokernel _).size degree, rk q h, tendsto_nhds_unique (j q Δ h).tendsto.2 (len q h),
      Spectator.unit.rank, Spectator.unit.degree]
  · simp only [ofSubobject_twist, OrderIso.apply_symm_apply]
    refine ((j q Δ h).mul (j q Δ' h')).unique ?_
    simpa only [add_mul, add_smul, ideal_add _ (pos q h _) (pos q h' _)] using! j q _ (add_pos h h')
  rw [← OrderIso.map_sup, map_eq_top_iff]
  refine eq_of_size le_top (rank_one_ideal.trans_le ((rk q h).ge.trans (subobjectRank_mono le_sup_left)))
    (ideal_degree_one.trans_le (ge_of_tendsto ((j q Δ h).sup (shallow q' h') (j q' Δ' h')).tendsto.2 ((d n).mono fun n d => ?_)))
  rw [Pi.sup_apply, ← ideal_inf _ (pos q h n) (pos q' h' n), show _ ⊓ _ = (0 : DivisorGroup P) from le_antisymm (fun p => ?_) (le_inf (pos q h n) (pos q' h' n))]
  · simp [Spectator.unit.degree]
  exact not_lt.1 fun l => d p (pos_of_mul_pos_right (lt_min_iff.1 l).1 (by positivity)) (pos_of_mul_pos_right (lt_min_iff.1 l).2 (by positivity))

variable {Λ τ}

theorem twistsTo_iff {τ'} : Λ.TwistsTo τ τ' ↔ ∀ p, ∀ Δ > 0, Λ.IdealTo (fun n => ideal (τ n) ((Δ * (ξ n).exp) • prime p)) (auxiliaryTransform (τ'.O p Δ)) := by
  refine forall₃_congr fun p Δ h => ?_
  simp only [ideal_prime _ p (mul_pos h (Real.exp_pos _)), img_top, ← auxiliaryTransform.injective.eq_iff, ofSubobject_imageSubobject]
  constructor
  · rintro ⟨E, f, h, e⟩; exact ⟨_, by convert Exactly.mk f (h · |>.1) using 1; exact funext (h · |>.2.symm), (push_im ..).trans e⟩
  · generalize hI : (fun n => auxiliaryTransform ((τ n).O p (Δ * (ξ n).exp))) = I
    rintro ⟨_, ⟨f, m⟩, e⟩; exact ⟨_, f, fun n => ⟨m n, (congrFun hI n).symm⟩, (push_im ..).symm.trans e⟩

variable {F : TameSeq C ξ} {X X' : ∀ n, Subobject (F.obj n)} {Y Y' : Subobject (Λ.lim.obj F)}

variable (Λ X Y) in
/-- Conditions for twists with fields `terms`, `subbundle`, `lim`. See `Cat.LimitCategory.IdealTo.tendsto_gap`. -/
structure SubTo : Prop where
  terms (n) : IsSubbundle (X n)
  subbundle : IsSubbundle Y
  lim : Λ.HasSubobjectLimit X Y

theorem IdealTo.tendsto_gap {I J} (i : Λ.IdealTo I J) (r : ∀ n, rnk (I n) = 1) (h : Λ.SubTo X Y) (h' : Λ.SubTo X' Y') :
    Tendsto (fun n => gap (Bridge.act (I n) ⊤) (auxiliaryTransform (X n)) (auxiliaryTransform (X' n)) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (gap (Bridge.act J ⊤) (auxiliaryTransform Y) (auxiliaryTransform Y'))) := by
  obtain ⟨⟨B, b⟩, B', b'⟩ := And.intro (Λ.exists_best (subbundle_iff.1 h.subbundle)) (Λ.exists_best (subbundle_iff.1 h'.subbundle))
  have sup {B Y S T} (b : Λ.Best (F := F) B Y) (e : Λ.Exactly S T) (l : ∀ n, Bridge.act (I n) ⊤ ≤ S n) : Λ.Exactly (fun n => B n ⊔ S n) (Y ⊔ T) := by
    obtain ⟨E, f, rfl, k⟩ := b.sub
    simpa only [← (k _).2] using e.sup ⟨r, _, i.tendsto.2.eventually_const_le (sub_one_lt _)⟩ l (f ())
  have e := sup b' (i.act .top) fun _ => le_rfl
  rw [gap_eq, sup_assoc]
  refine ((((sup b e fun _ => le_sup_right).tendsto.2.const_mul 2).sub (sup b (i.act .top) fun _ => le_rfl).tendsto.2).sub e.tendsto.2).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (((i.tendsto.2.const_mul (-2)).mul
      ((b.lim.tendsto_dist h.lim.sum).add (b'.lim.tendsto_dist h'.lim.sum))).mono_right (by simp)))
  rw [← mul_div_assoc, ← sub_div, ← sub_div, ← sup_assoc, ← gap_eq, Real.dist_eq, ← sub_div, abs_div, Real.abs_exp, ← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (dist_gap_le (F.2.1 n) (r n) (b.sat n) (subbundle_iff.1 (h.terms n)) (b'.sat n) (subbundle_iff.1 (h'.terms n))) (ξ n).exp_nonneg

theorem TwistsTo.tendsto_distance {τ'} (t : Λ.TwistsTo τ τ') (h : Λ.SubTo X Y) (h' : Λ.SubTo X' Y') (p) {Δ} (d : 0 < Δ) :
    Tendsto (fun n => (τ n).distance p (Δ * (ξ n).exp) (X n) (X' n)) (hyperfilter ℕ) (𝓝 (τ'.distance p Δ Y Y')) := by
  have pos n := mul_pos d (ξ n).exp_pos
  have := (twistsTo_iff.1 t p Δ d).tendsto_gap (fun n => (size_ideal _ fun q => mul_nonneg (pos n).le (Finsupp.single_nonneg.2 zero_le_one q)).1) h h'
  simpa only [distance_eq_gap, ideal_prime _ p (pos _), div_mul_eq_div_div_swap] using this.div_const Δ

end GaussianFoundations.Cat.LimitCategory
