import GaussianModel.Foundations.ArtinReciprocity.HerbrandQuotient
import GaussianModel.Foundations.ArtinReciprocity.Signs

namespace GaussianFoundations.Artin
open Subgroup Finset

variable {G M X : Type*} [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M] [MulAction G X] {σ : G}

theorem exists_partition [IsCancelSMul G X] : ∃ e : X → ℤ, ∀ x, ∑ g : G, e (g⁻¹ • x) = 1 := by
  classical
  refine ⟨fun x => if x = (⟦x⟧ : MulAction.orbitRel.Quotient G X).out then 1 else 0, fun x => ?_⟩
  obtain ⟨h, e⟩ := Quotient.mk_out (s := MulAction.orbitRel G X) x
  have k (g : G) : g⁻¹ • x = h • x ↔ g = h⁻¹ :=
    ⟨fun e => inv_eq_iff_eq_inv.1 (IsCancelSMul.right_cancel _ _ x e), fun e => by simp [e]⟩
  simp [← e, k]

theorem exists_primitive [IsCancelSMul G X] {A : Type*} [AddCommGroup A] (gen : ∀ g, g ∈ zpowers σ) (c : X → A)
    (h : ∀ x, ∑ g : G, c (g⁻¹ • x) = 0) : ∃ b : X → A, ∀ x, b x - b (σ⁻¹ • x) = c x := by
  obtain ⟨e, he⟩ := exists_partition (G := G) (X := X)
  have k (g : G) (a : X → A) : ∃ b : X → A, ∀ x, b x - b (σ⁻¹ • x) = a x - a (g • x) := by
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (zpowers_inv (g := σ) ▸ gen g)
    exact ⟨fun x => ∑ i ∈ range n, a (σ⁻¹ ^ i • x), fun x => by
      simpa [pow_succ, mul_smul] using sum_range_sub' (fun i => a (σ⁻¹ ^ i • x)) n⟩
  choose b hb using fun g => k g fun x => e (g⁻¹ • x) • c x
  refine ⟨fun x => ∑ g, b g x, fun x => ?_⟩
  have : ∑ g : G, c (g • x) = 0 := ((Equiv.inv G).bijective.sum_comp _).symm.trans (h x)
  rw [← sum_sub_distrib]
  simp [hb, ← sum_smul, he, ← smul_sum, this]

variable [Fintype X] {E : Subgroup M} {ι : M → X → ℝ} (mul : ∀ a b, ι (a * b) = ι a + ι b)
  (act : ∀ (g : G) a x, ι (g • a) x = ι a (g⁻¹ • x)) (sE : Stable G E) (top : Submodule.span ℝ (ι '' E) = ⊤)
include mul act sE top

theorem exists_permuted : ∃ v : X → M, (∀ x, v x ∈ E) ∧ (∀ (g : G) x, g • v x = v (g • x)) ∧ LinearIndependent ℝ (ι ∘ v) := by
  classical
  let f : Additive M →+ X → ℝ := .mk' (ι ·.toMul) fun a b => mul _ _
  choose C hC using fun x : X => near (Λ := E.toAddSubgroup.map f) (w := Pi.single x 1) (top.ge trivial)
  obtain ⟨B, hB⟩ := Finite.exists_le C
  set t := B * Fintype.card X + 1 with ht
  have (x : X) : ∃ u ∈ E, ∀ y, |ι u y - if y = x then t else 0| ≤ B := by
    obtain ⟨_, ⟨u, m, rfl⟩, le⟩ := hC x t
    exact ⟨u.toMul, m, fun y => by simpa [f, Pi.single_apply] using (norm_le_pi_norm _ y).trans (le.trans (hB x))⟩
  choose u m le using this
  let v (x) := ∏ g : G, g⁻¹ • u (g • x)
  refine ⟨v, fun x => E.prod_mem fun g _ => sE _ _ (m _), fun g x => ?_, ?_⟩
  · simpa [v, smul_prod', mul_smul] using ((Equiv.mulRight g).bijective.prod_comp fun h => g • h⁻¹ • u (h • x)).symm
  have e (x y) : |ι (v x) y - Fintype.card G * if y = x then t else 0| ≤ Fintype.card G * B := by
    have : ι (v x) = ∑ g : G, ι (g⁻¹ • u (g • x)) := map_sum f (fun g : G => Additive.ofMul (g⁻¹ • u (g • x))) univ
    simpa [this, act] using norm_sum_le_of_le (E := ℝ) univ fun (g : G) _ => le (g • x) (g • y)
  refine Matrix.linearIndependent_rows_of_det_ne_zero (A := .of (ι ∘ v)) (det_ne_zero_of_sum_row_lt_diag fun x => ?_)
  have a : ∑ y ∈ univ.erase x, |ι (v x) y| ≤ ∑ y ∈ univ.erase x, Fintype.card G * B :=
    sum_le_sum fun y k => by simpa [ne_of_mem_erase k] using e x y
  rw [sum_erase_eq_sub (mem_univ x) (f := fun _ => Fintype.card G * B), sum_const, card_univ, nsmul_eq_mul] at a
  have b := (abs_le.1 (e x x)).1
  rw [ite_eq_left rfl, ht] at b
  have : (0 : ℝ) < Fintype.card G := by positivity
  exact a.trans_lt (lt_of_lt_of_le (by linarith) (le_abs_self (ι (v x) x)))

theorem herbrand_lattice [IsCancelSMul G X] (gen : ∀ g, g ∈ zpowers σ) (fin : ∀ C, {a | a ∈ E ∧ ‖ι a‖ ≤ C}.Finite) :
    h1 σ E = h0 σ E ∧ h0 σ E ≠ 0 := by
  obtain ⟨v, m, hv, li⟩ := exists_permuted mul act sE top
  let f : Additive M →+ X → ℝ := .mk' (ι ·.toMul) fun a b => mul _ _
  let π (c : X → ℤ) := ∏ x, v x ^ c x
  let p : Multiplicative (X → ℤ) →* M := .mk' (π ·.toAdd) fun a b => by simp [π, zpow_add, prod_mul_distrib]
  have ιπ (c) : ι (π c) = ∑ x, c x • ι (v x) :=
    (map_sum f (fun x => c x • Additive.ofMul (v x)) univ).trans (sum_congr rfl fun x _ => map_zsmul ..)
  have inj : Function.Injective π := fun a b e => funext (Fintype.linearIndependent_iffₛ.1 (li.restrict_scalars' ℤ) a b
    (by simpa only [ιπ, Function.comp] using congrArg ι e))
  have eqv (g : G) (c) : g • π c = π fun x => c (g⁻¹ • x) := by
    simpa [π, smul_prod', smul_zpow', hv] using (MulAction.toPerm g).bijective.prod_comp fun x => v x ^ c (g⁻¹ • x)
  have nr (c) : nrm G (π c) = π (∑ g : G, fun x => c (g⁻¹ • x)) := by
    simp only [nrm_apply, eqv]; exact (map_prod p (fun g : G => .ofAdd fun x => c (g⁻¹ • x)) univ).symm
  have mem (c) : π c ∈ E := E.prod_mem fun x _ => E.zpow_mem (m x) _
  have rng {a} : a ∈ p.range ↔ ∃ c, π c = a := .rfl
  refine herbrand_one (H := p.range) σ ?_ sE (fun _ ⟨c, e⟩ => e ▸ mem _) ?_ ?_ ?_
  · exact fun g _ ⟨c, e⟩ => e ▸ rng.2 ⟨_, (eqv g _).symm⟩
  · rw [← QuotientGroup.ker_mk' p.range, relIndex_ker]
    refine Nat.card_ne_zero.2 ⟨inferInstance, ((fin (∑ x, ‖ι (v x)‖)).image (QuotientGroup.mk' p.range)).subset ?_⟩
    rintro _ ⟨a, h, rfl⟩
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      ((li.span_eq_top_of_card_eq_finrank' (by simp)).ge (Submodule.mem_top (x := ι a)))
    refine ⟨a * π (-⌊c ·⌋), ⟨E.mul_mem h (mem _), ?_⟩, QuotientGroup.mk_mul_of_mem _ (rng.2 ⟨_, rfl⟩)⟩
    rw [mul, ιπ, ← e, ← sum_add_distrib]
    refine norm_sum_le_of_le _ fun x _ => ?_
    rw [neg_smul, ← Int.cast_smul_eq_zsmul ℝ, ← sub_eq_add_neg, Function.comp, ← sub_smul, norm_smul, Int.self_sub_floor,
      Real.norm_eq_abs, Int.abs_fract]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  · rintro a ⟨h, k⟩
    obtain ⟨c, rfl⟩ := rng.1 h
    obtain ⟨e, he⟩ := exists_partition (G := G) (X := X)
    have k (g : G) := congrFun (inj ((eqv g c).symm.trans (smul_eq_self_of_mem_zpowers (gen g) ((dif_eq_one σ).1 k))))
    refine ⟨π (e * c), rng.2 ⟨_, rfl⟩, (nr _).trans (congrArg π (funext fun x => ?_))⟩
    simp [k, ← sum_mul, he]
  · rintro a ⟨h, k⟩
    obtain ⟨c, rfl⟩ := rng.1 h
    obtain ⟨b, hb⟩ := exists_primitive gen c fun x => by
      simpa using congrFun (@inj _ 0 ((nr c).symm.trans (Eq.trans k (map_one p).symm))) x
    refine ⟨π b, rng.2 ⟨_, rfl⟩, ?_⟩
    rw [dif_apply, eqv, ← funext hb]
    exact (map_div p (.ofAdd b) (.ofAdd fun x => b (σ⁻¹ • x))).symm

end GaussianFoundations.Artin
