-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

namespace GaussianFoundations.Artin
open Subgroup

variable {G M P : Type*} [Group G] [Fintype G] [CommGroup M] [CommGroup P]
  [MulDistribMulAction G M] [MulDistribMulAction G P] (σ : G)

theorem relIndex_split (f : M →* P) {H K : Subgroup M} (h : H ≤ K) :
    H.relIndex K = (H ⊓ f.ker).relIndex (K ⊓ f.ker) * (H.map f).relIndex (K.map f) := by
  rw [← relIndex_comap, comap_map_eq, ← inf_relIndex_right (H ⊔ f.ker), sup_inf_assoc_of_le _ h, inf_comm f.ker,
    ← relIndex_mul_relIndex H (H ⊔ K ⊓ f.ker) K le_sup_left (sup_le h inf_le_left), relIndex_sup_left,
    ← inf_relIndex_right H, ← inf_assoc, inf_of_le_left h]

/-- `MonoidHom.id M / MulDistribMulAction.toMonoidHom M σ`, as used in `Artin.dif_nrm`, `Artin.nrm_dif`. -/
def dif : M →* M := MonoidHom.id M / MulDistribMulAction.toMonoidHom M σ

variable (G) in
/-- `∏ g : G, MulDistribMulAction.toMonoidHom M g`, as used in `Artin.dif_nrm`, `Artin.nrm_dif`. -/
def nrm : M →* M := ∏ g : G, MulDistribMulAction.toMonoidHom M g

omit [Fintype G] in
theorem dif_apply (x : M) : dif σ x = x / σ • x := rfl
theorem nrm_apply (x : M) : nrm G x = ∏ g : G, g • x := by simp [nrm]
omit [Fintype G] in
theorem dif_eq_one {x : M} : dif σ x = 1 ↔ σ • x = x := div_eq_one.trans eq_comm

theorem smul_nrm (x : M) : σ • nrm G x = nrm G x := by
  simpa [nrm_apply, Finset.smul_prod', mul_smul] using (Equiv.mulLeft σ).bijective.prod_comp (· • x)

@[simp] theorem dif_nrm (x : M) : dif σ (nrm G x) = 1 := (dif_eq_one σ).2 (smul_nrm σ x)

@[simp] theorem nrm_dif (x : M) : nrm G (dif σ x) = 1 := by
  rw [dif_apply, map_div, div_eq_one]
  simpa [nrm_apply, mul_smul] using ((Equiv.mulRight σ).bijective.prod_comp (· • x)).symm

variable (G) in
/-- `∀ g : G, ∀ x ∈ H, g • x ∈ H`, as used in `Artin.ambiguous`, `Artin.herbrand_one`. -/
def Stable (H : Subgroup M) : Prop := ∀ g : G, ∀ x ∈ H, g • x ∈ H

variable {H E W : Subgroup M}

theorem Stable.dif_le (h : Stable G H) : H.map (dif σ) ≤ H ⊓ (nrm G).ker := by
  rintro _ ⟨x, m, rfl⟩; exact ⟨H.div_mem m (h σ x m), nrm_dif σ x⟩

theorem Stable.nrm_le (h : Stable G H) : H.map (nrm G) ≤ H ⊓ (dif σ).ker := by
  rintro _ ⟨x, m, rfl⟩; exact ⟨nrm_apply (G := G) x ▸ H.prod_mem fun g _ => h g x m, dif_nrm σ x⟩

/-- `(H.map (nrm G)).relIndex (H ⊓ (dif σ).ker)`, as used in `Artin.ambiguous`, `Artin.herbrand_one`. -/
noncomputable def h0 (H : Subgroup M) : ℕ := (H.map (nrm G)).relIndex (H ⊓ (dif σ).ker)

/-- `(H.map (dif σ)).relIndex (H ⊓ (nrm G).ker)`, as used in `Artin.ambiguous`, `Artin.herbrand_one`. -/
noncomputable def h1 (H : Subgroup M) : ℕ := (H.map (dif σ)).relIndex (H ⊓ (nrm G).ker)

theorem herbrand_one (sH : Stable G H) (sE : Stable G E) (le : H ≤ E) (fin : H.relIndex E ≠ 0)
    (a : H ⊓ (dif σ).ker ≤ H.map (nrm G)) (b : H ⊓ (nrm G).ker ≤ H.map (dif σ)) : h1 σ E = h0 σ E ∧ h0 σ E ≠ 0 := by
  have x := relIndex_split (dif σ) le
  have y := relIndex_split (nrm G) le
  rw [a.antisymm (sH.nrm_le σ), ← relIndex_mul_relIndex _ _ _ (map_mono le) (sE.nrm_le σ), ← h0] at x
  rw [b.antisymm (sH.dif_le σ), ← relIndex_mul_relIndex _ _ _ (map_mono le) (sE.dif_le σ), ← h1] at y
  simp only [x, mul_ne_zero_iff] at fin
  exact ⟨mul_left_cancel₀ (mul_ne_zero fin.1.1 fin.2) (by linarith), fin.1.2⟩

section
variable {d : M →* P} (hd : ∀ (g : G) x, d (g • x) = g • d x)
include hd

omit [Fintype G] in
theorem map_dif (x : M) : d (dif σ x) = dif σ (d x) := by simp [dif_apply, hd]
theorem map_nrm (x : M) : d (nrm G x) = nrm G (d x) := by simp [nrm_apply, hd]

theorem ambiguous {D : Subgroup P} (sW : Stable G W) (sD : Stable G D) (le : W.map d ≤ D) (fin : (W.map d).relIndex D ≠ 0)
    (h90 : W ⊓ (nrm G).ker ≤ W.map (dif σ)) (hE : h1 σ (W ⊓ d.ker) = h0 σ (W ⊓ d.ker) ∧ h0 σ (W ⊓ d.ker) ≠ 0) :
    (W.map (nrm G) ⊓ d.ker).relIndex (W ⊓ d.ker ⊓ (dif σ).ker) ∣
      ((W ⊓ (dif σ).ker).map d ⊔ D.map (nrm G)).relIndex (D ⊓ (dif σ).ker) := by
  have snake (f : M →* M) (f' : P →* P) (c : ∀ x, d (f x) = f' (d x)) :
      ((W ⊓ f.ker).map d).relIndex (W.map d ⊓ f'.ker) = ((W ⊓ d.ker).map f).relIndex (W.map f ⊓ d.ker) := by
    have a : W.map d ⊓ f'.ker = (W ⊓ (d.comp f).ker).map d := by ext; simp; grind
    have b : W.map f ⊓ d.ker = (W ⊓ (d.comp f).ker).map f := by ext; simp; grind
    rw [a, b, ← relIndex_comap, ← relIndex_comap, comap_map_eq, comap_map_eq, ← inf_relIndex_right, ← inf_assoc,
      sup_inf_assoc_of_le _ inf_le_left, ← inf_relIndex_right (_ ⊔ _), ← inf_assoc (_ ⊔ _),
      sup_inf_assoc_of_le (z := W) _ inf_le_left, sup_comm, inf_comm d.ker, inf_comm f.ker]
  have sQ : Stable G (W.map d) := by rintro g _ ⟨x, m, rfl⟩; exact ⟨_, sW g x m, hd g x⟩
  have e90 := h90.antisymm (sW.dif_le σ)
  set Q := W.map d
  set R := (W ⊓ (dif σ).ker).map d
  have RQ : R ≤ Q ⊓ (dif σ).ker := by
    rintro _ ⟨x, ⟨m, k : _ = _⟩, rfl⟩; exact ⟨⟨x, m, rfl⟩, by simp [← map_dif σ hd, k]⟩
  have QD := inf_le_inf_right (dif σ).ker le
  have s1 : R.relIndex (Q ⊓ (dif σ).ker) = h1 σ (W ⊓ d.ker) := by
    rw [snake _ _ (map_dif σ hd), ← e90, h1, inf_right_comm]
  have s2 : h1 σ Q * (W.map (nrm G) ⊓ d.ker).relIndex (W ⊓ d.ker ⊓ (dif σ).ker) = h0 σ (W ⊓ d.ker) := by
    have : Q.map (dif σ) = (W ⊓ (nrm G).ker).map d := by
      rw [e90, map_map, map_map]; congr 1; ext; simp [map_dif σ hd]
    rw [h1, this, snake _ _ (map_nrm hd)]
    refine relIndex_mul_relIndex _ _ _ ?_ ((inf_le_inf_right _ (sW.nrm_le σ)).trans (inf_right_comm ..).le)
    rintro _ ⟨x, ⟨m, k : _ = _⟩, rfl⟩; exact ⟨⟨x, m, rfl⟩, by simp [map_nrm hd, k]⟩
  have dD : D.map (dif σ) ≤ D := (sD.dif_le σ).trans inf_le_left
  have l1 : Q.map (dif σ) ≤ Q ⊓ D.map (dif σ) := le_inf ((sQ.dif_le σ).trans inf_le_left) (map_mono le)
  have split := relIndex_split (dif σ) le
  set a := (Q ⊓ (dif σ).ker).relIndex (D ⊓ (dif σ).ker)
  have co : (Q ⊔ D.map (dif σ)).relIndex D ∣ a * h1 σ Q := by
    have x := relIndex_mul_relIndex Q _ D le_sup_left (sup_le le dD)
    rw [relIndex_sup_left] at x
    rw [← relIndex_mul_relIndex _ _ _ l1 inf_le_right, inf_relIndex_right] at split
    rw [h1, ← relIndex_mul_relIndex _ _ _ l1 (inf_le_inf_left _ ((sD.dif_le σ).trans inf_le_right)), ← mul_assoc]
    exact (dvd_of_eq (mul_left_cancel₀ (left_ne_zero_of_mul (x ▸ fin)) (by linarith))).mul_right _
  have nr : R.relIndex (R ⊔ D.map (nrm G)) ∣ a * h1 σ Q := by
    rw [relIndex_sup_left, ← relIndex_comap]
    refine (relIndex_dvd_of_le_left _ (sup_le ?_ ?_)).trans co
    · rintro _ ⟨x, m, rfl⟩; exact ⟨_, sW.nrm_le σ ⟨x, m, rfl⟩, map_nrm hd x⟩
    · rintro _ ⟨x, m, rfl⟩; simp
  refine (mul_dvd_mul_iff_left (mul_ne_zero (left_ne_zero_of_mul (split ▸ fin)) (left_ne_zero_of_mul (s2 ▸ hE.2)))).1 ?_
  rw [mul_assoc, s2, ← hE.1, ← s1, mul_comm a, relIndex_mul_relIndex _ _ _ RQ QD,
    ← relIndex_mul_relIndex R _ _ le_sup_left (sup_le (RQ.trans QD) (sD.nrm_le σ))]
  exact mul_dvd_mul_right nr _

end

variable {σ} in
theorem prod_cyclic {A : Type*} [CommMonoid A] (gen : ∀ g, g ∈ zpowers σ) (f : G → A) :
    ∏ g, f g = ∏ i ∈ Finset.range (orderOf σ), f (σ ^ i) := by
  rw [Finset.prod_range]
  exact (((finEquivZPowers (isOfFinOrder_of_finite σ)).trans (Equiv.subtypeUnivEquiv gen)).prod_comp f).symm

end GaussianFoundations.Artin
