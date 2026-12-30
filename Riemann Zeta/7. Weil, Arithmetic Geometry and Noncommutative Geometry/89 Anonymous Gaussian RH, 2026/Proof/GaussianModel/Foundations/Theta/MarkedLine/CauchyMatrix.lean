-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.MarkedLine.DifferentialOperators

noncomputable section
namespace GaussianFoundations.Theta.Jet
open Polynomial Finset
open scoped Nat Classical
variable {K : Type} [Field K]

theorem coeff_of_dvd {d : K} {p : K[X]} {M E e k : ℕ} (hd : d ≠ 0) (h : X ^ M ∣ p * (X + C d) ^ (e + 1) - X ^ E) (hk : k < M) :
    p.coeff k = if E ≤ k then (-1) ^ (k - E) * (e + (k - E)).choose (k - E) * d⁻¹ ^ (e + (k - E) + 1) else 0 := by
  have z := congrArg (PowerSeries.rescale (-d⁻¹)) (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one K e)
  rw [map_one, map_mul, map_pow, show PowerSeries.rescale (-d⁻¹) (1 - .X) = .C d⁻¹ * (.X + .C d) by
    rw [mul_add, ← map_mul]; simp [hd, add_comm], mul_pow, ← map_pow, ← mul_assoc] at z
  obtain ⟨q, h⟩ := h
  replace h := congrArg ((↑) : K[X] → PowerSeries K) h
  push_cast at h
  have key (s) (z : s * (.X + .C d) ^ (e + 1) = 1) : .X ^ M ∣ (p : PowerSeries K) - .X ^ E * s :=
    ⟨q * s, by linear_combination s * h - (p : PowerSeries K) * z⟩
  have := PowerSeries.X_pow_dvd_iff.1 (key _ z) k hk
  rw [map_sub, sub_eq_zero, coeff_coe] at this
  rw [this, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mul_C, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Nat.choose_symm_add]
  congr 1; ring

variable [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} (S : Finset K) (ρ : K) (m α : ℕ)

/-- `(exists_inv (isCoprime_van (notMem_erase a S) α) m).choose`, as used in `Theta.Jet.unit_spec`, `Theta.Jet.jets_apply`. -/
def unit (a : K) : Polys K := (exists_inv (isCoprime_van (notMem_erase a S) α) m).choose

theorem unit_spec (a : K) : IsCoprime (unit S m α a) (T a) ∧ T a ^ m ∣ unit S m α a * van (S.erase a) α - 1 :=
  (exists_inv (isCoprime_van (notMem_erase a S) α) m).choose_spec

/-- Construction for cauchy matrix used in `Theta.Jet.jets_apply`, `Theta.Jet.op_cauchy`. -/
def jets : Pol 𝓜 →+ (S × Fin m → L.M) := .mk' (fun f p => (aff p.1.1 ρ • unit S m α p.1 • f).val p.2) fun _ _ => by ext; simp

variable {S ρ m α}

theorem jets_apply (f : Pol 𝓜) (p) : jets S ρ m α f p = (aff p.1.1 ρ • unit S m α p.1 • f).val p.2 := rfl

theorem level_apply (n) (Q : Polys K) : Polys.level n Q = Q.val n := rfl

theorem block_cauchy (hρ : ρ ≠ 0) (a b : S) (k : Fin m) (l : Fin α) :
    block (cauchy S ρ m α) (a, k) (b, l) = blk (aff a.1 ρ * times (unit S m α a * van (S.erase b) α) * back b.1 ρ) k l := by
  refine block_eq fun n p q => ?_
  have hk : index (k, p) < m * n ! := index_lt k.2 p
  have hl : index (l, q) < α * n ! := index_lt l.2 q
  have lin : (C (-b.1 / ρ) + C ρ⁻¹ * X).comp (C a.1 + C ρ * X) = X + C ((a.1 - b.1) / ρ) := Polynomial.funext fun x => by simp; field_simp; ring
  have dvd {Q : Polys K} (h : T a.1 ^ m ∣ Q) : X ^ (m * n !) ∣ (Polys.level n Q).comp (C a.1 + C ρ * X) := by
    have := map_dvd (Polys.level n) h
    rw [level_apply, T_pow_val] at this
    simpa using triangular_aff (show a.1 + ρ * 0 = a by simp) n _ _ this
  simp only [cauchy, Matrix.of_apply, blk_val, Ops.mul_val, aff_val, times_val]
  rw [mul_comp, X_pow_comp, pow_comp, lin]
  rw [show k * n ! + p = index (k, p) from rfl, show l * n ! + q = index (l, q) from rfl]
  generalize index (k, p) = i, index (l, q) = j at *
  by_cases e : a = b
  · have := X_pow_dvd_iff.1 ((dvd (unit_spec S m α a).2).mul_right (X ^ j)) i hk
    rw [map_sub, map_one, sub_comp, one_comp, sub_mul, one_mul, coeff_sub, sub_eq_zero, coeff_X_pow, level_apply] at this
    rw [← e, ite_eq_left rfl, sub_self, zero_div, C_0, add_zero]; exact this.symm
  have h : T a.1 ^ m ∣ unit S m α a * van (S.erase b) α * T b.1 ^ α - T a.1 ^ α := by
    convert (unit_spec S m α a).2.mul_right (T a.1 ^ α) using 1
    linear_combination unit S m α a * (van_erase b.2 α - van_erase a.2 α)
  generalize unit S m α a * van (S.erase b) α = Q at *
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hl
  have t (b : K) : (Polys.level n (T b ^ α)).comp (C a.1 + C ρ * X) * C ρ⁻¹ ^ (α * n !) = (X + C ((a.1 - b) / ρ)) ^ (α * n !) := by
    rw [level_apply, T_pow_val, pow_comp, ← mul_pow]
    congr 1; exact Polynomial.funext fun x => by simp; field_simp; ring
  replace h := (dvd h).mul_right (C ρ⁻¹ ^ (α * n !))
  rw [map_sub, map_mul, sub_comp, mul_comp, sub_mul, mul_assoc, t, t, sub_self, zero_div, C_0, add_zero] at h
  rw [ite_eq_right e, coeff_of_dvd (e := r) (E := α * n !) (div_ne_zero (sub_ne_zero.2 (Subtype.val_injective.ne e)) hρ) (by rwa [mul_assoc, ← pow_add, ← add_assoc, ← hr]) hk]
  obtain z | z := lt_or_ge i (α * n !)
  · simp [z, z.not_ge]
  · simp [z, z.not_gt, show i - j = r + (i - α * n !) + 1 by omega]

theorem op_cauchy (hρ : ρ ≠ 0) (x) :
    op 𝓜 (cauchy S ρ m α) x = jets S ρ m α (numer α fun b : S => back b.1 ρ • poly 𝓜 fun l => x (b, l)) := by
  ext ⟨a, k⟩
  simp only [op_apply, Fintype.sum_prod_type, block_cauchy hρ, jets_apply, numer, Finset.smul_sum, Pol.sum_val]
  refine sum_congr rfl fun b _ => (smul_poly _ (fun l => x (b, l)) _).symm.trans ?_
  simp only [mul_smul, times_smul]

theorem mem_fractions (hρ : ρ ≠ 0) {y} : y ∈ fractions 𝓜 S ρ m α ↔ ∃ f : Pol 𝓜, f ∈ below (α * #S) ∧ jets S ρ m α f = y := by
  simp only [fractions, Theta.mem_image, op_cauchy hρ]
  refine ⟨fun ⟨x, _, e⟩ => ⟨_, numer_below fun _ => aff_below (poly_below _) _ _, e⟩, ?_⟩
  rintro ⟨f, hf, rfl⟩
  obtain ⟨h, d, rfl⟩ := exists_numer hf
  choose x e using fun b => exists_poly (aff_below (d b) b.1 ρ)
  exact ⟨fun p => x p.1 p.2, trivial, by simp only [e, back_aff hρ]⟩

end GaussianFoundations.Theta.Jet
