-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.MarkedLine.PolynomialModule

noncomputable section
namespace GaussianFoundations.Theta.Jet
open Polynomial Finset
open scoped Nat Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {k m D : ℕ} {f g : Pol 𝓜} {a b c : K}
  {Q R U : Polys K} {S : Finset K} {Y : L.Sub Unit}

/-- `pw (X - C b)`, as used in `Theta.Jet.aff_T`, `Theta.Jet.T_below`. -/
def T (b : K) : Polys K := pw (X - C b)

/-- `∏ b ∈ S, T b ^ m`, as used in `Theta.Jet.van_mult`, `Theta.Jet.mult_van`. -/
def van (S : Finset K) (m : ℕ) : Polys K := ∏ b ∈ S, T b ^ m

theorem T_pow_val (b : K) (m n) : (T b ^ m).val n = (X - C b) ^ (m * n !) := (pow_mul' ..).symm

theorem isCoprime_van (h : a ∉ S) (m) : IsCoprime (van S m) (T a) := .prod_left fun _ e =>
  (isCoprime_factorialPower (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (ne_of_mem_of_not_mem e h)).isUnit)).pow_left

theorem van_erase (h : a ∈ S) (m) : T a ^ m * van (S.erase a) m = van S m := mul_prod_erase S (T · ^ m) h

theorem exists_inv (h : IsCoprime Q (T a)) (m : ℕ) : ∃ U, IsCoprime U (T a) ∧ T a ^ m ∣ U * Q - 1 := by
  obtain ⟨u, v, e⟩ := h.pow_right (n := m + 1)
  exact ⟨u, ⟨Q, v * T a ^ m, by linear_combination e⟩, -v * T a, by linear_combination e⟩

theorem shift_val (m k) (f : Pol 𝓜) : (T (0 : K) ^ m • f).val k = if m ≤ k then f.val (k - m) else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := exists_add_of_le h
    refine smul_val_eq (A := times _) (fun n p q => ?_) f
    rw [times_val, T_pow_val]; simp [coeff_X_pow_mul', add_mul, add_assoc]
  · refine smul_val_zero (A := times _) (fun n p q => ?_) f
    rw [times_val, T_pow_val]; simp [coeff_X_pow_mul', (index_lt (not_le.1 h) q).not_ge]

theorem aff_aff (a c a' c' : K) (f : Pol 𝓜) : aff a c • aff a' c' • f = aff (a' + c' * a) (c' * c) • f := by
  rw [← mul_smul]; exact congrArg (· • f) (ops_ext fun n p => by simp [comp_assoc, mul_add, add_assoc, mul_assoc])

@[simp] theorem aff_id (f : Pol 𝓜) : aff (0 : K) 1 • f = f := by rw [show aff (0 : K) 1 = 1 from ops_ext (by simp), one_smul]

/-- `aff (-a / c) c⁻¹`, as used in `Theta.Jet.back_aff`, `Theta.Jet.aff_back`. -/
abbrev back (a c : K) : Ops K := aff (-a / c) c⁻¹

theorem back_aff (h : c ≠ 0) (a : K) (f : Pol 𝓜) : back a c • aff a c • f = f := by simp [aff_aff, mul_div_cancel₀, h]
theorem aff_back (h : c ≠ 0) (a : K) (f : Pol 𝓜) : aff a c • back a c • f = f := by simp [aff_aff, div_eq_inv_mul, h]

theorem aff_T {z} (h : a + c * b = z) (m : ℕ) (f : Pol 𝓜) : aff a c • T z ^ m • f = T b ^ m • pw (C c) ^ m • aff a c • f := by
  simp only [← times_smul, ← mul_smul]
  refine congrArg (· • f) (ops_ext fun n p => ?_)
  have : C a + C c * X - C z = (X - C b) * C c := by rw [← h, C_add, C_mul]; ring
  change (((X - C z) ^ n !) ^ m * p).comp (C a + C c * X) = ((X - C b) ^ n !) ^ m * ((C c ^ n !) ^ m * p.comp (C a + C c * X))
  simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, this, mul_pow, mul_assoc]

theorem aff_below (h : f ∈ below D) (a c : K) : aff a c • f ∈ below D := by
  refine smul_below (fun n i e => lt_of_le_of_lt ?_ e) h
  rw [aff_val, X_pow_comp]
  exact (natDegree_pow_le_of_le i (m := 1) (by compute_degree)).trans (by simp)

theorem aff_below_iff (h : c ≠ 0) (a : K) : aff a c • f ∈ below D ↔ f ∈ below D :=
  ⟨fun e => back_aff h a f ▸ aff_below e _ _, fun e => aff_below e _ _⟩

theorem T_below : T a ^ m • f ∈ below D ↔ f ∈ below (D - m) := by
  rw [← aff_below_iff one_ne_zero a, aff_T (b := 0) (by simp), ← aff_below_iff one_ne_zero a (f := f), map_one, map_one, one_pow, one_smul]
  refine ⟨fun h k e => by simpa [shift_val] using h (k + m) (by omega), fun h k e => ?_⟩
  simp [shift_val, h (k - m) (by omega)]

theorem van_below : van S m • f ∈ below D ↔ f ∈ below (D - m * #S) := by
  induction S using Finset.cons_induction generalizing D with
  | empty => simp [van]
  | cons a S h ih => rw [van, prod_cons, mul_smul, T_below, ← van, ih, card_cons, Nat.sub_sub, mul_add_one, add_comm]

/-- `LinearMap.range (LinearMap.lsmul _ _ Q)`, as used in `Theta.Jet.mem_mult`, `Theta.Jet.van_mult`. -/
def mult (Q : Polys K) : Submodule (Polys K) (Pol 𝓜) := LinearMap.range (LinearMap.lsmul _ _ Q)

theorem mem_mult : f ∈ mult Q ↔ ∃ g : Pol 𝓜, Q • g = f := .rfl
theorem mult_of_dvd (h : Q ∣ R) (f : Pol 𝓜) : R • f ∈ mult Q := h.elim fun U e => mem_mult.2 ⟨U • f, by rw [e, mul_smul]⟩
theorem van_mult (h : a ∈ S) (m) (f : Pol 𝓜) : van S m • f ∈ mult (T a ^ m) := mult_of_dvd ⟨_, (van_erase h m).symm⟩ f

theorem inv_smul_sub (h : R ∣ U * Q - 1) (f : Pol 𝓜) : U • Q • f - f ∈ mult R := by simpa [sub_smul, mul_smul] using mult_of_dvd h f
theorem smul_inv_sub (h : R ∣ U * Q - 1) (f : Pol 𝓜) : Q • U • f - f ∈ mult R := inv_smul_sub (mul_comm U Q ▸ h) f

theorem solve (h : R ∣ U * Q - 1) (e : f - U • g ∈ mult R) : Q • f - g ∈ mult R := by
  simpa [smul_sub] using add_mem (Submodule.smul_mem _ Q e) (smul_inv_sub h g)

theorem aff_mult {z} (e : a + c * b = z) (h : f ∈ mult (T z ^ m)) : aff a c • f ∈ mult (T b ^ m) := by
  obtain ⟨g, rfl⟩ := mem_mult.1 h; rw [aff_T e]; exact mult_of_dvd dvd_rfl _

theorem mult_iff_jet (hc : c ≠ 0) : f ∈ mult (T a ^ m) ↔ ∀ k < m, (aff a c • f).val k = 0 := by
  refine ⟨fun h k l => ?_, fun h => ?_⟩
  · obtain ⟨g, e⟩ := mem_mult.1 (aff_mult (a := a) (c := c) (b := 0) (by simp) h)
    simp [← e, shift_val, l.not_ge]
  rw [← back_aff hc a f]
  generalize aff a c • f = g at h
  refine aff_mult (z := 0) (by ring) (mem_mult.2 ⟨.mk (fun k => g.val (k + m)) ((eventually_below g).mono fun k h => h _ (k.le_add_right m)), ?_⟩)
  ext k; rw [shift_val]; split_ifs with e
  exacts [by simp [e], (h k (not_le.1 e)).symm]

theorem sub_mult_iff (hc : c ≠ 0) : f - g ∈ mult (T a ^ m) ↔ ∀ k < m, (aff a c • f).val k = (aff a c • g).val k := by
  simp [mult_iff_jet hc, smul_sub, sub_eq_zero]

theorem mult_van (h : ∀ a ∈ S, f ∈ mult (T a ^ m)) : f ∈ mult (van S m) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨f, one_smul ..⟩
  | cons a S ha ih =>
    obtain ⟨g, e⟩ := mem_mult.1 (ih fun b e => h b (by simp [e]))
    obtain ⟨g', e'⟩ := mem_mult.1 (h a (by simp))
    obtain ⟨u, v, z⟩ := (isCoprime_van ha m).pow_right (n := m)
    refine mem_mult.2 ⟨u • g' + v • g, ?_⟩
    rw [van, prod_cons, ← van]
    linear_combination (norm := module) (u * van S m) • e' + (v * T a ^ m) • e + z • f

theorem eq_zero_of_mult (hf : f ∈ below (m * #S)) (h : ∀ a ∈ S, f ∈ mult (T a ^ m)) : f = 0 := by
  obtain ⟨g, rfl⟩ := mem_mult.1 (mult_van h)
  rw [van_below, Nat.sub_self, below_zero] at hf; rw [hf, smul_zero]

/-- Construction for hermite interpolation used in `Theta.Jet.rem_sub`, `Theta.Jet.rem_below`. -/
def rem (a c : K) (m : ℕ) (f : Pol 𝓜) : Pol 𝓜 := back a c • poly 𝓜 fun k : Fin m => (aff a c • f).val k

theorem rem_below : rem a c m f ∈ below m := aff_below (poly_below _) _ _
theorem rem_sub (hc : c ≠ 0) (a m) (f : Pol 𝓜) : rem a c m f - f ∈ mult (T a ^ m) :=
  (sub_mult_iff hc).2 fun k h => by rw [rem, aff_back hc]; exact poly_val _ ⟨k, h⟩

theorem exists_solve (h : IsCoprime Q (T a)) (m : ℕ) (g : Pol 𝓜) : ∃ f ∈ below m, Q • f - g ∈ mult (T a ^ m) :=
  (exists_inv h m).elim fun _ e => ⟨_, rem_below, solve e.2 (rem_sub one_ne_zero ..)⟩

/-- `∑ b : S, van (S.erase b) m • h b`, as used in `Theta.Jet.numer_below`, `Theta.Jet.exists_numer`. -/
def numer (m : ℕ) (h : S → Pol 𝓜) : Pol 𝓜 := ∑ b : S, van (S.erase b) m • h b

theorem numer_below {h : S → Pol 𝓜} (e : ∀ b, h b ∈ below m) : numer m h ∈ below (m * #S) := sum_mem fun b _ =>
  van_below.2 (below_mono (e b) (by rw [← card_erase_add_one b.2, mul_add_one]; omega))

theorem hermite (m : ℕ) (g : S → Pol 𝓜) : ∃ h : S → Pol 𝓜, (∀ b, h b ∈ below m) ∧ ∀ a : S, numer m h - g a ∈ mult (T a.1 ^ m) := by
  choose h hb e using fun a : S => exists_solve (isCoprime_van (notMem_erase a.1 S) m) m (g a)
  refine ⟨h, hb, fun a => ?_⟩
  rw [numer, ← sum_erase_add _ _ (mem_univ a), add_sub_assoc]
  exact add_mem (sum_mem fun b z => van_mult (mem_erase.2 ⟨fun e => ne_of_mem_erase z (Subtype.ext e.symm), a.2⟩) ..) (e a)

theorem exists_numer (hf : f ∈ below (m * #S)) : ∃ h : S → Pol 𝓜, (∀ b, h b ∈ below m) ∧ numer m h = f :=
  (hermite m fun _ => f).imp fun _ h => ⟨h.1, sub_eq_zero.1 (eq_zero_of_mult (sub_mem (numer_below h.1) hf) fun a e => h.2 ⟨a, e⟩)⟩

/-- Construction for hermite interpolation used in `Theta.Jet.mem_valued`, `Theta.Jet.smul_valued`. -/
def valued (Y : L.Sub Unit) : Submodule (Polys K) (Pol 𝓜) where
  carrier := {f | ∀ (A : Ops K) k, (fun _ => (A • f).val k) ∈ Y}
  zero_mem' := by simp
  add_mem' h h' A k := by rw [smul_add]; exact add_mem (h A k) (h' A k)
  smul_mem' Q f h A k := by rw [← times_smul, ← mul_smul]; exact h _ k

theorem smul_valued (h : f ∈ valued Y) (A : Ops K) : A • f ∈ valued Y := fun B k => by rw [← mul_smul]; exact h _ k

theorem mem_valued (hY : On {𝓜.site}ᶜ Y) : f ∈ valued Y ↔ ∀ k, (fun _ => f.val k) ∈ Y :=
  ⟨fun h => by simpa using h 1, smul_val_mem hY⟩

theorem poly_valued (hY : On {𝓜.site}ᶜ Y) {x} : poly 𝓜 x ∈ valued Y ↔ x ∈ Y.pow (Fin D) := by
  rw [mem_valued hY, Lin.Sub.mem_pow]
  exact ⟨fun h k => by simpa using h k, fun h k => by by_cases e : k < D <;> simp [poly, e, h]⟩

/-- `valued Y ⊔ mult (T b ^ m)`, as used in `Theta.Jet.obeys_top`, `Theta.Jet.smul_obeys`. -/
def obeys (Y : L.Sub Unit) (b : K) (m : ℕ) : Submodule (Polys K) (Pol 𝓜) := valued Y ⊔ mult (T b ^ m)

@[simp] theorem obeys_top : f ∈ obeys ⊤ b m := Submodule.mem_sup_left fun _ _ => trivial
theorem obeys_of_mult (h : f ∈ mult (T b ^ m)) : f ∈ obeys Y b m := Submodule.mem_sup_right h

theorem smul_obeys {A : Ops K} (hA : ∀ g : Pol 𝓜, g ∈ mult (T a ^ m) → A • g ∈ mult (T b ^ m)) (h : f ∈ obeys Y a m) : A • f ∈ obeys Y b m := by
  obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.1 h
  rw [smul_add]; exact Submodule.add_mem_sup (smul_valued hf A) (hA g hg)

theorem obeys_iff_jet (hY : On {𝓜.site}ᶜ Y) (hc : c ≠ 0) : f ∈ obeys Y a m ↔ ∀ k < m, (fun _ => (aff a c • f).val k) ∈ Y := by
  refine ⟨fun h k l => ?_, fun h => ?_⟩
  · obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.1 h
    simpa [(mult_iff_jet hc).1 hg k l] using hf (aff a c) k
  · rw [← sub_sub_cancel (rem a c m f) f]
    exact Submodule.sub_mem_sup (smul_valued ((poly_valued hY).2 (Lin.Sub.mem_pow.2 fun k => h k k.2)) _) (rem_sub hc ..)

theorem smul_obeys_iff (h : IsCoprime Q (T a)) : Q • f ∈ obeys Y a m ↔ f ∈ obeys Y a m := by
  obtain ⟨U, -, e⟩ := exists_inv h m
  exact ⟨fun h => by simpa using sub_mem (Submodule.smul_mem _ U h) (obeys_of_mult (inv_smul_sub e f)), Submodule.smul_mem _ Q⟩

end GaussianFoundations.Theta.Jet
