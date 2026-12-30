-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.ChargeProjections
import GaussianModel.Foundations.ChargedBits.HiddenVariables
import GaussianModel.Foundations.ChargedBits.Charge

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Equiv Filter Finsupp
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {Γ : Rules}

/-- `Γ.on I a ∧ Γ.mor a 0`, as used in `TestsBoundedBy.Action.neutral`, `TestsBoundedBy.Action.auto`. -/
def Rules.Const (Γ : Rules) (I : Finset Site) (a : Γ.R) : Prop := Γ.on I a ∧ Γ.mor a 0

variable (K Γ) in
/-- Structure for operator relations with fields including `div`, `div_nonneg`, `degree_div`, `div_inf`. See `TestsBoundedBy.exists_operators`. -/
structure Operators where
  /-- Field of `Operators` used by `TestsBoundedBy.Action.large`. -/
  div : Spot K → Γ.𝒟.group
  div_nonneg (p) : 0 ≤ div p
  degree_div (p) : Γ.𝒟.degree (div p) = 1
  div_inf {p q} : p ≠ q → div p ⊓ div q = 0
  /-- Field of `Operators` used by `TestsBoundedBy.Action.large`. -/
  site : Site
  /-- Field of `Operators` used by `TestsBoundedBy.Action.large`. -/
  mat : Large K →+* Γ.R
  on_mat (a) : Γ.on {site} (mat a)
  mat_congr {a b : Large K} : (∀ᶠ n in atTop, a.1 n = b.1 n) → mat a = mat b
  mor_mat {a : Large K} {D} : SizeLe a.1 D → Γ.mor (mat a) (linearCombination ℝ div D)
  const_swap (s t) : Γ.Const {s, t} (Γ.swap s t)
  swap_swap (s t) : Γ.swap s t * Γ.swap s t = 1
  /-- Field of `Operators` used by `TestsBoundedBy.Action.perm_graph`, `TestsBoundedBy.Action.gate`. -/
  gate : Perm (Site → Bool) → Γ.R
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  const_gate {I : Finset Site} {γ} : IsGate ↑I γ → Γ.Const I (gate γ)
  /-- Field of `Operators` used by `TestsBoundedBy.Action.perm_fixed`, `TestsBoundedBy.Action.exists_bits`. -/
  e : (Site →₀ ℝ) → ℝ → Γ.R
  const_e (ξ t) : Γ.Const ξ.support (e ξ t)
  comm (ξ η s t) : e ξ s * e η t = e η t * e ξ s
  anti (ξ) {s t} : s ≤ t → e ξ s * e ξ t = e ξ t
  inf (ξ η s t) : e (ξ + η) (s + t) * (e ξ s * e η t) = e ξ s * e η t
  zero {t} : 0 < t → e 0 t = 0
  sup (ξ t) : e (-ξ) (-t) * (1 - e ξ t) = 1 - e ξ t
  smul (ξ t) {c : ℝ} : 0 < c → e (c • ξ) t * e ξ (t / c) = e ξ (t / c) ∧ e ξ (t / c) * e (c • ξ) t = e (c • ξ) t
  gateAbsorption {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → e ξ t * (gate γ * e ξ t) = gate γ * e ξ t
  move_e {σ : Perm Site} {ξ η : Site →₀ ℝ} (t) : σ ∈ finitary → (∀ s, η (σ s) = ξ s) → e η t * (gate (bits σ) * e ξ t) = gate (bits σ) * e ξ t
  swap_e (a b) (ξ : Site →₀ ℝ) (t) : e (ξ.equivMapDomain (swap a b)) t * (Γ.swap a b * e ξ t) = Γ.swap a b * e ξ t
  swapConjGate {I : Finset Site} {γ} (a b) : IsGate ↑I γ → Γ.swap a b * gate γ = gate (bits (swap a b) * γ * (bits (swap a b))⁻¹) * Γ.swap a b
  first : Γ.weight 0 = 1 ∧ ∃ a b, ∃ t > 0, Γ.test 0 = 1 - e (single a 1 + -single b 1) t
  later : ∃ c > 0, ∀ k : ℕ, Γ.weight (k + 1) = c ∧ Γ.test (k + 1) = 1 - e (single site 1) (-√√k) * e (-single site 1) (-√√k)

theorem Operators.hasUnits (O : Operators K Γ) : Γ.HasUnits := fun ι _ _ _ => by
  have ex (n : ℕ) : ∃ E : ι → ι → Matrix (Fin n !) (Fin n !) K, (∀ i j x y, E i j x y = 0 ∨ E i j x y = 1) ∧
      (Fintype.card ι ≤ n → ∑ i, E i i = 1 ∧ ∀ i j k l, E i j * E k l = if j = k then E i l else 0) := by
    by_cases l : Fintype.card ι ≤ n; swap; exact ⟨0, by simp [l]⟩
    obtain ⟨m, h⟩ := Nat.dvd_factorial Fintype.card_pos l
    have e : ι × Fin m ≃ Fin n ! := Fintype.equivOfCardEq (by simp [h])
    obtain ⟨f, h⟩ : ∃ f : Matrix ι ι K →+* Matrix (Fin n !) (Fin n !) K,
        ∀ a x y, f a x y = if (e.symm x).2 = (e.symm y).2 then a (e.symm x).1 (e.symm y).1 else 0 :=
      ⟨(Matrix.reindexAlgEquiv K K e).toRingHom.comp ((Matrix.blockDiagonalRingHom ι (Fin m) K).comp (Pi.constRingHom _ _)), fun _ _ _ => rfl⟩
    refine ⟨fun i j => f (.single i j 1), fun i j x y => by simp only [h, Matrix.single_apply]; split_ifs <;> simp,
      fun _ => ⟨by rw [← map_sum, Matrix.sum_single_one, map_one], fun i j k l => ?_⟩⟩
    rw [← map_mul]; split <;> simp [*]
  choose E z h using ex
  let F i j : Large K := ⟨(E · i j), .of_zero_one (z · i j)⟩
  refine ⟨fun i j => O.mat (F i j), fun i j => ?_, ?_, fun i j k l => ?_⟩
  · simpa using O.mor_mat (a := F i j) (D := 0) fun v c (l : 0 < c) => .of_forall fun n x y =>
      le_trans (by obtain h | h := z n i j x y <;> simp [F, h]) (Real.one_le_exp (by positivity))
  · rw [← map_sum, ← O.mat.map_one]; exact O.mat_congr ((eventually_ge_atTop _).mono fun n m => by simpa using (h n m).1)
  · rw [← map_mul, ← O.mat.map_zero, ← apply_ite]
    exact O.mat_congr ((eventually_ge_atTop _).mono fun n m => ((h n m).2 i j k l).trans (by split <;> rfl))

variable {L : Lin} [Ranked L] [Complete L] [Degrees L] (W : FirstWorld K L)

theorem exists_apart_charges : ∃ a b, ∃ t > 0, W.q (single a 1 + -single b 1) t ≠ ⊥ := by
  by_contra! h
  have le a b : W.q (single a 1 + -single b 1) ≤ 0 := Flag.le_def.2 fun t => by
    rw [Flag.zero_apply]; split_ifs with l; exacts [le_top, (h a b t (not_le.1 l)).le]
  obtain ⟨a, b, ne⟩ := exists_pair_ne Site
  have z := (le a b).antisymm (by grw [← W.linear.1.add_neg (single a 1 + -single b 1), neg_add_rev, neg_neg, le b a, add_zero])
  obtain ⟨c, p, e⟩ := W.pair_q
  specialize e (single a 1) (single a 1 + -single b 1)
  rw [z, Flag.pair_zero_right, sum_single_index (zero_mul _), Finsupp.add_apply, Finsupp.neg_apply] at e; simp [ne, p.ne] at e

include W in
theorem exists_operators : ∃ (Γ : Rules) (_ : Operators K Γ) (A : Approx Γ), A.Good ∧ Err A.L 0 ∧ ∑' k, A.fine k < 1 := by
  obtain ⟨a, b, t, p, ne⟩ := exists_apart_charges W
  obtain ⟨m, sum⟩ := (integrable_iff (W.linear.1.add_neg (single a 1))).1 (W.integrable_q a)
  obtain ⟨c, q, lt⟩ := exists_pos_mul_lt ((rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 ne)) m
  lift c to NNReal using q.le
  have gen (ξ : Site →₀ ℝ) t : W.proj ξ t ∈ W.germ.gen ξ.support := FirstWorld.Gen.proj t (by simp)
  let e ξ t : W.germ.ring := ⟨_, W.germ.gen_mem (gen ξ t)⟩
  obtain ⟨g, hg⟩ : ∃ g : _ → W.germ.ring, ∀ {I : Finset Site} {γ}, IsGate ↑I γ → (g γ).1 = W.gate γ := by
    classical
    exact ⟨fun γ => if h : W.gate γ ∈ W.germ.ring then ⟨_, h⟩ else 0, fun h => by simp [W.germ.gen_mem (FirstWorld.Gen.gate h)]⟩
  obtain ⟨A, err, mor, ker⟩ := W.germ.exists_approx
    (fun | 0 => 1 - e (single a 1 + -single b 1) t | k + 1 => 1 - e (single a 1) (-√√k) * e (-single a 1) (-√√k)) fun | 0 => 1 | _ + 1 => c
  have fix {ξ t x} (m : x ∈ W.q ξ t) : W.proj ξ t (x ()) = x () := (W.proj_eq ξ t).2 ⟨m, by simp⟩
  have l₀ : A.fine 0 ≤ 1 - rk (W.q (single a 1 + -single b 1) t) :=
    (one_mul _).trans_le (sub_le_sub_left (ker (1 - e _ t) _ fun x m => sub_eq_zero.2 (fix m).symm) 1)
  have l (k : ℕ) : A.fine (k + 1) ≤ c * (rk (⊤ : L.Sub Unit) - rk (W.q (single a 1) (-√√k) ⊓ W.q (-single a 1) (-√√k))) :=
    mul_le_mul_of_nonneg_left (sub_le_sub (by simp) (ker _ _ fun x m => sub_eq_zero.2 ((congrArg _ (fix m.2)).trans (fix m.1)).symm)) c.2
  have s := (sum.mul_left (c : ℝ)).summable.of_nonneg_of_le (fun _ => A.fine_nonneg _) l
  refine ⟨_, ?_, A, ⟨mor, (summable_nat_add_iff 1).1 s⟩, err, by rw [tsum_eq_zero_add' s]; linarith [hasSum_le l s.hasSum (sum.mul_left _)]⟩
  have one : IsGate ↑(∅ : Finset Site) (1 : Perm (Site → Bool)) := ⟨by simp, by simp⟩
  exact {
    div := W.div, div_nonneg := W.div_nonneg, degree_div := W.divisorDegree_div, div_inf := W.div_inf, site := a, gate := g, e
    mat := (W.mat a).codRestrict W.germ.ring fun x => W.germ.gen_mem (FirstWorld.Gen.mat x (Finset.mem_singleton_self a))
    on_mat x := Subring.subset_closure (FirstWorld.Gen.mat x (Finset.mem_singleton_self a))
    mat_congr h := Subtype.ext (W.mat_congr a h)
    mor_mat := W.mat_morphism a
    const_swap s t := ⟨W.germ.θ_mem (swap_fix s t), mor_zero.2 (W.germ.θ _).1.2⟩
    swap_swap s t := Subtype.ext (congrArg (·.1.1) (map_mul_eq_one W.germ.θ (a := ⟨swap s t, _, swap_fix s t⟩) (b := ⟨swap s t, _, swap_fix s t⟩)
      (Subtype.ext (swap_mul_self s t))))
    gate_one := Subtype.ext ((hg one).trans W.gate_one)
    gate_mul h h' := Subtype.ext ((hg (isGate_mul h h')).trans ((W.gate_mul h h').trans congr($(hg h) * $(hg h')).symm))
    const_gate h := ⟨Subring.subset_closure (hg h ▸ FirstWorld.Gen.gate h), show Mor _ _ from hg h ▸ W.isMorphismGate h⟩
    const_e ξ t := ⟨Subring.subset_closure (gen ξ t), mor_zero.2 (W.proj_ends ξ t)⟩
    comm ξ η s t := Subtype.ext (W.mul_proj t (W.proj_ends ξ s).choose_spec.1 (W.proj_q _ _ · _) (W.proj_q _ _ · _))
    anti ξ s t l := Subtype.ext (W.proj_mul _ _ fun u => (W.q ξ).antitone l (W.proj_mem ξ t u))
    inf ξ η s t := Subtype.ext (W.proj_mul _ _ fun u => W.linear.1 ξ η ▸ Flag.inf_le_add (W.q ξ) (W.q η) le_rfl
      ⟨W.proj_mem ξ s _, W.proj_q ξ η t s _ (W.proj_mem η t u)⟩)
    zero {t} p := Subtype.ext (AddMonoidHom.ext fun u => show W.proj 0 t u = 0 by
      simpa [W.linear.1.zero, Flag.zero_apply, p.not_ge, funext_iff] using W.proj_mem 0 t u)
    sup ξ t := Subtype.ext (W.proj_mul _ _ fun u => (W.q (-ξ)).above_le _ ((W.proj_eq ξ t (u := u)).1 rfl).2)
    smul ξ t c p := have k : W.q (c • ξ) t = W.q ξ (t / c) := by rw [W.linear.2 c p.le, Flag.smul_apply _ p]
      ⟨Subtype.ext (W.proj_mul _ _ fun u => k.ge (W.proj_mem _ _ u)), Subtype.ext (W.proj_mul _ _ fun u => k.le (W.proj_mem _ _ u))⟩
    gateAbsorption t h k := Subtype.ext (W.proj_mul _ _ fun u => by rw [Subring.coe_mul, hg h]; exact W.gate_q t h k _ (W.proj_mem _ t u))
    move_e {σ ξ η} t h k := Subtype.ext (W.proj_mul _ _ fun u => by
      rw [Subring.coe_mul, hg (isGate_bits h.choose_spec)]
      exact W.move_q t (inv_mem h).choose_spec (fun _ => rfl) (by simp [← k]) _ (W.proj_mem ξ t u))
    swap_e a b ξ t := Subtype.ext (W.proj_mul _ _ fun u => W.index_q _ t (swap_fix a b) _
      (W.move_q (γ := bits (swap a b)) t (swap_fix a b) (fun _ => rfl) (fun _ => rfl) _ (W.proj_mem ξ t u)))
    swapConjGate {I γ} a b h := Subtype.ext <| by
      have k := isGate_conj_bits h (swap a b); rw [← Finset.coe_image, map_inv] at k
      have s : IsGate ↑({a, b} : Finset Site) (bits (swap a b)) := isGate_bits (swap_fix a b)
      show SemiconjBy (W.index (swap a b) * W.gate (bits (swap a b))) (g γ).1 (g _).1
      rw [hg h, hg k]
      exact .mul_left (W.commute_gate_index k ⟨_, swap_fix a b⟩).symm (by rw [SemiconjBy, ← W.gate_map_mul s h, ← W.gate_map_mul k s]; simp)
    first := ⟨rfl, a, b, t, p, rfl⟩
    later := ⟨c, q, fun _ => ⟨rfl, rfl⟩⟩ }

end GaussianFoundations.TestsBoundedBy
