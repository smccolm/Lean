-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Lemmas
import GaussianModel.Foundations.RiemannRoch.Stage.Defs
import GaussianModel.Foundations.RiemannRoch.Statement

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Lin.Sub Filter Topology
variable {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {ε : ℝ}

/-- `1 / (n + 1)`, as used in `RiemannRochFamily.Tower.on_R`, `RiemannRochFamily.Tower.on_I`. -/
def stageTolerance (n : ℕ) : ℝ := 1 / (n + 1)

theorem tolerance_pos₂ (n) : 0 < stageTolerance n := Nat.one_div_pos_of_nat
theorem tolerance_le₂ (n) : stageTolerance n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
theorem tendsto_tolerance_atTop : Tendsto stageTolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
theorem tendsto_index : Tendsto (fun n => n) 𝓤ₙ atTop := Nat.hyperfilter_le_atTop
theorem tendsto_tolerance : Tendsto stageTolerance 𝓤ₙ (𝓝 0) := tendsto_tolerance_atTop.comp tendsto_index

theorem tendsto_zero {f : ℕ → ℝ} (p : ∀ n, 0 ≤ f n) (h : ∀ ε > 0, ∀ᶠ n in 𝓤ₙ, f n ≤ ε) : Tendsto f 𝓤ₙ (𝓝 0) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun n => l.trans_le (p n), fun ε p => (h _ (half_pos p)).mono fun _ h => by linarith⟩

namespace Stage
variable {L : Lin} [World L] {c : ℝ} {m : ℕ} (P : Stage L c ε m)

/-- `⌊(P.s - w) / P.D⌋₊`, as used in `RiemannRochFamily.Tower.count_anti`, `RiemannRochFamily.Stage.E`. -/
def count (w : ℝ) : ℕ := ⌊(P.s - w) / P.D⌋₊

/-- `(Finset.Ico (P.count 0) (P.count (-1))).inf P.K`, as used in `RiemannRochFamily.Stage.map_E`, `RiemannRochFamily.Stage.E_lt_top`. -/
def E : L.Sub Unit := (Finset.Ico (P.count 0) (P.count (-1))).inf P.K

end Stage

/-- Structure for tower with fields including `down`, `down_induced`, `down_sup`, `down_comap`. See `Cat.Completion.exists_factor`. -/
structure PreFactor {L : Lin} [World L] (S : Set Site) (E' E : L.Sub Unit) where
  /-- Field of `PreFactor` used by `Cat.Completion.exists_thin`, `Cat.Completion.exists_factor`. -/
  down : Lax L L
  down_induced {ι : Type} [Finite ι] (X : L.Sub ι) : down (X ⊓ E.pow ι ⊔ E'.pow ι) = down X
  down_sup {ι : Type} [Finite ι] {X : L.Sub ι} (Y) : X ≤ E.pow ι → down (X ⊔ Y) = down X ⊔ down Y
  down_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : E'.pow κ ≤ X → down (X.comap f) = (down X).comap f
  rk_down {ι : Type} [Finite ι] (X : L.Sub ι) : rk (down X) = exc (X ⊓ E.pow ι) (E'.pow ι) / (rk E - rk E')
  ht_down {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (down X) ∧ ht (down X) ≤ ht X / (rk E - rk E')
  down_off {ι : Type} [Finite ι] {Y : L.Sub ι} : On Sᶜ Y → down Y = Y
  down_perm {ι : Type} [Finite ι] {g : Equiv.Perm Site} (X : L.Sub ι) : (∀ s ∈ S, g s = s) → down (perm g X) = perm g (down X)

/-- Structure for tower with fields including `L`, `L'`, `c`, `Λ`. See `RiemannRochFamily.Tower.D_le`. -/
structure Tower where
  /-- Field of `Tower` used by `RiemannRochFamily.Tower.on_R`, `RiemannRochFamily.Tower.on_I`. -/
  L : ℕ → Lin
  [world : ∀ n, World (L n)]
  /-- Field of `Tower` used by `RiemannRochFamily.Tower.to_θ`, `RiemannRochFamily.Tower.Γ_le`. -/
  L' : Lin
  [limitTensorDegreeStructure : World L']
  /-- Field of `Tower` used by `RiemannRochFamily.Tower.c_pos`, `RiemannRochFamily.Tower.on_R`. -/
  c : ℕ → ℝ
  /-- Field of `Tower` used by `RiemannRochFamily.Tower.to_θ`, `RiemannRochFamily.Tower.to_ψ`. -/
  Λ : ModelUltralimit (hyperfilter ℕ) L c L'
  /-- Field of `Tower` used by `RiemannRochFamily.Tower.on_R`, `RiemannRochFamily.Tower.on_I`. -/
  P (n : ℕ) : Stage (L n) (c n) (stageTolerance n) n
  /-- Field of `Tower` used by `RiemannRochFamily.Tower.on_R`, `RiemannRochFamily.Tower.on_I`. -/
  S : Set Site
  countable : S.Countable
  subset (n) : (P n).sites ⊆ S
  /-- Field of `Tower` used by `Cat.Completion.exists_thin`, `RiemannRochFamily.Tower.down`. -/
  factor (n) : PreFactor S (P n).E ⊤

attribute [instance] Tower.world Tower.limitTensorDegreeStructure

namespace Tower
variable (Ω : Tower)

/-- `∀ n, (Ω.L n).Sub ι`, as used in `RiemannRochFamily.Tower.Near.pi`, `RiemannRochFamily.Tower.Near.sup`. -/
abbrev Seq (ι : Type) := ∀ n, (Ω.L n).Sub ι
/-- `(Ω.P n).s`, as used in `RiemannRochFamily.Tower.s_pos`, `RiemannRochFamily.Tower.s_le_M`. -/
abbrev s (n : ℕ) := (Ω.P n).s
/-- `(Ω.P n).D`, as used in `RiemannRochFamily.Tower.D_le`, `RiemannRochFamily.Tower.D_pos`. -/
abbrev D (n : ℕ) := (Ω.P n).D
/-- `(Ω.P n).M`, as used in `RiemannRochFamily.Tower.M_pos`, `RiemannRochFamily.Tower.s_le_M`. -/
abbrev M (n : ℕ) := (Ω.P n).M
/-- `(Ω.P n).u`, as used in `RiemannRochFamily.Tower.u_pos`, `RiemannRochFamily.Tower.negl_err_of_eventually_le`. -/
abbrev u (n : ℕ) := (Ω.P n).u

theorem c_pos (n) : 0 < Ω.c n := Ω.Λ.pos n
theorem u_pos (n) : 0 < Ω.u n := (Ω.P n).u_pos
theorem D_pos (n) : 0 < Ω.D n := (Ω.P n).D_pos
theorem one_le_s (n) : 1 ≤ Ω.s n := le_trans (by simp) (Ω.P n).le_s
theorem s_pos (n) : 0 < Ω.s n := one_pos.trans_le (Ω.one_le_s n)
theorem D_le (n) : Ω.D n ≤ 1 := (Ω.P n).D_le.trans (tolerance_le₂ n)
theorem s_le_M (n) : Ω.s n ≤ Ω.M n := (le_div_self (Ω.s_pos n).le (Ω.D_pos n) (Ω.D_le n)).trans (Ω.P n).le_M
theorem one_le_M (n) : 1 ≤ Ω.M n := (Ω.one_le_s n).trans (Ω.s_le_M n)
theorem M_pos (n) : 0 < Ω.M n := one_pos.trans_le (Ω.one_le_M n)
theorem tendsto_D : Tendsto Ω.D 𝓤ₙ (𝓝 0) := squeeze_zero (fun n => (Ω.D_pos n).le) (fun n => (Ω.P n).D_le) tendsto_tolerance
theorem tendsto_s : Tendsto Ω.s 𝓤ₙ atTop :=
  tendsto_atTop_mono (fun n => le_trans (by simp) (Ω.P n).le_s) (tendsto_natCast_atTop_atTop.comp tendsto_index)
theorem tendsto_M : Tendsto Ω.M 𝓤ₙ atTop := tendsto_atTop_mono Ω.s_le_M Ω.tendsto_s

theorem base_subset (n) : (Ω.P n).base ⊆ Ω.S := (Ω.P n).base_subset.trans (Ω.subset n)
theorem point_subset (n i) : (Ω.P n).point i ⊆ Ω.S := ((Ω.P n).point_subset i).trans (Ω.subset n)
theorem on_R (n) : On Ω.S (Ω.P n).R := On.mono (Ω.P n).on_R (Ω.base_subset n)
theorem on_I (n i) : On Ω.S ((Ω.P n).I i) := On.mono ((Ω.P n).on_I i) (Ω.point_subset n i)
theorem on_K (n i) : On Ω.S ((Ω.P n).K i) := On.mono ((Ω.P n).on_K i) (Ω.subset n)
theorem on_K₀ (n) : On Ω.S (Ω.P n).K₀ := On.mono (Ω.P n).on_K₀ (Ω.subset n)
theorem off_I (n i) : On (Ω.P n).baseᶜ ((Ω.P n).I i) := On.compl ((Ω.P n).on_I i) ((Ω.P n).disjoint i)
theorem off_base {n} {X : (Ω.L n).Sub ι} (h : On Ω.Sᶜ X) : On (Ω.P n).baseᶜ X := On.mono h (Set.compl_subset_compl.2 (Ω.base_subset n))

/-- `(Nat.card ι - rk X) / Ω.u n`, as used in `RiemannRochFamily.Tower.cod_top`, `RiemannRochFamily.Tower.cod_pow`. -/
def cod {n} (X : (Ω.L n).Sub ι) : ℝ := (Nat.card ι - rk X) / Ω.u n

/-- `exc X Y / Ω.u n`, as used in `RiemannRochFamily.Tower.gap_top`, `RiemannRochFamily.Tower.gap_nonneg`. -/
def gap {n} (X Y : (Ω.L n).Sub ι) : ℝ := exc X Y / Ω.u n

section
variable {n : ℕ} (X Y : (Ω.L n).Sub ι)

theorem gap_nonneg : 0 ≤ Ω.gap X Y := div_nonneg (by simp) (Ω.u_pos n).le
theorem gap_eq_sup : Ω.gap X Y = Ω.cod Y - Ω.cod (X ⊔ Y) := by unfold gap cod exc; ring
theorem gap_eq_inf : Ω.gap X Y = Ω.cod (X ⊓ Y) - Ω.cod X := by rw [gap, cod, cod, excess_eq_rank_sub_rank_inf₂]; ring
theorem gap_top : Ω.gap ⊤ X = Ω.cod X := by simp [gap, cod, exc]
theorem cod_nonneg : 0 ≤ Ω.cod X := Ω.gap_top X ▸ Ω.gap_nonneg ..
@[simp] theorem cod_top : Ω.cod (⊤ : (Ω.L n).Sub ι) = 0 := by simp [cod]
@[simp] theorem cod_perm (g) : Ω.cod (perm g X) = Ω.cod X := by simp [cod]
theorem cod_pow (Q : (Ω.L n).Sub Unit) : Ω.cod (Q.pow ι) = Nat.card ι * Ω.cod Q := by simp [cod]; ring
theorem cod_anti {X Y : (Ω.L n).Sub ι} (l : X ≤ Y) : Ω.cod Y ≤ Ω.cod X := by have := Ω.u_pos n; unfold cod; gcongr

theorem gap_finsetInf (d : Finset ℕ) (Y : ℕ → (Ω.L n).Sub ι) : Ω.gap X (d.inf Y) ≤ ∑ j ∈ d, Ω.gap X (Y j) := by
  simp only [gap, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right ((excess_mono₃ (by simp) le_rfl).trans (exc_finsetInf_le_sum₂ d (fun _ => X) Y)) (Ω.u_pos n).le

end

/-- `∀ k : ℕ, ∀ᶠ n in 𝓤ₙ, Ω.M n ^ k * ρ n ≤ 1`, as used in `RiemannRochFamily.Tower.IsNegligibleSequence.add`, `RiemannRochFamily.Tower.IsNegligibleSequence.le_D`. -/
def IsNegligibleSequence (ρ : ℕ → ℝ) : Prop := ∀ k : ℕ, ∀ᶠ n in 𝓤ₙ, Ω.M n ^ k * ρ n ≤ 1

/-- Predicate for tower used in `RiemannRochFamily.Tower.Near.pi`, `RiemannRochFamily.Tower.Near.sup`. -/
def Near (X Y : Ω.Seq ι) : Prop := Tendsto (fun n => Ω.gap (X n) (Y n)) 𝓤ₙ (𝓝 0)

variable {Ω} {ρ ρ' : ℕ → ℝ} {X X' Y Y' Z : Ω.Seq ι}

namespace IsNegligibleSequence

theorem of_mul (h : Ω.IsNegligibleSequence ρ) (j : ℕ) (l : ∀ᶠ n in 𝓤ₙ, ρ' n ≤ Ω.M n ^ j * ρ n) : Ω.IsNegligibleSequence ρ' := fun k => by
  filter_upwards [h (k + j), l] with n h l
  have := Ω.M_pos n
  grw [l, ← h, pow_add, mul_assoc]

theorem of_le (h : Ω.IsNegligibleSequence ρ) (l : ∀ n, ρ' n ≤ ρ n) : Ω.IsNegligibleSequence ρ' := h.of_mul 0 (.of_forall (by simpa using l))

theorem small (h : Ω.IsNegligibleSequence ρ) (k : ℕ) (p : 0 < ε) : ∀ᶠ n in 𝓤ₙ, Ω.M n ^ k * ρ n ≤ ε := by
  filter_upwards [h (k + 1), Ω.tendsto_M.eventually_ge_atTop (1 / ε)] with n h l
  rw [div_le_iff₀ p] at l
  exact le_of_mul_le_mul_left (by rw [← mul_assoc, ← pow_succ']; linarith) (Ω.M_pos n)

theorem le_D (h : Ω.IsNegligibleSequence ρ) (p : 0 < ε) : ∀ᶠ n in 𝓤ₙ, ρ n ≤ ε * Ω.D n := by
  filter_upwards [h.small 1 p] with n h
  have : 1 ≤ Ω.M n * Ω.D n := (Ω.one_le_s n).trans ((div_le_iff₀ (Ω.D_pos n)).1 (Ω.P n).le_M)
  exact le_of_mul_le_mul_left (by nlinarith) (Ω.M_pos n)

theorem add (h : Ω.IsNegligibleSequence ρ) (h' : Ω.IsNegligibleSequence ρ') : Ω.IsNegligibleSequence fun n => ρ n + ρ' n := fun k => by
  filter_upwards [h.small k one_half_pos, h'.small k one_half_pos] with n h h'; linarith

theorem of_slow {k : ℕ → ℕ} (t : Tendsto k 𝓤ₙ atTop) (h : ∀ᶠ n in 𝓤ₙ, Ω.M n ^ k n * ρ n ≤ 1) : Ω.IsNegligibleSequence ρ := fun j => by
  filter_upwards [h, t.eventually_ge_atTop j] with n h l
  have := pow_le_pow_right₀ (Ω.one_le_M n) l
  obtain p | p := le_total (ρ n) 0 <;> nlinarith [pow_pos (Ω.M_pos n) j]

end IsNegligibleSequence

namespace Near

theorem near_of_excess_le (h : Ω.Near X Y) {X' Y' : Ω.Seq κ} (C : ℝ) (l : ∀ n, exc (X' n) (Y' n) ≤ C * exc (X n) (Y n)) : Ω.Near X' Y' :=
  squeeze_zero (fun _ => Ω.gap_nonneg ..) (fun n => (div_le_div_of_nonneg_right (l n) (Ω.u_pos n).le).trans (mul_div_assoc ..).le)
    (by simpa [gap] using Tendsto.const_mul C h)

theorem of_add (h : Ω.Near X Y) (h' : Ω.Near X' Y') {Z Z' : Ω.Seq κ} (l : ∀ n, exc (Z n) (Z' n) ≤ exc (X n) (Y n) + exc (X' n) (Y' n)) :
    Ω.Near Z Z' :=
  squeeze_zero (fun _ => Ω.gap_nonneg ..) (fun n => (div_le_div_of_nonneg_right (l n) (Ω.u_pos n).le).trans (add_div ..).le)
    (by simpa [gap] using Tendsto.add h h')

theorem of_eventually (l : ∀ᶠ n in 𝓤ₙ, X n ≤ Y n) : Ω.Near X Y := tendsto_const_nhds.congr' (l.mono fun n l => by simp [gap, excess_eq_zero₂.2 l])
theorem of_le (l : ∀ n, X n ≤ Y n) : Ω.Near X Y := of_eventually (.of_forall l)
theorem refl (X : Ω.Seq ι) : Ω.Near X X := of_le fun _ => le_rfl
theorem trans (h : Ω.Near X Y) (h' : Ω.Near Y Z) : Ω.Near X Z := h.of_add h' fun _ => excess_triangle₄ ..
theorem mono (h : Ω.Near X Y) (l : ∀ n, X' n ≤ X n) (l' : ∀ n, Y n ≤ Y' n) : Ω.Near X' Y' := (of_le l).trans (h.trans (of_le l'))
theorem sup (h : Ω.Near X Y) (h' : Ω.Near X' Y') : Ω.Near (fun n => X n ⊔ X' n) fun n => Y n ⊔ Y' n := h.of_add h' fun _ => excess_sup_sup ..
theorem inf (h : Ω.Near X Y) (h' : Ω.Near X' Y') : Ω.Near (fun n => X n ⊓ X' n) fun n => Y n ⊓ Y' n := h.of_add h' fun _ => excess_inf_inf ..
theorem comap (h : Ω.Near X Y) (f : Mat κ ι) : Ω.Near (fun n => (X n).comap f) fun n => (Y n).comap f := h.near_of_excess_le 1 (by simp [excess_comap_le₄])
theorem pow {X Y : Ω.Seq Unit} (h : Ω.Near X Y) (ι : Type) [Finite ι] : Ω.Near (fun n => (X n).pow ι) fun n => (Y n).pow ι :=
  h.near_of_excess_le (Nat.card ι) (by simp)
protected theorem perm (h : Ω.Near X Y) (g : ℕ → Equiv.Perm Site) : Ω.Near (fun n => perm (g n) (X n)) fun n => perm (g n) (Y n) :=
  h.near_of_excess_le 1 (by simp)

theorem pi {X Y : α → Ω.Seq ι} (h : ∀ a, Ω.Near (X a) (Y a)) : Ω.Near (fun n => Lin.Sub.pi (X · n)) fun n => Lin.Sub.pi (Y · n) := by
  have := Fintype.ofFinite α
  simpa [Near, gap, Finset.sum_div] using tendsto_finsetSum Finset.univ fun a _ => h a

theorem tendsto {r : ℝ} (t : Tendsto (fun n => Ω.gap (X n) (Y n)) 𝓤ₙ (𝓝 r)) (a : Ω.Near X X') (a' : Ω.Near X' X) (b : Ω.Near Y Y')
    (b' : Ω.Near Y' Y) : Tendsto (fun n => Ω.gap (X' n) (Y' n)) 𝓤ₙ (𝓝 r) := by
  have key {n} (X X' Y' Y : (Ω.L n).Sub ι) : Ω.gap X Y ≤ Ω.gap X X' + Ω.gap X' Y' + Ω.gap Y' Y := by
    simp only [gap, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [excess_triangle₄ X X' Y, excess_triangle₄ X' Y' Y]) (Ω.u_pos n).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (t.sub a).sub b') (by simpa using (t.add a').add b) (fun n => ?_) fun n => ?_
  · dsimp only; linarith [key (X n) (X' n) (Y' n) (Y n)]
  · dsimp only; linarith [key (X' n) (X n) (Y n) (Y' n)]

end Near
end Tower
end GaussianFoundations.RiemannRochFamily
