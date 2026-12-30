-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.HigherPrimePowers
import GaussianModel.Foundations.Hecke.Residues

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter

/-- Conditions for poles with fields `summable`, `residues`. See `HeckeCharacters₂.Poles.sum`. -/
structure Poles (a : ℕ → ℂ) (r : ℂ → ℂ) : Prop where
  summable (s : ℂ) : 1 < s.re → LSeriesSummable (primed a) s
  residues : Residues (LSeries (primed a)) r

variable {a b : ℕ → ℂ} {r r' : ℂ → ℂ}

theorem residues_of_summable (h : ∀ s : ℂ, 1 / 2 < s.re → LSeriesSummable a s) : Residues (LSeries a) fun _ => 0 :=
  .of_analytic fun s l => LSeries_analyticOnNhd a s
    ((LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1 / 2) fun y => h y).trans_lt (EReal.coe_lt_coe l))

theorem Residues.sum {ι : Type*} {F r : ι → ℂ → ℂ} (h : ∀ i, Residues (F i) (r i)) (T : Finset ι) :
    Residues (fun s => ∑ i ∈ T, F i s) fun s => ∑ i ∈ T, r i s := by
  induction T using Finset.cons_induction with
  | empty => exact .of_analytic fun _ _ => analyticAt_const (v := 0)
  | cons i T _ ih => simpa only [Finset.sum_cons] using (h i).add ih

namespace Poles

theorem sum {ι : Type*} {a : ι → ℕ → ℂ} {r : ι → ℂ → ℂ} (h : ∀ i, Poles (a i) (r i)) (T : Finset ι) :
    Poles (fun p => ∑ i ∈ T, a i p) fun s => ∑ i ∈ T, r i s := by
  have : primed (fun p => ∑ i ∈ T, a i p) = ∑ i ∈ T, primed (a i) := by ext; simp [primed, Finset.mul_sum]
  constructor <;> rw [this]
  · exact fun s l => .sum fun i _ => (h i).1 s l
  exact (Residues.sum (fun i => (h i).2) T).congr (fun s l => (LSeries_sum fun i _ => (h i).1 s l).symm) fun _ _ => rfl

theorem const_mul (h : Poles a r) (c : ℂ) : Poles (fun p => c * a p) fun s => c * r s := by
  have : primed (fun p => c * a p) = c • primed a := by ext; simp [primed, mul_left_comm]
  constructor <;> rw [this]
  exacts [fun s l => (h.1 s l).smul c, (h.2.const_mul c).congr (by simp) fun _ _ => rfl]

theorem congr (h : Poles a r) (e : ∀ᶠ p : ℕ in atTop, p.Prime → a p = b p) : Poles b r := by
  have k (s) : LSeriesSummable (primed b - primed a) s := LSeriesSummable_zero.congr' s (e.mono fun p k => by
    by_cases q : p.Prime <;> simp [primed, q, k])
  exact ⟨fun s l => by simpa using (h.1 s l).add (k s), (h.2.add (residues_of_summable fun s _ => k s)).congr
    (fun s l => by simp [← LSeries_add (h.1 s l) (k s)]) (by simp)⟩

theorem unique (h : Poles a r) (k : Poles b r') (e : ∀ᶠ p : ℕ in atTop, p.Prime → a p = b p) {s : ℂ} (l : 1 / 2 < s.re) : r s = r' s :=
  (h.congr e).2.unique k.2 l

end Poles
end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations.Statement.Hecke
open NumberField Complex HeckeCharacters₂
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {m : ℕ} {τ : ℝ} {E : ℂ → ℂ} {s : ℂ}

theorem IsPoleClearedLFunction.order_ne_top (h : ψ.IsPoleClearedLFunction m τ E) (s) : analyticOrderAt E s ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (fun s _ => h.mild.1.analyticAt s) isPreconnected_univ trivial trivial
    (by simp [(h.mild.1.analyticAt 1).analyticOrderAt_eq_zero.2 h.at_one])

theorem IsPoleClearedLFunction.order_eq_zero (h : ψ.IsPoleClearedLFunction m τ E) : analyticOrderNatAt E s = 0 ↔ E s ≠ 0 := by
  simp [analyticOrderNatAt, h.order_ne_top, (h.mild.1.analyticAt s).analyticOrderAt_eq_zero]

theorem IsPoleClearedLFunction.poles (h : ψ.IsPoleClearedLFunction m τ E) : Poles ψ.coeff fun s => (if ψ.IsPower (s - 1) then 1 else 0) - analyticOrderNatAt E s := by
  refine ⟨ψ.summable_primed, ((((Residues.pole (τ * I + 1)).const_mul m).sub (.logDeriv h.mild.1 h.order_ne_top)).sub
    (residues_of_summable ψ.summable_rest)).congr (fun s l => ?_) fun s _ => ?_⟩
  · rw [h.logDeriv_eq l, LSeries_sub (ψ.summable_mangoldt l) (ψ.summable_primed s l)]; ring
  obtain e | e := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le <;> simp [h.isPower_iff, e, sub_eq_iff_eq_add]

variable (ψ)

/-- `Classical.epsilon (Poles ψ.coeff)`, as used in `Statement.Hecke.residue_im`, `Statement.Hecke.riemannHypothesis_of_residue_eq_zero`. -/
def residue : ℂ → ℂ := Classical.epsilon (Poles ψ.coeff)

theorem poles : Poles ψ.coeff ψ.residue :=
  have ⟨_, _, _, h⟩ := ψ.exists_E
  Classical.epsilon_spec ⟨_, h.poles⟩

theorem res_eq (l : 1 ≤ s.re) : ψ.residue s = if ψ.IsPower (s - 1) then 1 else 0 := by
  obtain ⟨_, _, _, h⟩ := ψ.exists_E
  rw [ψ.poles.2.unique h.poles.2 (by linarith), h.order_eq_zero.2 (h.ne_zero l)]; simp

variable {ψ} in
theorem IsPoleClearedLFunction.res_eq_zero (h : ψ.IsPoleClearedLFunction m τ E) (l : 1 / 2 < s.re) (u : s.re < 1) : ψ.residue s = 0 ↔ E s ≠ 0 := by
  rw [ψ.poles.2.unique h.poles.2 l, ite_eq_right fun p => u.ne (sub_eq_zero.1 p.re), ← h.order_eq_zero]; simp

theorem residue_im (l : 1 / 2 < s.re) : (ψ.residue s).im = 0 := by
  obtain ⟨_, _, _, h⟩ := ψ.exists_E
  rw [ψ.poles.2.unique h.poles.2 l]; split_ifs <;> simp

theorem riemannHypothesis_of_residue_eq_zero (z : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → ψ.residue s = 0) : ψ.RiemannHypothesisForCharacter :=
  have ⟨_, _, _, h⟩ := ψ.exists_E
  h.riemannHypothesis_iff_ne_zero.2 fun s l => (le_or_gt 1 s.re).elim h.ne_zero fun u => (h.res_eq_zero l u).1 (z s l u)

end GaussianFoundations.Statement.Hecke
