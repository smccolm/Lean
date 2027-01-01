-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Release
public import OAI.NumberTheory.Langlands.FundamentalCurve.GapAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Paid

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle



variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]

section
variable {S : Type} [Fintype S]

/-- Axis chart with sector slopes. No assumptions. -/
structure Placard (X : S → C) (ι : Type) [Fintype ι] where
  /-- Field of `Placard` with type `Chart (Sb (bipro X)) ι`. See `FundamentalCurve.Entangle.Placard.thumb_g`, `FundamentalCurve.Entangle.Placard.thumb_r`. -/
  chart : Chart (Sb (bipro X)) ι
  /-- Field of `Placard` with type `Form (Test ι)`. See `FundamentalCurve.Entangle.Placard.thumb_base_e`, `FundamentalCurve.Mirror.Lift.packet`. -/
  e : Form (Test ι)
  /-- Field of `Placard` with type `S → Test ι →ₗ[ℝ] ℝ`. See `FundamentalCurve.Entangle.Placard.cov_apply`, `FundamentalCurve.Entangle.Placard.thumb_e_same`. -/
  slope : S → Test ι →ₗ[ℝ] ℝ

namespace Placard
variable {X : S → C} {ι : Type} [Fintype ι] (P : Placard X ι)

/-- In raw, `cov` denotes `∑ s, len C (X s) • Form.square (P.slope s)`. See `FundamentalCurve.Entangle.Placard.cov_apply`, `FundamentalCurve.Mirror.Lift.delta`. -/
def cov : Form (Test ι) :=
  ∑ s, len C (X s) • Form.square (P.slope s)

lemma cov_apply (x y) : P.cov x y = ∑ s, len C (X s) * (P.slope s x * P.slope s y) := by
  simp [cov,Form.sum_app]

/-- Conditions for raw with fields including `closed`, `ax`. See `FundamentalCurve.Entangle.Placard.thumb_legal`, `FundamentalCurve.Entangle.Placard.thumb_e_same`. -/
structure Regular (κ : Fin 2 → ℝ) : Prop where
  closed : P.chart.Closed
  ax : AX P.chart κ P.e
  sectors : P.chart.Sectors P.slope
  semi : P.chart.Semi P.slope
  e_eq : P.e = P.cov - cross κ P.cov

end Placard
end

variable (C) in
/-- Input geometry plus calibrated wiring and matching. -/
structure RawBase where
  /-- Field of `RawBase` with type `Type`. See `FundamentalCurve.Entangle.RawBase.amp_sq`, `FundamentalCurve.Entangle.RawBase.Raw.pay`. -/
  S : Type
  /-- Field of `RawBase` with type `Type`. See `FundamentalCurve.Entangle.RawBase.Raw.pay`, `FundamentalCurve.Entangle.RawBase.Raw.sees`. -/
  ι : Type
  /-- Field of `RawBase` with type `Type`. See `FundamentalCurve.Entangle.RawBase.amp_sq`, `FundamentalCurve.Entangle.RawBase.Raw.pay`. -/
  I : Type
  [fS : Fintype S]
  [fι : Fintype ι]
  [fI : Fintype I]
  [dec : DecidableEq I]
  /-- Field of `RawBase` with type `S → C`. See `FundamentalCurve.Entangle.RawBase.Raw.pay`, `FundamentalCurve.Entangle.RawBase.Raw.sees`. -/
  X : S → C
  /-- Field of `RawBase` with type `Placard X ι`. See `FundamentalCurve.Entangle.RawBase.Raw.pay`, `FundamentalCurve.Entangle.RawBase.Raw.sees`. -/
  P : Placard X ι
  /-- Field of `RawBase` with type `Wire I ι`. See `FundamentalCurve.Entangle.RawBase.Tickets.hull`, `FundamentalCurve.Entangle.RawBase.portTrace_eq`. -/
  wire : Wire I ι
  /-- Field of `RawBase` with type `Gap.Match I S`. See `FundamentalCurve.Entangle.RawBase.amp_sq`, `FundamentalCurve.Entangle.RawBase.Raw.pay`. -/
  M : Gap.Match I S

namespace RawBase

attribute [instance] RawBase.fS RawBase.fι RawBase.fI RawBase.dec

variable (R : RawBase C)

/-- In raw, `mass` denotes `len C (bipro R.X)`. See `FundamentalCurve.Entangle.RawBase.Raw.pay`, `FundamentalCurve.Entangle.RawBase.Crew.state_g`. -/
def mass : ℝ := len C (bipro R.X)

/-- In raw, `cash` denotes `∑ d, R.M.paid s (u d) (v d) (fun i => z (d,0,i)) (fun i => z (d,1,i))`. See `FundamentalCurve.Entangle.RawBase.cash_pad`. -/
def cash (s : R.S) (u v : Fin 2 → R.I → ℝ) (z : Port R.I → ℝ) : ℝ :=
  ∑ d, R.M.paid s (u d) (v d) (fun i => z (d,0,i)) (fun i => z (d,1,i))

/-- Conditions for raw with fields `A`, `B`. See `FundamentalCurve.Entangle.RawBase.Tickets.hull`, `FundamentalCurve.Entangle.RawBase.Calibrated.diag`. -/
structure Calibrated (ε : ℝ) : Prop where
  A s : 0 < len C (R.X s) → ∃ u v : Fin 2 → R.I → ℝ,
    (∀ d i, i ∈ R.M.A → |u d i| ≤ ε) ∧
    (∀ d i, i ∈ R.M.A → |v d i - (if d = 0 then 1 else -1)| ≤ ε) ∧
    ∀ z, R.P.slope s (probe 0 (R.wire 0 *ᵥ z)) = R.cash s u v z
  B s : 0 < len C (R.X s) → ∀ z, R.P.slope s (probe 1 (R.wire 1 *ᵥ z)) =
    R.cash s 0 (fun d _ => if d = 0 then 1 else -1) z

/-- Conditions for raw with fields `regular`, `pos`. See `FundamentalCurve.Entangle.RawBase.Raw.pay`, `FundamentalCurve.Entangle.RawBase.Raw.mono`. -/
structure Raw (κ : Fin 2 → ℝ) (K : ℝ) (n : ℕ) (ε : ℝ) : Prop where
  regular : R.P.Regular κ
  pos : 0 < R.mass
  cal : R.Calibrated ε
  test : ∃ (m : ℕ) (D : FlagChain (Sb (bipro R.X)) m) (s : Fin m → ℝ),
    Antitone s ∧ R.M.Efficient (D.score s) n K ∧ (∀ i, R.P.chart.reg (D.cut i)) ∧
    -ε * √R.M.r * R.mass ≤ D.readout (R.P.chart.d (rawTrace R.wire)) s

variable {R}
lemma Calibrated.diag {ε : ℝ} (h : R.Calibrated ε) s (hs : 0 < len C (R.X s))
    (z : PortHalf R.I → ℝ) : R.P.slope s (probe 1 (R.wire 1 *ᵥ diagVec z)) = 0 := by
  rw [h.B s hs,cash,Fin.sum_univ_two]
  simp [Gap.Match.paid,diagVec_apply]

lemma Raw.mono {κ : Fin 2 → ℝ} {K : ℝ} {n : ℕ} {ε ε' : ℝ}
    (h : R.Raw κ K n ε) (le : ε ≤ ε') : R.Raw κ K n ε' where
  regular := h.regular
  pos := h.pos
  cal := ⟨by
    intro s hs
    obtain ⟨u,v,h1,h2,h3⟩ := h.cal.A s hs
    exact ⟨u,v,fun _ _ hi => (h1 _ _ hi).trans le,fun _ _ hi => (h2 _ _ hi).trans le,h3⟩,h.cal.B⟩
  test := by
    obtain ⟨m,D,s,h1,h2,h3,h4⟩ := h.test
    refine ⟨m,D,s,h1,h2,h3,le_trans ?_ h4⟩
    have := h.pos
    gcongr

variable (R)

/-- Data for raw with fields including `Ω`, `fin`. See `FundamentalCurve.Entangle.RawBase.Batch.midpoint_mean`, `FundamentalCurve.Entangle.RawBase.Batch.midpoint_state`. -/
structure Batch (j : Type) where
  /-- Field of `Batch` with type `Type`. See `FundamentalCurve.Entangle.RawBase.Batch.midpoint_mean`, `FundamentalCurve.Entangle.RawBase.Batch.map`. -/
  Ω : Type
  [fin : Fintype Ω]
  [ne : Nonempty Ω]
  /-- Field of `Batch` with type `Ω → ℕ`. See `FundamentalCurve.Entangle.RawBase.Batch.slot`, `FundamentalCurve.Entangle.RawBase.Batch.state`. -/
  m : Ω → ℕ
  /-- Field of `Batch` with type `∀ ω, FlagChain (Sb (bipro R.X)) (m ω)`. See `FundamentalCurve.Entangle.RawBase.Batch.slot`, `FundamentalCurve.Entangle.RawBase.Batch.state`. -/
  G : ∀ ω, FlagChain (Sb (bipro R.X)) (m ω)
  good : ∀ ω, R.P.chart.Good (G ω)
  /-- Field of `Batch` with type `Ω → Adapter R.I j`. See `FundamentalCurve.Entangle.RawBase.Batch.map`, `FundamentalCurve.Entangle.RawBase.Batch.slot`. -/
  adapter : Ω → Adapter R.I j

attribute [instance] Batch.fin Batch.ne

namespace Batch
variable {R} {j : Type} (b : R.Batch j)

/-- In raw, `map` denotes `(b.adapter ω).map R.wire a`. See `FundamentalCurve.Entangle.RawBase.Batch.state`, `FundamentalCurve.Entangle.RawBase.Batch.Centered`. -/
def map (ω : b.Ω) (a : Fin 2) : Matrix R.ι j ℝ :=
  (b.adapter ω).map R.wire a

variable [Fintype j]

/-- In raw, `state` denotes `R.mass⁻¹ • 𝔼 ω, via (b.map ω) (R.P.chart.state κ R.P.e (b.G ω))`. See `FundamentalCurve.Entangle.RawBase.Batch.midpoint_state`, `FundamentalCurve.Entangle.RawBase.Crew.batch_state`. -/
def state (κ : Fin 2 → ℝ) : State (Test j) :=
  R.mass⁻¹ • 𝔼 ω, via (b.map ω) (R.P.chart.state κ R.P.e (b.G ω))

/-- In raw, `Centered` denotes `∀ x : j → ℝ, (𝔼 ω, R.P.chart.deg ⊤ (probe 0 (b.map ω 0 *ᵥ x))) = 0`. See `FundamentalCurve.Entangle.RawBase.Batch.midpoint_centered`, `FundamentalCurve.Entangle.RawBase.Crew.batch_centered`. -/
def Centered : Prop :=
  ∀ x : j → ℝ, (𝔼 ω, R.P.chart.deg ⊤ (probe 0 (b.map ω 0 *ᵥ x))) = 0

end Batch

/-- In raw, `results` denotes `{s | ∃ b : R.Batch j, b.Centered ∧ (∀ ω, (b.adapter ω).B ∈ B) ∧ b.state κ = s}`. See `FundamentalCurve.Entangle.RawBase.Tickets.hull`, `FundamentalCurve.Entangle.RawBase.convex_results`. -/
def results (κ : Fin 2 → ℝ) {j : Type} [Fintype j] (B : Set (Matrix (PortHalf R.I) j ℝ)) :
    Set (State (Test j)) :=
  {s | ∃ b : R.Batch j, b.Centered ∧ (∀ ω, (b.adapter ω).B ∈ B) ∧ b.state κ = s}

end RawBase

/-- Conditions for raw with fields `raw`. See `FundamentalCurve.Entangle.muster`, `FundamentalCurve.Entangle.release_hall`. -/
class EntangleAPI : Prop where
  raw {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
      {κ : Fin 2 → ℝ} (hκ : κ 1 = 1) {K : ℝ} (hK : 1 ≤ K)
      {I : Type} (u : Ultrafilter I) {n : I → ℕ} {R : I → RawBase C}
      (hn : Tendsto n ↑u atTop)
      (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (↑u : Filter I), (R i).Raw κ K (n i) ε)
      (m : ℕ) {a : ℝ} (ha : 0 ≤ a)
      {B : ∀ i, Set (Matrix (PortHalf (R i).I) (Fin m) ℝ)} (hB : ∀ i, Dense (B i)) :
      ∃ s ∈ attained ↑u (fun i => (R i).results κ (B i)),
        Legal (tests _) s ∧ Correct κ s ∧ Released a s

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
