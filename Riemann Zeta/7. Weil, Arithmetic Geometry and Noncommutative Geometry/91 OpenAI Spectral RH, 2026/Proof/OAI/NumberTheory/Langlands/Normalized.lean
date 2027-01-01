-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Probability-normalized laws and distances

For objects of nonzero rank we sometimes use statistics divided through
by total rank (or its square root, for quadratic distance).

Definitions file.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- In normalized, `nrk` denotes `rk x / rk (⊤ : L)`. See `RankHom.nrk_apply`, `Score.nlaw_real_Ici`. -/
def nrk (x : L) : ℝ := rk x / rk (⊤ : L)
/-- In normalized, `nrdist` denotes `rdist x y / rk (⊤ : L)`. See `RankHom.nrdist_apply`. -/
def nrdist (x y : L) : ℝ := rdist x y / rk (⊤ : L)

namespace Score

open MeasureTheory

variable (F G : Score L)

/-- In normalized, `nlaw` denotes `ENNReal.ofReal ((rk (⊤ : L))⁻¹) • F.law`. See `Score.nlaw_real`, `Score.nlaw_direct`. -/
def nlaw : Measure ℝ := ENNReal.ofReal ((rk (⊤ : L))⁻¹) • F.law
/-- In normalized, `npairLaw` denotes `ENNReal.ofReal ((rk (⊤ : L))⁻¹) • F.pairLaw G`. See `Score.npairLaw_real`, `Score.nd1_eq_integral`. -/
def npairLaw : Measure (ℝ × ℝ) := ENNReal.ofReal ((rk (⊤ : L))⁻¹) • F.pairLaw G

/-- In normalized, `nmean` denotes `F.mean / rk (⊤ : L)`. See `Score.sum_support`, `Score.nmean_direct`. -/
def nmean : ℝ := F.mean / rk (⊤ : L)
/-- In normalized, `npair` denotes `F.pair G / rk (⊤ : L)`. See `Score.nd2_sq`, `Score.npair_comm`. -/
def npair : ℝ := F.pair G / rk (⊤ : L)
/-- In normalized, `nd1` denotes `F.d1 G / rk (⊤ : L)`. See `Score.nd1_direct`, `Score.rk_mul_nd1`. -/
def nd1 : ℝ := F.d1 G / rk (⊤ : L)
/-- In normalized, `nd2` denotes `F.d2 G / √(rk (⊤ : L))`. See `Score.nd2_sq`, `Score.nd2_comm`. -/
def nd2 : ℝ := F.d2 G / √(rk (⊤ : L))

end OAI.NumberTheory.Langlands.Score
