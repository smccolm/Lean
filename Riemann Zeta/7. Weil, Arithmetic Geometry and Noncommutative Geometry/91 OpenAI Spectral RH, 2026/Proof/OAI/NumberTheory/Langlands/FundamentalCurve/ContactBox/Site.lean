-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Light
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Pressure
public import OAI.NumberTheory.Langlands.GoodContact
import OAI.NumberTheory.Langlands.Profile.Fee

/-! Cost site for box constructions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Langlands

open Set Function _root_.MeasureTheory Filter Langlands.TimeGroup _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]

/-- A place with its cost measures on the ambient time group. -/
structure Site (K : Type) [Group K] [TopologicalSpace K] [MeasurableSpace K] where
  /-- Field of `Site` with type `ClosedSubgroup (TimeGroup K)`. See `FundamentalCurve.ContactBox.Outlet.cut`, `FundamentalCurve.ContactBox.Lab.ker_congr`. -/
  D : ClosedSubgroup (TimeGroup K)
  /-- Field of `Site` with type `Measure (TimeGroup K)`. See `FundamentalCurve.ContactBox.Site.vol_int`, `FundamentalCurve.ContactBox.Site.toll`. -/
  vol : Measure (TimeGroup K)
  /-- Field of `Site` with type `Measure (TimeGroup K)`. See `FundamentalCurve.ContactBox.Site.lam_int`, `FundamentalCurve.ContactBox.Site.depth`. -/
  lam : Measure (TimeGroup K)
  /-- Field of `Site` with type `ℝ`. See `FundamentalCurve.ContactBox.Site.Covers`. -/
  period : ℝ
  period_nonneg : 0 ≤ period
  local_vol : IsFiniteMeasureOnCompacts vol
  ae_vol : ∀ᵐ z ∂vol, z ∈ D
  good : GoodContact D lam

variable (S : Site K)

namespace Site
attribute [instance] local_vol

/-- In site, `toll` denotes `∫ z, F z ∂S.vol`. See `FundamentalCurve.ContactBox.Site.cost_ne`, `FundamentalCurve.ContactBox.Site.toll_add`. -/
def toll (F : Light K) := ∫ z, F z ∂S.vol

/-- In site, `depth` denotes `∫ z, F z ∂S.lam`. See `FundamentalCurve.ContactBox.Site.cost_diag`, `FundamentalCurve.ContactBox.Site.depth_add`. -/
def depth (F : Light K) := ∫ z, F z ∂S.lam

open Classical in
/-- In site, `measure` denotes `if i = j then S.lam else S.vol`. See `FundamentalCurve.ContactBox.Site.measure_int`, `FundamentalCurve.ContactBox.Site.cost`. -/
def measure {I : Type} (i j : I) := if i = j then S.lam else S.vol

/-- In site, `cost` denotes `∫ z, F z ∂S.measure i j`. See `FundamentalCurve.ContactBox.Site.cost_ne`, `FundamentalCurve.ContactBox.Site.cost_add`. -/
def cost {I : Type} (i j : I) (F : Light K) := ∫ z, F z ∂S.measure i j

/-- Comparison on D. -/
def On (F G : Light K) := ∀ z ∈ S.D, F z ≤ G z

variable {I : Type} {i j : I}

lemma on_of_le {F G : Light K} (h : F ≤ G) : S.On F G := fun _ _ => h _

@[simp] lemma cost_diag (i : I) (F : Light K) : S.cost i i F = S.depth F := by
  simp [cost,measure,depth]

lemma cost_ne (h : i ≠ j) (F : Light K) : S.cost i j F = S.toll F := by
  simp [cost,measure,toll,h]

lemma depth_nonneg (F : Light K) : 0 ≤ S.depth F := integral_nonneg F.nonneg

@[simp] lemma toll_zero : S.toll 0 = 0 := integral_zero _ _

variable [BorelSpace K] {F G : Light K}

omit [BorelSpace K] in
lemma vol_int (F : Light K) : Integrable F S.vol :=
  F.pr.isSignal.integrable

lemma lam_int (h : F.Away) : Integrable F S.lam :=
  S.good.finite.integrable F.continuous F.compact h

omit [BorelSpace K] in
lemma toll_add (F G : Light K) : S.toll (F+G) = S.toll F + S.toll G :=
  integral_add (S.vol_int F) (S.vol_int G)

lemma depth_add (hf : F.Away) (hg : G.Away) :
    S.depth (F+G) = S.depth F + S.depth G :=
  integral_add (S.lam_int hf) (S.lam_int hg)

lemma measure_int (h : i = j → F.Away) : Integrable F (S.measure i j) := by
  unfold measure; split
  · exact S.lam_int (h ‹_›)
  · exact S.vol_int _

lemma cost_add (hf : i = j → F.Away) (hg : i = j → G.Away) :
    S.cost i j (F+G) = S.cost i j F + S.cost i j G :=
  integral_add (S.measure_int hf) (S.measure_int hg)

lemma depth_mono [SecondCountableTopology K] (hf : F.Away) (hg : G.Away)
    (h : S.On F G) : S.depth F ≤ S.depth G :=
  integral_mono_ae (S.lam_int hf) (S.lam_int hg) <| S.good.ae_mem.mono h

lemma depth_back [IsTopologicalGroup K] (hf : F.Away) :
    S.depth F.back = S.depth F := by
  unfold depth
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg F.back.nonneg) (integral_nonneg F.nonneg)).mp
  have e (z) : F.back z = scale z⁻¹ * F z⁻¹ := F.back_apply z
  rw [← Profile.fee_eq _ (S.lam_int hf.back), ← Profile.fee_eq _ (S.lam_int hf),
    Profile.fee,Profile.fee]
  simp_rw [e]
  have m : Measurable (fun z => ENNReal.ofReal (scale z * F z)) := by fun_prop
  rw [← lintegral_map m measurable_inv, S.good.inv,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) m]
  congr 1
  ext1 z
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (scale_pos z).le),
    inv_mul_cancel_left₀ (scale_pos z).ne']

end Site

/-- Width guarantees on a slit extension. `s` is the passive width, `t` the active one. -/
def Site.Covers (s t : ℝ) (F : Light K) : Prop :=
  ∃ u L q C : ℝ, Contact.SpanSafe S.period L q C ∧
    ∀ a, 0 < F a → a.1.toAdd ∈ Icc u (u+L) ∧ C * F a + t/(q * scale a) ≤ s

lemma Site.Covers.smaller {s t} {F G : Light K}
    {S : Site K} (h : S.Covers s t G) (le : F ≤ G) : S.Covers s t F := by
  obtain ⟨u,L,q,C,hs,b⟩ := h
  refine ⟨u,L,q,C,hs, fun a ha => ?_⟩
  obtain ⟨hm,hb⟩ := b a (ha.trans_le (le _))
  exact ⟨hm,(add_le_add (mul_le_mul_of_nonneg_left (le a) hs.pos.le) le_rfl).trans hb⟩

lemma Site.eventually_covers (t) (F : Light K) : ∀ᶠ s in atTop, S.Covers s t F := by
  obtain ⟨a,ha⟩ := (F.compact.image continuous_fst.toAdd).bddBelow
  obtain ⟨b,hb⟩ := (F.compact.image continuous_fst.toAdd).bddAbove
  obtain ⟨C,h⟩ := Contact.exists_spanSafe S.period_nonneg (b-a)
    (q := 2⁻¹) (by norm_num) (by norm_num)
  have hc : Continuous (fun z => C * F z + t/(2⁻¹ * scale z)) :=
    (continuous_const.mul F.continuous).add
      (continuous_const.div (by fun_prop) (fun z => mul_ne_zero (by norm_num) (scale_pos z).ne'))
  obtain ⟨B,hB⟩ := (F.compact.image hc).bddAbove
  filter_upwards [eventually_ge_atTop B] with s hs
  refine ⟨a,b-a,_,C,h, fun z hz => ?_⟩
  have hz' : z ∈ tsupport F := subset_closure hz.ne'
  rw [add_sub_cancel]
  exact ⟨⟨ha ⟨_,hz',rfl⟩,hb ⟨_,hz',rfl⟩⟩,(hB ⟨_,hz',rfl⟩).trans hs⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
