-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.CodesAnyClasses
import GaussianModel.Foundations.Hecke.Main

noncomputable section
namespace GaussianFoundations
open Filter Ideles
variable {Z : Flow}

/-- Construction for hypothesis comparison in terms of `Flow`, `Ideles.DegOne`. -/
def AnyPrimes.ofField {K : Type} [Field K] [NumberField K] {P : Set (DegOne K)} (most : P ∈ cofinite) (cls : DegOne K → Z)
    (pos : ∀ p : P, Z.pos (cls p) = Real.log (pnorm p.1.1)) : AnyPrimes Z where
  P := P
  cls p := cls p
  pos_pos p := pos p ▸ Real.log_pos (mod_cast p.1.2.one_lt)
  mertens := by
    classical
    refine ⟨1 / 2, by simp, Eventually.frequently ?_⟩
    filter_upwards [PrimeFacts.mertens (K := K) (1 / 4) (by simp), (mem_cofinite.1 most).eventually_all.2 fun p _ =>
      eventually_ge_atTop (Real.log (pnorm p.1))] with t h far
    have fin : {p : DegOne K | Real.log (pnorm p.1) ∈ Set.Ioc t (t + 1)}.Finite := (finite_log_le K (t + 1)).subset fun _ m => m.2
    refine ⟨fin.toFinset.subtype (· ∈ P), fun p m => ?_, ?_⟩
    · have m := fin.mem_toFinset.1 (Finset.mem_subtype.1 m)
      rw [pos, abs_le]; constructor <;> linarith [m.1, m.2]
    have h := (abs_le.1 (h (t + 1) (by simp))).1
    rw [primeMass, finsum_mem_eq_finite_toFinset_sum _ fin,
      ← Finset.sum_subtype_of_mem (p := (· ∈ P)) _ fun p m => by_contra fun n => (far p n).not_gt (fin.mem_toFinset.1 m).1] at h
    simp only [Flow.exp, pos, fun p : DegOne K => Real.exp_log (Nat.cast_pos.2 p.2.pos)]; linarith

variable {L : Lin} [World L] {ι : Type} [Finite ι] {S : Set Site}

theorem exists_on_cheaper {A X : L.Sub ι} (o : On S A) (b : Bdl X) {a : ℝ} (p : 0 ≤ a) :
    ∃ Y, On S Y ∧ Bdl Y ∧ ht Y + a * dist Y A ≤ ht X + a * dist X A := by
  let H : HarderNarasimhanLattice (Bdl (L := L)).Mem rk fun X => -(ht X + a * dist X A) := .ofRank (fun {X Y} x y => ⟨Bdl.sup x y, Bdl.inf x y, by
    have : dist (X ⊔ Y) A + dist (X ⊓ Y) A ≤ dist X A + dist Y A := by
      have e (X : L.Sub ι) : dist X A = 2 * rk (X ⊔ A) - rk X - rk A := by linarith [rk_sup_add_inf X A, dist_eq_rk X A]
      simp only [e]
      linarith [rk_sup_add_inf X Y, sup_sup_distrib_right X Y A ▸ rk_sup_add_inf (X ⊔ A) (Y ⊔ A), rk_mono (show X ⊓ Y ⊔ A ≤ (X ⊔ A) ⊓ (Y ⊔ A) by order)]
    nlinarith [ht_sup_add_inf x y]⟩) ⟨0, fun X x => neg_nonpos.2 (by have := ht_nonneg x; positivity)⟩
  have : H.IsComplete := H.isComplete_of_closed fun c => isClosed_of_closure_subset fun X m => by
    have {ε : ℝ} (e : 0 < ε) : X ∈ {Y | Bdl Y ∧ ht Y ≤ -c - a * dist X A + ε} := (Degrees.closed _).mem_of_frequently_of_tendsto (f := id)
      (((mem_closure_iff_frequently.1 m).and_eventually (ContinuousAt.eventually_lt (f := fun _ => a * dist X A - ε) (g := (a * dist · A))
        (by fun_prop) (by fun_prop) (by simpa))).mono fun Y ⟨⟨y, l⟩, k⟩ => ⟨y, by dsimp; linarith⟩) tendsto_id
    exact ⟨(this one_pos).1, by linarith [le_of_forall_pos_le_add fun _ e => (this e).2]⟩
  have q : IsSubbundlePair (⊥ : L.Sub ι) ⊤ := isSubbundlePair_bot Bdl.top
  have e := H.h0_step q 0
  have y := H.step_mem q 0
  obtain ⟨T, l, c, fix⟩ := o
  refine ⟨H.step ⊥ ⊤ 0, ⟨T, l, c, fun g h => eq_of_le_of_rk_le (H.le_step_of_max q (Invariant.bdl_perm g y) bot_le le_top ?_) (by simp)⟩, y, ?_⟩
  · have := (perm g).dist_eq (H.step ⊥ ⊤ 0) A
    rw [fix g h] at this
    rw [e, this, ht_perm g y, Emb.rk_eq]
  · linarith [H.le_h0 q b bot_le le_top (-0)]

theorem le_ht_of_on {A : Z → L.Sub ι} (o : ∀ z, On S (A z)) (h : ∃ a > 0, ∀ z X, On S X → Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X) :
    ∃ a > 0, ∀ z X, Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X := by
  obtain ⟨a, p, h⟩ := h
  refine ⟨a / 2, half_pos p, fun z X b l => ?_⟩
  have z0 := Z.exp_pos z
  obtain ⟨Y, o, y, k⟩ := exists_on_cheaper (o z) b z0.le
  rcases lt_or_ge (dist Y (A z)) a with d | d
  · nlinarith [h z Y o y d, dist_nonneg (x := Y) (y := A z)]
  · nlinarith [ht_nonneg y]

end GaussianFoundations
