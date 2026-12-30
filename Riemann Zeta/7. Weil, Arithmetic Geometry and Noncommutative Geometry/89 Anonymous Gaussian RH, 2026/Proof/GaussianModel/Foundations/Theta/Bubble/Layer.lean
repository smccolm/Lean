-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.Bubble.CauchyMatrix

noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub Finset
open Ideles (IsRadius)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {X : Line 𝓜} {m l k q i : ℕ} {a : K}

theorem mem_obey {x} : x ∈ X.obey m l ↔ ∀ p : X.pts × Fin m, (fun _ => x p) ∈ X.mark p.1 ∧ (X.mark p.1 = ⊤ → p.2 < l → x p = 0) := by
  refine Lin.Sub.mem_inter.trans (forall_congr' fun p => ?_)
  split <;> simp_all [funext_iff, -not_lt]

theorem neutral_obey : Neutral (X.obey m l) := Class.inter _ fun _ => Class.comap _ (by split; exacts [Class.bot _, X.neutral _])

theorem obey_inf_ker (h : l + k ≤ m) : X.obey m l ⊓ ker (X.window h) = X.obey m (l + k) := by
  ext x
  simp only [Lin.Sub.mem_inf, mem_obey, mem_comap, Lin.Sub.mem_bot, Line.window, Mat.pull_app, funext_iff]
  refine ⟨fun ⟨o, z⟩ p => ⟨(o p).1, fun t lt => (lt_or_ge p.2.1 l).elim ((o p).2 t) fun ge => ?_⟩,
    fun o => ⟨fun p => ⟨(o p).1, fun t _ => (o p).2 t (by omega)⟩, fun p => (o _).2 (X.mem_unmarkedPoints.1 p.1.2).2 (by simp)⟩⟩
  simpa [ge] using z (⟨p.1, by simpa⟩, ⟨p.2 - l, by omega⟩)

/-- Conditions for layer with fields `lt`, `le`. See `Theta.Bubble.exists_fits`. -/
structure Fits (X : Line 𝓜) (l k q : ℕ) : Prop where
  lt : l * #X.unmarkedPoints + k * #X.pts < q * #X.pts
  le : q * #X.pts ≤ l * #X.unmarkedPoints + 4 * k * #X.pts

theorem exists_fits (X : Line 𝓜) (l : ℕ) (h : 0 < k) : ∃ q, ∀ Y : Line 𝓜, Y.pts.Nonempty → l * |Y.share - X.share| ≤ k → Fits Y l k q := by
  refine ⟨⌊l * X.share⌋₊ + 2 * k + 1, fun Y ne s => ?_⟩
  have n : (0 : ℝ) < #Y.pts := by positivity
  have e : (#Y.unmarkedPoints : ℝ) = Y.share * #Y.pts := (div_mul_cancel₀ _ n.ne').symm
  have := Nat.floor_le (a := l * X.share) (by unfold Line.share; positivity)
  have := Nat.lt_floor_add_one (l * X.share)
  have : (1 : ℝ) ≤ k := mod_cast h
  rw [← l.abs_cast, ← abs_mul, abs_le] at s
  generalize ⌊l * X.share⌋₊ = q at *
  constructor <;> rify <;> rw [e, ← mul_assoc, ← add_mul] <;> gcongr ?_ * _ <;> linarith

/-- `rk (X.value m a (i + 5 * k)) - rk (X.value m a i)`, as used in `Theta.Bubble.sum_gap`, `Theta.Bubble.gap_nonneg`. -/
def gap (X : Line 𝓜) (m k : ℕ) (a : K) (i : ℕ) : ℝ := rk (X.value m a (i + 5 * k)) - rk (X.value m a i)

theorem sum_gap (X : Line 𝓜) (m k a) : ∑ i ∈ range m, gap X m k a i ≤ 5 * k := by
  have e := sum_range_add (fun i => rk (X.value m a i)) m (5 * k)
  rw [add_comm m, sum_range_add] at e
  have := sum_le_sum (s := range (5 * k)) fun i _ => rk_le_one (X.value m a (m + i))
  simp only [gap, sum_sub_distrib, add_comm _ (5 * k)]
  simp at this; linarith [sum_nonneg (s := range (5 * k)) fun i _ => rk_nonneg (X.value m a i)]

theorem sum_shift {f : ℕ → ℝ} (h : ∀ α, 0 ≤ f α) (m q) : ∑ i ∈ range m, (if i + q < m then f (i + q) else 0) ≤ ∑ α ∈ range m, f α := by
  rw [← sum_filter, ← sum_image (add_left_injective q).injOn]
  exact sum_le_sum_of_subset_of_nonneg (by simp [image_subset_iff]) fun _ _ _ => h _

theorem exists_graded {ι : Type} [Finite ι] (lo hi : ι → L.Sub Unit) (s : Finset ι) {B : L.Sub ι} (b : Bdl B)
    (h : ∀ i ∈ s, ∀ x ∈ lo i, Pi.single i (x ()) ∈ B) (h' : ∀ x ∈ B, ∀ i, (fun _ => x i) ∈ hi i) :
    ∃ G : ι → L.Sub Unit, (∀ i ∈ s, Bdl (G i) ∧ lo i ≤ G i ∧ G i ≤ hi i) ∧ ∑ i ∈ s, ht (G i) ≤ ht B := by
  induction s using Finset.induction_on generalizing B with
  | empty => exact ⟨lo, by simp, ht_nonneg b⟩
  | insert i s n ih =>
    let f : Mat ι Unit := .pull fun _ => i
    have ne j (m : j ∈ s) : j ≠ i := fun e => n (e ▸ m)
    rw [forall_mem_insert] at h
    obtain ⟨G, g, l⟩ := ih (B := B ⊓ ker f) (by in_class) (fun j m x hx => ⟨h.2 j m x hx, by simp [f, ne j m]⟩) fun x m => h' x m.1
    refine ⟨Function.update G i (B.map f), forall_mem_insert .. |>.2 ⟨?_, fun j m => by simpa [ne j m] using g j m⟩, ?_⟩
    · rw [Function.update_self]
      exact ⟨Bdl.map b, fun x m => ⟨_, h.1 x m, by simp [f]⟩, map_le_iff.2 fun x m => by simpa [f] using h' x m i⟩
    · rw [sum_insert n, Function.update_self, sum_congr rfl fun j m => by rw [Function.update_of_ne (ne j m)]]; linarith [ht_exact f b]

variable [Lines 𝓜] (ρ : Kˣ)

theorem value_le : X.value m a i ≤ X.value m a (i + k) := Lines.step_mono X m a (by gcongr; omega)
theorem gap_nonneg : 0 ≤ gap X m k a i := sub_nonneg.2 (rk_mono value_le)

namespace Fits
variable (f : Fits X l k q) (h : l + k ≤ m)
include f

theorem le_layer (t : i + q ≤ m) :
    (pi fun a : X.unmarkedPoints => (X.value m a i).pow (Fin k)) ≤ (fractions 𝓜 X.pts ρ m (i + q) ⊓ X.obey m l).map (X.window h) :=
  Lines.le_layer X h ρ.ne_zero t (by linarith [f.lt])

theorem layer_le (t : i + q ≤ m) :
    (fractions 𝓜 X.pts ρ m (i + q) ⊓ X.obey m l).map (X.window h) ≤ pi fun a : X.unmarkedPoints => (X.value m a (i + 5 * k)).pow (Fin k) :=
  (Lines.layer_le X h ρ.ne_zero t).trans <| pi_mono fun _ => pow_mono <| Lines.step_mono X m _ <| by
    have := f.lt; have := f.le; simp only [add_mul, mul_assoc] at *; omega

include h in
theorem gap_eq (t : m ≤ i + q) (r : a ∈ X.unmarkedPoints) : gap X m k a i = dist (X.value m a i) ⊤ := by
  rw [gap, dist_of_le le_top, Line.value, Lines.step_eq_top X (X.mem_unmarkedPoints.1 r).2]
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  linarith [f.le, Nat.mul_le_mul_right #X.pts t, Nat.mul_le_mul_right #X.unmarkedPoints h, (k * #X.pts).zero_le, (k * #X.unmarkedPoints).zero_le]

end Fits

theorem exists_low (X : Line 𝓜) {ρ r} (m : ℕ) (R : IsRadius X.pts ρ r) (p : 0 ≤ r) : ∃ B : K → ℕ → L.Sub Unit, (∀ a i, Bdl (B a i)) ∧
    (∀ a ∈ X.unmarkedPoints, ∑ i ∈ range m, dist (B a i) (X.value m a i) ≤ 5) ∧
    ∑ a ∈ X.unmarkedPoints, ∑ i ∈ range m, ht (B a i) ≤ Module.finrank ℚ K * r * m ^ 2 * #X.pts := by
  obtain rfl | hm := m.eq_zero_or_pos
  · exact ⟨⊤, by simp⟩
  obtain e | ne := X.pts.eq_empty_or_nonempty
  · exact ⟨⊤, by simp [e]⟩
  let S α l := fractions 𝓜 X.pts ρ m α ⊓ X.obey m l
  have b α l : Bdl (S α l) := Bdl.inf (bundle_fractions ..) neutral_obey.1
  obtain ⟨l, hl, low⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hm.ne') (f := fun l => ∑ α ∈ range m, (ht (S α l) - ht (S α (l + 1)))) <|
    sum_comm.trans_le <| sum_le_sum fun α h => (sum_range_sub' ..).trans_le <| (sub_le_self _ (ht_nonneg (b α m))).trans <|
      (ht_inf_neutral (bundle_fractions ..) neutral_obey).trans (ht_fractions 𝓜 R p (mem_range_le h))
  replace hl : l + 1 ≤ m := mem_range.1 hl
  have ex α : ht ((S α l).map (X.window hl)) ≤ ht (S α l) - ht (S α (l + 1)) := by
    have := ht_exact (X.window hl) (b α l); rw [inf_assoc, obey_inf_ker] at this; linarith
  obtain ⟨q, f⟩ := exists_fits X l one_pos
  specialize f X ne (by simp)
  have H i : ∃ B : K → L.Sub Unit, (∀ a, Bdl (B a)) ∧ (∀ a ∈ X.unmarkedPoints, dist (X.value m a i) (B a) ≤ gap X m 1 a i) ∧
      ∑ a ∈ X.unmarkedPoints, ht (B a) ≤ if i + q < m then ht ((S (i + q) l).map (X.window hl)) else 0 := by
    split_ifs with t; swap
    · exact ⟨⊤, by simp, fun a r => (f.gap_eq hl (not_lt.1 t) r).ge, by simp⟩
    obtain ⟨G, g, s⟩ := exists_graded (fun a => X.value m a.1 i) (fun a => X.value m a.1 (i + 5)) univ (Bdl.map (f := X.window hl) (b (i + q) l))
      (fun a _ x h => f.le_layer ρ hl t.le <| Lin.Sub.mem_pi.2 fun b => Lin.Sub.mem_pow.2 fun j => by
        obtain rfl | n := eq_or_ne (b, j) a <;> simp [*])
      fun x h a => Lin.Sub.mem_pow.1 (Lin.Sub.mem_pi.1 (f.layer_le ρ hl t.le h) a.1) a.2
    refine ⟨fun a => if h : a ∈ X.unmarkedPoints then G (⟨a, h⟩, 0) else ⊤, fun a => ?_, fun a r => ?_, ?_⟩
    · dsimp only; split; exacts [(g _ (mem_univ _)).1, Class.top _]
    · obtain ⟨-, lo, hi⟩ := g (⟨a, r⟩, 0) (mem_univ _)
      simp only [dite_eq_left r, dist_of_le lo, gap]; gcongr
    · rw [← sum_coe_sort]; simpa [Fintype.sum_prod_type, -Line.mem_unmarkedPoints] using s
  choose B bB d s using H
  refine ⟨fun a i => B i a, fun _ _ => bB .., fun a r => ?_, ?_⟩
  · simpa [dist_comm] using (sum_le_sum fun i _ => d i a r).trans (sum_gap X m 1 a)
  · exact sum_comm.trans_le <| (sum_le_sum fun i _ => s i).trans <| (sum_shift (fun α => ht_nonneg (Bdl.map (b α l))) m q).trans <|
      (sum_le_sum fun α _ => ex α).trans low

end GaussianFoundations.Theta.Bubble
