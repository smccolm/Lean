import GaussianModel.Foundations.Limit.StrictConstants
import GaussianModel.Foundations.Slopes.TensorSlopes02

namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {I ι : Type} [Finite ι] {K : Lin} {Y' Y : K.Sub ι}

theorem slopesNear_iff [Ranked K] [Degrees K] {D a m} (h : IsSubbundlePair Y' Y) : SlopesNear D Y' Y a m ↔ (hn D).h0 Y' Y (-a) ≤ m :=
  ⟨fun s => (hn D).h0_le h fun X b l l' => by linarith [s X b l l'], fun s X b l l' => by linarith [(hn D).le_h0 h b l l' (-a)]⟩

instance [World K] : PreModel₂ K where
  exists_packing := World.exists_packing
  deg_tens := World.deg_tens
  slopes_tens D E S X' X Y' Y x' x y' y a' a b' b l k := ⟨(World.slopes_tens D E x' x y' y a' a b' b l k).1, fun s t m m' p q => by
    have h := twisted_slopes_add_of_indep D E ⟨a', a, l⟩ ⟨b', b, k⟩
    rw [slopesNear_iff h.left] at p; rw [slopesNear_iff h.right] at q; rw [slopesNear_iff h.pair]
    have := h.h0_le_add s (-(s + t))
    rw [neg_add, add_neg_cancel_left, ← neg_add] at this
    nlinarith [rk_mono l, rk_mono k]⟩

namespace EquivariantLimit
variable {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} [∀ n, Sited (L n)] [∀ n, Degrees (L n)] [∀ n, Invariant (L n)] [Sited K] [Degrees K]
  (Λ : EquivariantLimit 𝒰 L c K) [Λ.Diagonal] {X' X : ∀ n, (L n).Sub ι} (h' : Λ.Best X' Y') (h : Λ.Best X Y) (l : ∀ n, X' n ≤ X n)
  {v : I → ℝ} {w : ℝ} (t : Tendsto v 𝒰 (𝓝 w))
include h' h l t

theorem tendsto_harderNarasimhan_h0 (D : ι → K.Div) :
    Tendsto (fun n => (hn fun i => Λ.term n (D i)).h0 (X' n) (X n) (c n * v n) / c n) 𝒰 (𝓝 ((hn D).h0 Y' Y w)) := by
  have y : IsSubbundlePair Y' Y := ⟨h'.finiteHeight_of_best, h.finiteHeight_of_best, h'.lim.le h.lim l⟩
  have x n : IsSubbundlePair (X' n) (X n) := ⟨h'.bdl n, h.bdl n, l n⟩
  refine .congr_dist (f₁ := fun n => (hn fun i => Λ.term n (D i)).h0 (X' n) (X n) (c n * w) / c n) (tendsto_order.2 ⟨fun m k => ?_, fun m k => ?_⟩) ?_
  · by_contra! e
    have := h'.slopesNear h l (D := D) (a := -w) (tendsto_const_nhds (x := m)) (e.mono fun n e => by
      simpa [slopesNear_iff (x n)] using (div_le_iff₀' (Λ.pos n)).1 e)
    rw [slopesNear_iff y, neg_neg] at this; linarith
  · obtain ⟨m', k, k'⟩ := exists_between k
    filter_upwards [Λ.eventually_slopesNear h' h.lim (D := D) (a := -w) (by simp [slopesNear_iff y]) k] with n e
    exact lt_of_le_of_lt ((div_le_iff₀' (Λ.pos n)).2 (by simpa [slopesNear_iff (x n)] using e)) k'
  refine squeeze_zero (g := fun n => |w - v n| * (rk (X n) - rk (X' n))) (by simp) (fun n => ?_)
    (by simpa using (t.const_sub w).abs.mul (h.lim.tendsto_rk.sub h'.lim.tendsto_rk))
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (Λ.pos n), div_le_iff₀ (Λ.pos n)]
  refine (HarderNarasimhanLattice.abs_h0_sub_le _ (x n) ..).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_pos (Λ.pos n)]; ring

theorem tendsto_h0 : Tendsto (fun n => h0 (X' n) (X n) (c n * v n) / c n) 𝒰 (𝓝 (h0 Y' Y w)) := by
  simpa only [h0, HarderNarasimhanLattice.h0, Pi.zero_def, map_zero] using Λ.tendsto_harderNarasimhan_h0 h' h l t 0

theorem tendsto_h1 : Tendsto (fun n => h1 (X' n) (X n) (c n * v n) / c n) 𝒰 (𝓝 (h1 Y' Y w)) := by
  simp only [h1, HarderNarasimhanLattice.h1, hn_zero_h0_eq_h0, deg_zero]
  refine ((Λ.tendsto_h0 h' h l t).sub ((h.tendsto_ht.neg.sub h'.tendsto_ht.neg).add (t.mul (h.lim.tendsto_rk.sub h'.lim.tendsto_rk)))).congr fun n => ?_
  have := Λ.pos n; field_simp

end EquivariantLimit
end GaussianFoundations
