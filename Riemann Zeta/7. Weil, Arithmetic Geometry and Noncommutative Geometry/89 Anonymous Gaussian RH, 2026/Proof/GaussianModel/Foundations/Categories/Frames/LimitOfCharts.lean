-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Frames.Charts
import GaussianModel.Foundations.Categories.FirstLimit.Basic
import GaussianModel.Foundations.Limit.Slopes

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Filter Topology Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} (Λ : LimitCategory (fun _ => C) ξ) (Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L')
  {V : ConstSeq fun _ => C} {κ : Type} [Finite κ]

theorem Keeps.stable {W E G : C} {c : Chart L W} (h : Keeps c) {X : SumSubobject W κ} (s : Sat X ⊤) (p : IsQuot ⊥ X E) (q : IsQuot X ⊤ G) {a m}
    (l : h₁ E a + h₀ G (-a) ≤ m) : Limit.Stable a m (c X) := fun Z b => by
  have u := le_h0 (h.isSubbundlePair_of_le p.le) (Bdl.inf b (h.bdl X)) (by simp) inf_le_right a
  have v := le_h0 (h.isSubbundlePair_of_le q.le) (Bdl.sup b (h.bdl X)) le_sup_right (by simp) (-a)
  rw [h.h0_eq (sat_bot c.spec.bundle _) s p, c.map_bot, ht_bot, rk_bot] at u
  rw [h.h0_eq s (sat_self _) q, c.rk_eq] at v
  rw [h₁_eq (bundle_quot (sat_bot c.spec.bundle _) p), p.size rank, p.size degree, size_bot, size_bot] at l
  rw [dist_eq_rk]; linarith [ht_sup_add_inf b (h.bdl X), h.ht_eq s]

variable {Λ} in
/-- Predicate for limit of charts used in `Cat.Frames.Converges.best`, `Cat.Frames.Converges.keeps`. -/
def Converges (c : ∀ n, Chart L (V.obj n)) (d : Chart L' (Λ.strict.obj V)) : Prop :=
  ∀ ⦃κ : Type⦄ [Finite κ] ⦃X⦄ ⦃Y : SumSubobject _ κ⦄, Λ.SumTo (F := V.tame ξ) X Y → Ω.To (fun n => c n (X n)) (d Y)

variable {c : ∀ n, Chart L (V.obj n)} (k : ∀ n, Keeps (c n))

include k in
theorem exists_converges : ∃ d : Chart L' (Λ.strict.obj V), Converges Ω c d := by
  have key {κ : Type} [Finite κ] (Y : SumSubobject _ κ) : ∃ Z, ∀ {X}, Λ.SumTo (F := V.tame ξ) X Y → Ω.To (fun n => c n (X n)) Z := by
    obtain ⟨Y', s, -, e, -⟩ := exists_saturation Y
    obtain ⟨X', b⟩ := Λ.exists_best s
    obtain ⟨Z, t⟩ := Ω.exists_lim (X := fun n => c n (X' n)) <| .of_ht_le <| (b.tendsto_rescaled_degree.neg.eventually_le_const (lt_add_one _)).mono
      fun n h => ⟨(k n).bdl _, by rwa [(k n).ht_eq (b.sat n), neg_div]⟩
    refine ⟨Z, fun {X} h => t.congr_dist ((e ▸ h.tendsto_dist b.lim).congr fun n => ?_)⟩
    rw [dist_eq_rk, ← Hom.map_sup, ← Hom.map_inf, Chart.rk_eq, Chart.rk_eq]; exact dist_eq_rank_sup_sub_rank_inf ..
  choose d h using @key
  have r {κ : Type} [Finite κ] (Y : SumSubobject (Λ.strict.obj V) κ) := (Λ.exists_sumTo (F := V.tame ξ) Y).choose_spec
  exact ⟨⟨.mk' d (fun X Y => (h _ ((r X).inf (r Y))).unique (((h _ (r X)).inf (h _ (r Y))).congr (.of_forall fun _ => (Hom.map_inf ..).symm)))
    (fun f X => (h _ ((r X).map f)).unique (((h _ (r X)).map f).congr (.of_forall fun _ => (Hom.map_map ..).symm)))
    fun f X => (h _ ((r X).comap f)).unique (((h _ (r X)).comap f).congr (.of_forall fun _ => (Hom.map_comap ..).symm)),
    ⟨Λ.constant V, Λ.rank_strict fun n => (c n).spec.rank⟩,
    fun X => tendsto_nhds_unique ((h _ (r X)).tendsto_rk.congr fun _ => Chart.rk_eq ..) (r X).tendsto_rank_of_sumTo⟩, fun _ _ _ => (h ·)⟩

namespace Converges
variable {Λ Ω} {d : Chart L' (Λ.strict.obj V)} (h : Converges Ω c d)
include h k

theorem best {X} {Y : SumSubobject _ κ} (b : Λ.Best (F := V.tame ξ) X Y) : Ω.Best (fun n => c n (X n)) (d Y) := by
  refine (h b.lim).best_of_stable (fun n => (k n).bdl _) fun ε p => ?_
  obtain ⟨⟨E, f, -, e⟩, G, q⟩ := And.intro b.sub b.quot
  obtain ⟨⟨a, u⟩, a', v⟩ := And.intro (E.2.2.2 _ (half_pos p)) (G.2.2.2 _ (half_pos p))
  refine ⟨max 0 (max a a'), le_max_left .., (u.and v).mono fun n l => (k n).stable (b.sat n) ((e n).2 ▸ isQuot_im (e n).1) (q n) ?_⟩
  have x := h₁_anti (E.2.1 n) (show a * (ξ n).exp ≤ (ξ n).exp * max 0 (max a a') by rw [mul_comm]; gcongr; simp)
  have y := h₀_mono (G.2.1 n) (neg_le_neg (show a' * (ξ n).exp ≤ (ξ n).exp * max 0 (max a a') by rw [mul_comm]; gcongr; simp))
  linarith [h₀_nonneg (E.obj n) (-(a * (ξ n).exp)), h₁_nonneg (G.obj n) (a' * (ξ n).exp)]

theorem keeps : Keeps d where
  bdl Y := by
    obtain ⟨Y', s, -, e, -⟩ := exists_saturation Y
    obtain ⟨X, b⟩ := Λ.exists_best s
    exact (h b.lim).unique (h (b.lim.of_dist ((dist_comm ..).trans e))) ▸ (h.best k b).finiteHeight_of_best
  ht_eq s := (Λ.exists_best s).elim fun X b =>
    tendsto_nhds_unique (h.best k b).tendsto_ht (b.tendsto_rescaled_degree.neg.congr fun n => by rw [(k n).ht_eq (b.sat n), neg_div])
  h0_eq s' s q w := by
    obtain ⟨X', X, G, b', b, q, -, t⟩ := Λ.exists_chain s' s q
    exact tendsto_nhds_unique (Ω.tendsto_h0 (h.best k b') (h.best k b) (fun n => (c n).mono (q n).le) tendsto_const_nhds) <|
      (t w).congr fun n => by rw [(k n).h0_eq (b'.sat n) (b.sat n) (q n), mul_comm]

theorem strict {U} (m : κ → (U ⟶ V)) : Ω.Strict (d (sim Λ.strict m)) :=
  ⟨_, h (Λ.sumTo_sim m), fun n => (k n).neutral (dgr_im_eq_zero (U.2.1 n) (V.2.1 n) _)⟩

end Converges
end GaussianFoundations.Cat.Frames
