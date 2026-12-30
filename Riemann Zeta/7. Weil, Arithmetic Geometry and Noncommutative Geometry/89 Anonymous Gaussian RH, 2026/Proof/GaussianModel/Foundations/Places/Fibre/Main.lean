-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Fibre.Defs
import GaussianModel.Foundations.Places.Fibre.TorsionLinearAlgebra
import GaussianModel.Foundations.Places.Fibre.Values
import GaussianModel.Foundations.Ultralimits.Completeness

noncomputable section
namespace GaussianFoundations.Places.Thin
open Lin.Sub Sheaf Filter Topology Equiv
variable {L : Lin} [World L] [Sheaves L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {T : Thin L}

/-- Structure for fibre with fields including `Index`, `filter`, `unbounded`, `N`. See `Places.Thin.Fresh.rk_tens`. -/
structure Fresh (T : Thin L) where
  /-- Field of `Fresh` used by `Places.Thin.Fresh.rk_tens`, `Places.Thin.Fresh.rk_image`. -/
  Index : Type
  /-- Field of `Fresh` used by `Places.Thin.Fresh.rk_tens`, `Places.Thin.Fresh.rk_image`. -/
  filter : Ultrafilter Index
  unbounded : Unbounded (filter : Filter Index)
  /-- Field of `Fresh` used by `Places.Thin.Fresh.rk_tens`, `Places.Thin.Fresh.rk_image`. -/
  N : Index → Slice L
  avoids {ι : Type} [Finite ι] (F : L.Sheaf ι) : ∀ᶠ n in filter, (N n).Avoids F
  fills {ι : Type} [Finite ι] (F : L.Sheaf ι) (g) {ε : ℝ} : 0 < ε → ∀ᶠ n in filter, (N n).Fills (move g F) (T.r F) ε

theorem nonempty_fresh (T : Thin L) : Nonempty T.Fresh := by
  have (n : T.Index × Set Site × ℕ) : ∃ g : Perm Site, n.2.1.Countable → Lies n.2.1ᶜ (move g (T.hi n.1)) ∧ Lies n.2.1ᶜ (move g (T.lo n.1)) := by
    by_cases c : n.2.1.Countable
    · obtain ⟨A, a, h, h'⟩ := Site.exists_large ((eventually_lies (T.hi n.1)).and (eventually_lies (T.lo n.1)))
      exact (Site.exists_disjoint a c).imp fun g d _ => ⟨Lies.compl (Lies.image h g) d, Lies.compl (Lies.image h' g) d⟩
    · simp [c]
  choose g h using this
  have := T.neBot
  have : Site.large.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m => (Site.exists_large m).imp fun _ => And.right
  have c : ∀ᶠ S in Site.large, S.Countable := ⟨∅, by simp, fun _ _ => id⟩
  have t : Tendsto id _ _ := Ultrafilter.of_le (T.filter ×ˢ Site.large ×ˢ (atTop : Filter ℕ))
  refine ⟨_, _, ⟨_, t.snd.snd⟩, fun n => ⟨⟨move (g n) (T.lo n.1), move (g n) (T.hi n.1), by simpa [lt_iff_le_not_ge] using T.lt n.1⟩,
    by simpa using T.sat_le n.1⟩, fun F => ?_, fun F k ε p => ?_⟩
  · filter_upwards [t.snd.fst.eventually (c.and (eventually_lies F))] with n ⟨c, l⟩
    exact ⟨.symm ⟨_, l, (h n c).1⟩, .symm ⟨_, l, (h n c).2⟩⟩
  · filter_upwards [t.fst.eventually (T.uniform F p)] with n u X Y
    rw [← move_move_inv (g n) X, ← move_move_inv (g n) Y, ← mul_inv_cancel_left (g n) k, move_mul (g n), ← move_smul, ← Lax.map_pow]
    simpa only [Slice.length, move_le_move, apart_move, len_move, id] using u ((g n)⁻¹ * k) (move (g n)⁻¹ X) (move (g n)⁻¹ Y)

namespace Fresh
variable (R : T.Fresh) {F : L.Sheaf ι} {Y Z : ∀ n, (R.N n).lin.Sub κ}

/-- Construction for fibre used in `Places.Thin.Fresh.rk_tens`, `Places.Thin.Fresh.rk_image`. -/
abbrev lin : Lin := Ultraproduct R.filter fun n => (R.N n).lin

/-- `ultra ..`, as used in `Places.Thin.Fresh.rk_tens`, `Places.Thin.Fresh.tens_image`. -/
def Λ : Ultra R.filter (fun n => (R.N n).lin) R.lin := ultra ..

theorem lim_image_map (f : Mat ι κ) (F : L.Sheaf ι) : (R.Λ.lim fun n => (R.N n).image (F.map f)) = (R.Λ.lim fun n => (R.N n).image F).map f :=
  (R.Λ.lim_congr ((R.avoids F).mono fun _ a => Slice.image_map a f)).trans (R.Λ.lim_map f trivial)

/-- Construction for fibre used in `Places.Thin.Fresh.rk_image`, `Places.Thin.Fresh.tens_image`. -/
def image : Lax (Core.lin L) R.lin where
  toFun F := R.Λ.lim fun n => (R.N n).image F
  map_top := by simp
  map_bot := by simp
  le_comap l := by
    rw [← map_le_iff] at l ⊢
    rw [← lim_image_map]; exact R.Λ.lim_mono ((R.avoids _).mono fun _ a => Slice.image_mono a l)

theorem image_apply (F : L.Sheaf ι) : R.image F = R.Λ.lim fun n => (R.N n).image F := rfl

theorem rk_image_move (g) (F : L.Sheaf ι) : rk (R.image (move g F)) = T.r F :=
  eq_of_forall_dist_le fun _ p => le_of_tendsto ((R.Λ.tendsto_rk _).dist tendsto_const_nhds) <|
    ((R.fills F g p).and (R.avoids _)).mono fun _ h => h.1.dist_le h.2

@[simp] theorem rk_image (F : L.Sheaf ι) : rk (R.image F) = T.r F := by simpa using R.rk_image_move 1 F

variable {R}

theorem mul_rank_sub_le_excess₂ (y : ∀ᶠ n in R.filter, (R.N n).Off F (Y n)) (z : ∀ᶠ n in R.filter, (R.N n).Off F (Z n)) (l : Z ≤ Y) :
    T.r F * (rk (R.Λ.lim Y) - rk (R.Λ.lim Z)) ≤ exc (R.Λ.lim fun n => (R.N n).mul (Y n) F) ((R.Λ.lim Z).left ι) := by
  have t (a : ℝ) : Tendsto (fun ε : ℝ => a + Nat.card κ * ε) (𝓝[>] 0) (𝓝 a) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (t _) (eventually_nhdsWithin_of_forall fun ε p => ?_)
  rw [← R.Λ.lim_left trivial]
  refine le_of_tendsto_of_tendsto (((R.Λ.tendsto_rk Y).sub (R.Λ.tendsto_rk Z)).const_mul _) ((R.Λ.tendsto_excess₂ ..).add_const _) ?_
  filter_upwards [y, z, R.avoids F, R.fills F 1 p] with n y z a h
  rw [move_one] at h; exact h.le a y z (l n)

theorem tens_image (y : ∀ᶠ n in R.filter, (R.N n).Off F (Y n)) : (R.Λ.lim fun n => (R.N n).mul (Y n) F) = (R.Λ.lim Y).tens (R.image F) ∧
    rk ((R.Λ.lim Y).tens (R.image F)) = rk (R.Λ.lim Y) * T.r F := by
  have l : (R.Λ.lim fun n => (R.N n).mul (Y n) F) ≤ (R.Λ.lim Y).tens (R.image F) :=
    (R.Λ.lim_mono ((R.avoids F).mono fun _ => Slice.mul_le_tens)).trans (R.Λ.lim_tens trivial trivial).le
  have sub := mul_rank_sub_le_excess₂ (Z := fun _ => ⊥) y (by simp) bot_le
  have quot := mul_rank_sub_le_excess₂ (Y := fun _ => ⊤) (by simp) y le_top
  simp only [Slice.top_mul] at quot
  rw [R.Λ.lim_right trivial, ← image_apply, excess_eq_rank_sub_rank_inf₂, inf_comm, ← tens] at quot
  simp at sub quot
  exact ⟨eq_of_le_of_rk_le l (by linarith), by linarith [rk_mono l]⟩

theorem rk_tens {F : L.Sheaf (ι ⊕ μ)} (y : ∀ᶠ n in R.filter, (R.N n).Off F (Y n)) :
    rk ((R.Λ.lim Y).tens ((R.image F).comap .inl)) = rk (R.Λ.lim Y) * rk ((R.image F).comap .inl) := by
  obtain ⟨e, r⟩ := tens_image y
  obtain ⟨e', r'⟩ := tens_image (Y := Y) (F := F.map .snd) ((y.and (R.avoids F)).mono fun _ h _ => by have := h.1 h.2; apart)
  have m : ((R.Λ.lim Y).tens (R.image F)).map (Mat.snd.right κ) = (R.Λ.lim Y).tens (R.image (F.map .snd)) := by
    rw [← e, ← e', ← R.Λ.lim_map _ trivial]
    exact R.Λ.lim_congr ((y.and (R.avoids F)).mono fun _ h => (Slice.mul_map h.2 h.1 _).symm)
  have h : rk (((R.Λ.lim Y).tens (R.image F)).map (Mat.snd.right κ)) + rk ((R.Λ.lim Y).tens ((R.image F).comap .inl)) =
      rk (((R.Λ.lim Y).tens (R.image F)).reindex (.prodSumDistrib ..)) := by
    rw [← rk_map_snd_add]; congr 2
    · rw [reindex_eq_map, Lin.Sub.map_map]; congr 1; ext; simp
    · ext x
      have (k : κ) : (fun i => Sum.elim x 0 (prodSumDistrib κ ι μ (k, i))) = Sum.elim (fun i => x (k, i)) 0 := by ext (_ | _) <;> rfl
      simp [this]
  have h' := rk_map_snd_add (R.image F)
  rw [m, rk_reindex, r, r'] at h
  rw [← show R.image (F.map .snd) = (R.image F).map .snd from R.lim_image_map .., rk_image, rk_image] at h'
  linear_combination h - rk (R.Λ.lim Y) * h'

/-- Construction for fibre in terms of `Lin`, `World`. -/
def values (R : T.Fresh) : Values L R.lin where
  image := R.image
  image_map := R.lim_image_map
  image_product h := (R.Λ.lim_congr ((R.avoids _).mono fun _ a => (Slice.mul_image a h).symm)).trans
    (tens_image (.of_forall fun _ => Slice.off_image h)).1
  rk_move g F := by rw [rk_image_move, rk_image]
  rk_sheaf h := tendsto_nhds_unique (R.Λ.tendsto_rk _) (tendsto_nhds_of_eventually_eq ((R.avoids _).mono fun _ a => Slice.rk_image_sheaf a h))
  rk_tens {_ _ _ _ _ _ _ _ F _} h := by
    rw [R.image_apply F, ← R.Λ.lim_comap _ trivial]
    exact rk_tens (.of_forall fun _ => Class.comap _ (Slice.off_image h))

end Fresh

theorem exists_fibre (T : Thin L) : ∃ Φ : Fibre L, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), letI := Φ.tensor; rk (Φ.image F) = T.r F :=
  let ⟨R⟩ := T.nonempty_fresh
  have := R.unbounded
  let ⟨Φ, e⟩ := R.values.exists_fibre
  ⟨Φ, fun F => (e F).trans (R.rk_image F)⟩

end GaussianFoundations.Places.Thin
