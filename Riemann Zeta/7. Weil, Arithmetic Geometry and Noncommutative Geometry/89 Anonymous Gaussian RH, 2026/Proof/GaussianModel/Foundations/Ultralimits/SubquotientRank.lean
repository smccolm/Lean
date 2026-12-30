-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Subquotient

noncomputable section
namespace GaussianFoundations.Subquot
open Lin.Sub
variable {L : Lin} {ι κ α : Type} [Finite α] [Finite ι] [Finite κ]

section
variable [Ranked L] (S : Subquot L α) (Y Z : S.lin.Sub ι) (X X' : L.Sub (ι × α))

/-- `rk S.top - rk S.bot`, as used in `Subquot.size_pos`, `Subquot.size_mul_excess_lax_le`. -/
def size : ℝ := rk S.top - rk S.bot

theorem size_pos : 0 < S.size := sub_pos.2 (rk_strictMono S.lt)

private theorem exact_aux (f : Mat ι κ) : rk (S.lift (Y ⊓ ker f)) + rk (S.lift (Y.map f)) = rk (S.lift Y) + Nat.card κ * rk S.bot := by
  have h := rk_exact (mat α f) (S.lift Y ⊓ (S.bot.right κ).comap (mat α f))
  rw [map_inf_comap, inf_assoc, ← comap_inf, inf_bot_eq] at h
  rw [lift_inf, lift_comap, lift_bot, lift_map, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans (S.lift_le Y)), ← rk_right]
  linarith [rk_exact (mat α f) (S.lift Y), rk_sup_add_inf ((S.lift Y).map (mat α f)) (S.bot.right κ)]

instance : Ranked S.lin :=
  .of (fun {ι} _ Y => (rk (S.lift Y) - Nat.card ι * rk S.bot) / S.size) (by simpa [size] using div_self S.size_pos.ne')
    (fun f Y => by linear_combination S.exact_aux Y f / S.size)
    (by
      intro ι _ Y Z h
      exact div_lt_div_of_pos_right (sub_lt_sub_right (rk_strictMono (Subtype.coe_lt_coe.2 ((S.orderIso ι).strictMono h))) _) S.size_pos)

theorem rk_eq : rk Y = (rk (S.lift Y) - Nat.card ι * rk S.bot) / S.size := dite_eq_left ‹Finite ι›

theorem rk_lift : rk (S.lift Y) = S.size * rk Y + Nat.card ι * rk S.bot := by rw [S.rk_eq, mul_div_cancel₀ _ S.size_pos.ne']; ring
theorem excess_subquotient_lift : exc (S.lift Y) (S.lift Z) = S.size * exc Y Z := by simp only [exc, ← lift_sup, rk_lift]; ring
theorem dist_lift : dist (S.lift Y) (S.lift Z) = S.size * dist Y Z := by simp only [dist_eq_excess_add_excess, excess_subquotient_lift]; ring

theorem rk_induce : S.size * rk (S.induce X) = rk (X ⊓ S.top.right ι) - rk (X ⊓ S.bot.right ι) := by
  have h := rk_sup_add_inf (X ⊓ S.top.right ι) (S.bot.right ι)
  rw [← lift_induce, rk_lift, inf_assoc, inf_eq_right.2 (S.bot_le_top (ι := ι)), rk_right] at h; linarith

theorem size_mul_excess_induce_le : S.size * exc (S.induce X) (S.induce X') ≤ exc X X' := by
  rw [← excess_subquotient_lift, lift_induce, lift_induce]; exact (excess_sup_right_le ..).trans (excess_inf_right_le ..)

theorem dist_induce_le : S.size * dist (S.induce X) (S.induce X') ≤ dist X X' := by
  simp only [dist_eq_excess_add_excess]; linarith [S.size_mul_excess_induce_le X X', S.size_mul_excess_induce_le X' X]

theorem lipschitz_lift : LipschitzWith S.size.toNNReal (S.lift (ι := ι)) := .of_dist_le' fun Y Z => (S.dist_lift Y Z).le

theorem lipschitz_induce : LipschitzWith S.size⁻¹.toNNReal (S.induce (ι := ι)) :=
  .of_dist_le' fun X X' => (le_inv_mul_iff₀ S.size_pos).2 (S.dist_induce_le X X')

@[fun_prop] theorem continuous_lift : Continuous (S.lift (ι := ι)) := S.lipschitz_lift.continuous
@[fun_prop] theorem continuous_induce : Continuous (S.induce (ι := ι)) := S.lipschitz_induce.continuous

instance [Complete L] : Complete S.lin := ⟨Metric.complete_of_cauchySeq_tendsto fun Y h =>
  let ⟨X, t⟩ := cauchySeq_tendsto_of_complete (S.lipschitz_lift.uniformContinuous.comp_cauchySeq h)
  ⟨S.induce X, by simpa [Function.comp_def] using (S.continuous_induce.tendsto X).comp t⟩⟩

end

variable (S : Subquot L Unit) (Y Z : S.lin.Sub ι) (X X' : L.Sub ι)

private def drop : L.Sub (ι × Unit) ≃o L.Sub ι where
  toFun := reindex (.prodPUnit ι)
  invFun := left Unit
  left_inv X := by ext; simp [Unique.forall_iff]
  right_inv X := by ext; simp
  map_rel_iff' := ⟨fun h x m => by simpa using @h (fun i => x (i, ())) (by simpa using m), comap_mono _⟩

private theorem drop_left : drop (X.left Unit) = X := drop.apply_symm_apply X
private theorem drop_right (Q : L.Sub Unit) : drop (Q.right ι) = Q.pow ι := by ext; simp [drop]

/-- `drop (S.lift Y)`, as used in `Subquot.raise_le`, `Subquot.le_raise`. -/
def raise : L.Sub ι := drop (S.lift Y)

@[simp] theorem left_raise : (S.raise Y).left Unit = S.lift Y := drop.symm_apply_apply _
@[simp] theorem lax_raise : S.lax (S.raise Y) = Y := by simp [lax_apply]
@[simp] theorem raise_le_iff {Y Z : S.lin.Sub ι} : S.raise Y ≤ S.raise Z ↔ Y ≤ Z := by simp [raise]
@[simp] theorem raise_inj {Y Z : S.lin.Sub ι} : S.raise Y = S.raise Z ↔ Y = Z := by simp [raise]
@[simp] theorem raise_top : S.raise ⊤ = S.top.pow ι := by simp [raise, drop_right]
@[simp] theorem raise_bot : S.raise ⊥ = S.bot.pow ι := by simp [raise, drop_right]
@[simp] theorem raise_inf : S.raise (Y ⊓ Z) = S.raise Y ⊓ S.raise Z := by simp [raise]
@[simp] theorem raise_sup : S.raise (Y ⊔ Z) = S.raise Y ⊔ S.raise Z := by simp [raise]
@[simp] theorem raise_le : S.raise Y ≤ S.top.pow ι := by simp [raise, ← drop_right]
@[simp] theorem le_raise : S.bot.pow ι ≤ S.raise Y := by simp [raise, ← drop_right]
theorem raise_lax : S.raise (S.lax X) = X ⊓ S.top.pow ι ⊔ S.bot.pow ι := by simp [raise, lax_apply, lift_induce, drop_left, drop_right]
theorem raise_lax' : S.raise (S.lax X) = (X ⊔ S.bot.pow ι) ⊓ S.top.pow ι := by simp [raise, lax_apply, lift_induce', drop_left, drop_right]
theorem lax_surjective : S.lax.Surjective := fun Y => ⟨_, S.lax_raise Y⟩

theorem raise_map (f : Mat ι κ) : S.raise (Y.map f) = (S.raise Y).map f ⊔ S.bot.pow κ := by
  rw [raise, lift_map, OrderIso.map_sup, drop_right]; congr 1; ext; simp [raise, drop, reindex_eq_map]

theorem raise_comap (f : Mat κ ι) : S.raise (Y.comap f) = (S.raise Y).comap f ⊓ S.top.pow κ := by
  rw [raise, lift_comap, OrderIso.map_inf, drop_right]; congr 1; ext; simp [raise, drop]

variable [Ranked L]

theorem rk_raise : rk (S.raise Y) = S.size * rk Y + Nat.card ι * rk S.bot := (rk_reindex ..).trans (S.rk_lift Y)
theorem excess_raise : exc (S.raise Y) (S.raise Z) = S.size * exc Y Z := by simp only [exc, ← raise_sup, rk_raise]; ring
theorem dist_raise : dist (S.raise Y) (S.raise Z) = S.size * dist Y Z := by simp only [dist_eq_excess_add_excess, excess_raise]; ring

theorem rk_lax : S.size * rk (S.lax X) = rk (X ⊓ S.top.pow ι) - rk (X ⊓ S.bot.pow ι) := by
  have h := rk_sup_add_inf (X ⊓ S.top.pow ι) (S.bot.pow ι)
  rw [← raise_lax, rk_raise, inf_assoc, inf_eq_right.2 ((S.le_raise (ι := ι) ⊤).trans (S.raise_le ⊤)), rk_pow] at h; linarith

theorem size_mul_excess_lax_le : S.size * exc (S.lax X) (S.lax X') ≤ exc X X' := by
  rw [← excess_raise, raise_lax, raise_lax]; exact (excess_sup_right_le ..).trans (excess_inf_right_le ..)

theorem dist_lax_le : S.size * dist (S.lax X) (S.lax X') ≤ dist X X' := by
  simp only [dist_eq_excess_add_excess]; linarith [S.size_mul_excess_lax_le X X', S.size_mul_excess_lax_le X' X]

end GaussianFoundations.Subquot
