-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations

/-- Structure for lattice with fields `rk`, `rk_bot`, `rk_sup_add_inf`, `rk_strictMono`. See `rk_mono`. -/
class RankLattice (α : Type*) [Lattice α] [OrderBot α] where
  rk : α → ℝ
  rk_bot : rk ⊥ = 0
  rk_sup_add_inf (a b : α) : rk (a ⊔ b) + rk (a ⊓ b) = rk a + rk b
  rk_strictMono : StrictMono rk

export RankLattice (rk rk_bot rk_sup_add_inf rk_strictMono)
/-- Real-valued lattice rank, exported from `RankLattice.rk`. -/
add_decl_doc rk
attribute [simp] rk_bot

variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b c d : α}

@[gcongr] theorem rk_mono (h : a ≤ b) : rk a ≤ rk b := rk_strictMono.monotone h
@[simp] theorem rk_nonneg (a : α) : 0 ≤ rk a := by simpa using rk_mono (bot_le (a := a))
theorem eq_of_le_of_rk_le (h : a ≤ b) (h' : rk b ≤ rk a) : a = b := h.eq_of_not_lt fun l => (rk_strictMono l).not_ge h'
@[simp] theorem rk_eq_zero : rk a = 0 ↔ a = ⊥ := ⟨fun h => (eq_of_le_of_rk_le bot_le (by simp [h])).symm, fun h => by simp [h]⟩
theorem rk_sup_le (a b : α) : rk (a ⊔ b) ≤ rk a + rk b := by linarith [rk_sup_add_inf a b, rk_nonneg (a ⊓ b)]

/-- `rk (a ⊔ b) - rk b`, as used in `exc_nonneg`, `excess_bot₂`. -/
def exc (a b : α) : ℝ := rk (a ⊔ b) - rk b

theorem excess_eq_rank_sub_rank_inf₂ (a b : α) : exc a b = rk a - rk (a ⊓ b) := by unfold exc; linarith [rk_sup_add_inf a b]
@[simp] theorem exc_nonneg (a b : α) : 0 ≤ exc a b := sub_nonneg.2 (rk_mono le_sup_right)
theorem excess_le_rk₂ (a b : α) : exc a b ≤ rk a := by simp [excess_eq_rank_sub_rank_inf₂]
theorem excess_of_ge₂ (h : b ≤ a) : exc a b = rk a - rk b := by simp [exc, h]
theorem excess_swap₂ (a b : α) : exc b a = exc a b + rk b - rk a := by simp [exc, sup_comm]
theorem rk_le_rk_add_excess (a b : α) : rk a ≤ rk b + exc a b := by linarith [excess_swap₂ a b, exc_nonneg b a]
@[simp] theorem excess_bot₂ (a : α) : exc a ⊥ = rk a := by simp [exc]
@[simp] theorem excess_self₃ (a : α) : exc a a = 0 := by simp [exc]

@[simp] theorem excess_eq_zero₂ : exc a b = 0 ↔ a ≤ b :=
  ⟨fun h => sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right (sub_eq_zero.1 h).le).symm, fun h => by simp [exc, h]⟩

@[gcongr] theorem excess_mono₃ (h : a ≤ c) (h' : d ≤ b) : exc a b ≤ exc c d :=
  calc exc a b ≤ exc c b := by unfold exc; gcongr
    _ ≤ exc c d := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr

theorem excess_triangle₄ (a b c : α) : exc a c ≤ exc a b + exc b c := by
  have h := excess_mono₃ (le_refl a) (le_sup_left : b ≤ b ⊔ c)
  have := rk_mono (sup_le_sup_left (le_sup_right : c ≤ b ⊔ c) a)
  unfold exc at *; linarith

theorem excess_sup_right_le (a b c : α) : exc (a ⊔ c) (b ⊔ c) ≤ exc a b := by
  refine le_trans (le_of_eq ?_) (excess_mono₃ (le_refl a) (le_sup_left : b ≤ b ⊔ c))
  unfold exc; congr 2; order

theorem excess_inf_right_le (a b c : α) : exc (a ⊓ c) (b ⊓ c) ≤ exc a b := by
  refine le_trans (le_of_eq ?_) (excess_mono₃ (inf_le_left : a ⊓ c ≤ a) (le_refl b))
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order

theorem excess_sup_sup (a b c d : α) : exc (a ⊔ b) (c ⊔ d) ≤ exc a c + exc b d :=
  (excess_triangle₄ _ (c ⊔ b) _).trans (add_le_add (excess_sup_right_le ..) (by simpa only [sup_comm c] using excess_sup_right_le b d c))

theorem excess_inf_inf (a b c d : α) : exc (a ⊓ b) (c ⊓ d) ≤ exc a c + exc b d :=
  (excess_triangle₄ _ (c ⊓ b) _).trans (add_le_add (excess_inf_right_le ..) (by simpa only [inf_comm c] using excess_inf_right_le b d c))

theorem excess_sup_le₂ (a b c : α) : exc (a ⊔ b) c ≤ exc a c + exc b c := by simpa using excess_sup_sup a b c c
theorem excess_inf_le₂ (a b c : α) : exc a (b ⊓ c) ≤ exc a b + exc a c := by simpa using excess_inf_inf a a b c

instance (priority := 50) RankLattice.metric : MetricSpace α where
  dist a b := exc a b + exc b a
  dist_self := by simp
  dist_comm _ _ := add_comm ..
  dist_triangle a b c := by linarith [excess_triangle₄ a b c, excess_triangle₄ c b a]
  eq_of_dist_eq_zero {a b} h := by
    rw [add_eq_zero_iff_of_nonneg (by simp) (by simp), excess_eq_zero₂, excess_eq_zero₂] at h; exact h.1.antisymm h.2

theorem dist_eq_excess_add_excess (a b : α) : dist a b = exc a b + exc b a := rfl
theorem dist_eq_rk (a b : α) : dist a b = rk (a ⊔ b) - rk (a ⊓ b) := by rw [dist_eq_excess_add_excess, exc, excess_eq_rank_sub_rank_inf₂, inf_comm]; ring
theorem dist_eq_two_mul_excess (a b : α) : dist a b = 2 * exc a b + rk b - rk a := by rw [dist_eq_excess_add_excess, excess_swap₂ a b]; ring
theorem dist_of_le (h : a ≤ b) : dist a b = rk b - rk a := by simp [dist_eq_rk, h]
theorem excess_le_dist₂ (a b : α) : exc a b ≤ dist a b := by simp [dist_eq_excess_add_excess]

theorem abs_rk_sub_le (a b : α) : |rk a - rk b| ≤ dist a b := by
  rw [abs_le, dist_eq_excess_add_excess]; constructor <;> linarith [excess_swap₂ a b, exc_nonneg a b, exc_nonneg b a]

theorem dist_sup_sup (a b c d : α) : dist (a ⊔ b) (c ⊔ d) ≤ dist a c + dist b d := by
  simp only [dist_eq_excess_add_excess]; linarith [excess_sup_sup a b c d, excess_sup_sup c d a b]

theorem dist_inf_inf (a b c d : α) : dist (a ⊓ b) (c ⊓ d) ≤ dist a c + dist b d := by
  simp only [dist_eq_excess_add_excess]; linarith [excess_inf_inf a b c d, excess_inf_inf c d a b]

theorem lipschitz_rk : LipschitzWith 1 (rk : α → ℝ) := .mk_one abs_rk_sub_le
@[fun_prop] theorem continuous_rk : Continuous (rk : α → ℝ) := lipschitz_rk.continuous

private theorem continuous_two {f : α → α → α} (h : ∀ a b c d, dist (f a b) (f c d) ≤ dist a c + dist b d) :
    Continuous fun p : α × α => f p.1 p.2 :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (h ..).trans <| by
    rw [Prod.dist_eq]; push_cast; linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]).continuous

instance (priority := 50) instTopologicalLattice_gaussianModel : TopologicalLattice α where
  continuous_inf := continuous_two dist_inf_inf
  continuous_sup := continuous_two dist_sup_sup

@[fun_prop] theorem continuous_excess₃ {T : Type*} [TopologicalSpace T] {f g : T → α} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => exc (f t) (g t) := (continuous_rk.comp (hf.sup hg)).sub (continuous_rk.comp hg)

instance (priority := 50) instOrderClosedTopology_gaussianModel : OrderClosedTopology α :=
  ⟨by simpa using isClosed_eq (continuous_excess₃ (α := α) continuous_fst continuous_snd) (continuous_const (y := 0))⟩

theorem RankLattice.isModular : IsModularLattice α where
  sup_inf_le_assoc_of_le {a} b {c} h := by
    refine (eq_of_le_of_rk_le (by order) ?_).ge
    have h1 := rk_sup_add_inf (a ⊔ b) c
    have h2 := rk_sup_add_inf a (b ⊓ c)
    rw [show a ⊔ b ⊔ c = b ⊔ c by order] at h1
    rw [show a ⊓ (b ⊓ c) = a ⊓ b by order] at h2
    linarith [rk_sup_add_inf a b, rk_sup_add_inf b c]

end GaussianFoundations
