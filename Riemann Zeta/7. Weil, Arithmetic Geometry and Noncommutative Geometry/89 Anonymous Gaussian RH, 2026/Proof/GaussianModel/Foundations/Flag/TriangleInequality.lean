-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.Subquotient

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable (α) in
/-- `UniformSpace.Completion α`, as used in `Flag.Compl.isEmb`, `Flag.Compl.emb`. -/
def Compl := UniformSpace.Completion α

namespace Compl
open UniformSpace

theorem uniform {f : α → α → α} (h : ∀ a b c d, dist (f a b) (f c d) ≤ dist a c + dist b d) : UniformContinuous₂ f :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (h ..).trans <| by
    rw [Prod.dist_eq]; push_cast; linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]).uniformContinuous

/-- `Completion.map₂ (· ⊔ ·)`, as used in `Flag.Compl.join_coe`, `Flag.Compl.continuous_join`. -/
def join : Completion α → Completion α → Completion α := Completion.map₂ (· ⊔ ·)
/-- `Completion.map₂ (· ⊓ ·)`, as used in `Flag.Compl.meet_coe`, `Flag.Compl.continuous_meet`. -/
def meet : Completion α → Completion α → Completion α := Completion.map₂ (· ⊓ ·)
/-- `Completion.extension rk`, as used in `Flag.Compl.ranks`, `Flag.Compl.rank_coe`. -/
def rank : Completion α → ℝ := Completion.extension rk

@[simp] theorem join_coe (a b : α) : join (a : Completion α) b = ↑(a ⊔ b) := Completion.map₂_coe_coe _ _ _ (uniform dist_sup_sup)
@[simp] theorem meet_coe (a b : α) : meet (a : Completion α) b = ↑(a ⊓ b) := Completion.map₂_coe_coe _ _ _ (uniform dist_inf_inf)
@[simp] theorem rank_coe (a : α) : rank (a : Completion α) = rk a := Completion.extension_coe lipschitz_rk.uniformContinuous a

variable {T : Type*} [TopologicalSpace T] {f g : T → Completion α}

@[fun_prop] theorem continuous_join (h : Continuous f) (h' : Continuous g) : Continuous fun t => join (f t) (g t) := Completion.continuous_map₂ h h'
@[fun_prop] theorem continuous_meet (h : Continuous f) (h' : Continuous g) : Continuous fun t => meet (f t) (g t) := Completion.continuous_map₂ h h'
@[fun_prop] theorem continuous_rank : Continuous (rank (α := α)) := Completion.continuous_extension

theorem laws (a b c : Completion α) : join a b = join b a ∧ join (join a b) c = join a (join b c) ∧ meet a b = meet b a ∧
    meet (meet a b) c = meet a (meet b c) ∧ join a (meet a b) = a ∧ meet a (join a b) = a := by
  induction a, b, c using Completion.induction_on₃ with
  | hp => (repeat' apply IsClosed.and) <;> exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b c => simp only [join_coe, meet_coe, Completion.coe_inj]; and_intros <;> order

theorem ranks (a b : Completion α) : rank (join a b) + rank (meet a b) = rank a + rank b ∧ dist a b = rank (join a b) - rank (meet a b) ∧
    join ↑(⊥ : α) a = a ∧ join a ↑(⊤ : α) = ↑(⊤ : α) := by
  induction a, b using Completion.induction_on₂ with
  | hp => (repeat' apply IsClosed.and) <;> exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b => simp [rk_sup_add_inf, dist_eq_rk]

instance : Lattice (Compl α) := @Lattice.mk' (Completion α) ⟨join⟩ ⟨meet⟩ (fun a b => (laws a b a).1) (fun a b c => (laws a b c).2.1)
  (fun a b => (laws a b a).2.2.1) (fun a b c => (laws a b c).2.2.2.1) (fun a b => (laws a b a).2.2.2.2.1) fun a b => (laws a b a).2.2.2.2.2

instance : BoundedOrder (Compl α) where
  bot := ((⊥ : α) : Completion α)
  top := ((⊤ : α) : Completion α)
  bot_le a := (ranks a a).2.2.1
  le_top a := (ranks a a).2.2.2

instance : RankLattice (Compl α) where
  rk := rank
  rk_bot := (rank_coe _).trans rk_bot
  rk_sup_add_inf a b := (ranks a b).1
  rk_strictMono a b h := by
    have : 0 < rank (a ⊔ b : Compl α) - rank (a ⊓ b : Compl α) := ((dist_pos (γ := Completion α)).2 h.ne).trans_eq (ranks a b).2.1
    rwa [sup_eq_right.2 h.le, inf_eq_left.2 h.le, sub_pos] at this

instance instCompleteSpace : CompleteSpace (Compl α) :=
  IsometryEquiv.completeSpace (α := Compl α) (β := Completion α) ⟨.refl _, .of_dist_eq fun a b => (ranks a b).2.1.trans (dist_eq_rk a b).symm⟩

/-- Construction for triangle inequality used in `Flag.Compl.isEmb`. -/
def emb : Map α (Compl α) := .ofRk (fun a => (a : Completion α)) (fun a b h => (join_coe a b).trans (by rw [sup_eq_right.2 h])) rfl rank_coe
theorem isEmb : (emb (α := α)).IsEmb := ⟨⟨rank_coe⟩, fun a b => (meet_coe a b).symm⟩

end Compl

variable (x y z : Flag α)

theorem gram_nonneg {a b c : ℝ} (h : a * b ≤ 0) :
    0 ≤ a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + c ^ 2 * ‖z‖ ^ 2 + 2 * (a * b * pair x y + a * c * pair x z + b * c * pair y z) := by
  have key (x y z : Flag α) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      0 ≤ a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + c ^ 2 * ‖z‖ ^ 2 + 2 * (a * b * pair x y - a * c * pair x z - b * c * pair y z) := by
    have h1 := le_pair_add_left (a • x.map Compl.emb) (b • y.map Compl.emb) (c • z.map Compl.emb)
    have h2 := sq_nonneg (d2 (a • x.map Compl.emb + b • y.map Compl.emb) (c • z.map Compl.emb))
    simp only [d2_sq, Flag.norm_add_sq, pair_smul_left, pair_smul_right, Flag.norm_smul, ha, hb, hc, Compl.isEmb.pair, Compl.isEmb.norm] at h1 h2
    linarith
  have n {t : ℝ} (h : t ≤ 0) : 0 ≤ -t := neg_nonneg.2 h
  have k1 := @key x z y; have k2 := @key y z x
  simp only [pair_comm z, pair_comm y x] at k1 k2
  obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := mul_nonpos_iff.1 h <;> obtain hc | hc := le_total 0 c
  · linarith [k1 ha hc (n hb)]
  · linarith [k2 (n hb) (n hc) ha]
  · linarith [k2 hb hc (n ha)]
  · linarith [k1 (n ha) (n hc) hb]

theorem abs_pair_sub_le : |pair x z - pair y z| ≤ d2 x y * ‖z‖ := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by simp) (by simp))
  rw [mul_pow, mul_comm, d2_sq]
  exact sq_le_of_quad fun t => by linarith [gram_nonneg x y z (a := -1) (b := 1) (c := t) (by simp)]

theorem d2_triangle : d2 x z ≤ d2 x y + d2 y z := by
  have : pair x y + pair y z - pair x z - ‖y‖ ^ 2 ≤ d2 x y * d2 y z := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by simp) (by simp))
    rw [mul_pow, d2_sq, d2_sq]
    refine sq_le_of_quad fun t => ?_
    obtain h | h := le_total 0 t
    · linarith [gram_nonneg x y z (a := -t) (b := 1 + t) (c := -1) (by nlinarith)]
    · have := gram_nonneg x z y (a := -t) (b := -1) (c := 1 + t) (by simpa)
      rw [pair_comm z] at this; linarith
  refine le_of_sq_le_sq ?_ (add_nonneg (by simp) (by simp))
  rw [add_sq]; simp only [d2_sq]; linarith

theorem abs_d2_sub_le : |d2 x z - d2 y z| ≤ d2 x y := by
  rw [abs_le]; constructor <;> linarith [d2_triangle x y z, d2_triangle y x z, d2_comm x y]

theorem quadrilateral (a b c d : Flag α) : d2 a c ^ 2 + d2 b d ^ 2 ≤ d2 a b ^ 2 + d2 b c ^ 2 + d2 c d ^ 2 + d2 d a ^ 2 := by
  have := (sq_nonneg _).trans (quadrilateral_add (a.map Compl.emb) (b.map Compl.emb) (c.map Compl.emb) (d.map Compl.emb))
  simp only [Compl.isEmb.d2] at this; linarith

@[simp] theorem norm_ind (Y : α) : ‖ind Y‖ = √(rk Y) := by rw [← Real.sqrt_sq (ind Y).norm_nonneg, ← pair_self, pair_ind]; simp
@[simp] theorem d2_ind (Y Z : α) : d2 (ind Y) (ind Z) = √(dist Y Z) := by
  rw [d2_eq]; congr 1; simp [dist_eq_rk]; linarith [rk_sup_add_inf Y Z]

theorem abs_meanOn_le (Z : α) : |y.meanOn Z| ≤ ‖y‖ * √(rk Z) := by simpa using abs_pair_le y (ind Z)
theorem abs_meanOn_sub_le (Y Z : α) : |y.meanOn Y - y.meanOn Z| ≤ √(dist Y Z) * ‖y‖ := by
  simpa [pair_comm _ y] using abs_pair_sub_le (ind Y) (ind Z) y

@[fun_prop] theorem continuous_meanOn : Continuous y.meanOn := continuous_iff_continuousAt.2 fun Z =>
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (y.abs_meanOn_sub_le · Z) (Continuous.tendsto' (by fun_prop) _ _ (by simp)))

end GaussianFoundations.Flag
