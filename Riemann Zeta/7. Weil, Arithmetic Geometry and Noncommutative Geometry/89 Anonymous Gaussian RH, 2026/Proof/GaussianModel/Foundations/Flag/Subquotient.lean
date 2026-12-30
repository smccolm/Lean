-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.Sum

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
/-- Structure for subquotient with fields `val`, `ge`, `le`. See `Flag.rk_induce`. -/
@[ext] structure Between (A B : α) where
  /-- Field of `Between` used by `Flag.Between.val_inf`, `Flag.Between.val_sup`. -/
  val : α
  ge : A ⊓ B ≤ val
  le : val ≤ B

namespace Between
variable {A B : α}

instance : PartialOrder (Between A B) := .lift val fun _ _ => Between.ext

instance : Lattice (Between A B) where
  inf X Y := ⟨X.1 ⊓ Y.1, le_inf X.ge Y.ge, inf_le_of_left_le X.le⟩
  sup X Y := ⟨X.1 ⊔ Y.1, le_sup_of_le_left X.ge, sup_le X.le Y.le⟩
  inf_le_left _ _ := inf_le_left (α := α)
  inf_le_right _ _ := inf_le_right (α := α)
  le_inf _ _ _ := le_inf (α := α)
  le_sup_left _ _ := le_sup_left (α := α)
  le_sup_right _ _ := le_sup_right (α := α)
  sup_le _ _ _ := sup_le (α := α)

instance : BoundedOrder (Between A B) where
  bot := ⟨A ⊓ B, le_rfl, inf_le_right⟩
  top := ⟨B, inf_le_right, le_rfl⟩
  bot_le := ge
  le_top := le

omit [BoundedOrder α] [RankLattice α] in
theorem le_def {X Y : Between A B} : X ≤ Y ↔ X.1 ≤ Y.1 := .rfl
omit [BoundedOrder α] [RankLattice α] in
@[simp] theorem val_inf (X Y : Between A B) : (X ⊓ Y).1 = X.1 ⊓ Y.1 := rfl
omit [BoundedOrder α] [RankLattice α] in
@[simp] theorem val_sup (X Y : Between A B) : (X ⊔ Y).1 = X.1 ⊔ Y.1 := rfl
omit [BoundedOrder α] [RankLattice α] in
@[simp] theorem val_bot : (⊥ : Between A B).1 = A ⊓ B := rfl
omit [BoundedOrder α] [RankLattice α] in
@[simp] theorem val_top : (⊤ : Between A B).1 = B := rfl

instance : RankLattice (Between A B) where
  rk X := rk X.1 - rk (A ⊓ B)
  rk_bot := by simp
  rk_sup_add_inf X Y := by simp only [val_inf, val_sup]; linarith [rk_sup_add_inf X.1 Y.1]
  rk_strictMono X Y h := sub_lt_sub_right (rk_strictMono (α := α) h) _

theorem rk_def (X : Between A B) : rk X = rk X.1 - rk (A ⊓ B) := rfl
theorem isometry : Isometry (val : Between A B → α) := .of_dist_eq fun X Y => by simp [dist_eq_rk, rk_def]

instance instCompleteSpace [CompleteSpace α] : CompleteSpace (Between A B) := isometry.isUniformInducing.completeSpace <| IsClosed.isComplete <| by
  convert isClosed_Icc (a := A ⊓ B) (b := B)
  exact Set.ext fun X => ⟨fun ⟨Y, e⟩ => e ▸ ⟨Y.ge, Y.le⟩, fun h => ⟨⟨X, h.1, h.2⟩, rfl⟩⟩

end Between

theorem rk_induced (A B X : α) : rk (X ⊓ B ⊔ A ⊓ B) - rk (A ⊓ B) = rk (X ⊓ B) - rk (X ⊓ (A ⊓ B)) := by
  rw [← exc, excess_eq_rank_sub_rank_inf₂]; congr 2; order

/-- Construction for subquotient used in `Flag.Map.coe_ofQuot`, `Flag.induce`. -/
def Map.ofQuot (f : α → β) (mono : Monotone f) (top : f ⊤ = ⊤) (A B : α) {w : ℝ} (pos : 0 < w)
    (h : ∀ X, w * rk (f X) = rk (X ⊓ B) - rk (X ⊓ A)) : Map α β :=
  ⟨f, mono, by simpa [pos.ne'] using h ⊥, top, w⁻¹, fun a b l => by
    have := rectangle l (le_top (a := B)); simp only [inf_top_eq] at this
    rw [le_inv_mul_iff₀ pos]; linarith [h a, h b, rk_mono (inf_le_inf_right A l)]⟩

@[simp] theorem Map.coe_ofQuot (f : α → β) (a b A B) {w : ℝ} (c : 0 < w) (d) : ⇑(Map.ofQuot f a b A B c d) = f := rfl

/-- Construction for subquotient used in `Flag.rk_induce`, `Flag.val_induce`. -/
def induce (A B : α) : Map α (Between A B) :=
  .ofQuot (fun X => ⟨X ⊓ B ⊔ A ⊓ B, le_sup_right, by simp⟩) (fun X Y h => sup_le_sup_right (inf_le_inf_right B h) _) (by ext; simp)
    (A ⊓ B) B one_pos fun X => (one_mul _).trans (rk_induced A B X)

@[simp] theorem val_induce (A B X : α) : (induce A B X).1 = X ⊓ B ⊔ A ⊓ B := rfl
theorem rk_induce {A B : α} (h : A ≤ B) (X : α) : rk (induce A B X) = rk (X ⊓ B) - rk (X ⊓ A) :=
  (rk_induced A B X).trans (by rw [inf_eq_left.2 h])
theorem induce_bot_inf (B X Y : α) : induce ⊥ B (X ⊓ Y) = induce ⊥ B X ⊓ induce ⊥ B Y := by ext; simp; order

/-- Conditions for subquotient with fields `le`, `pos`, `rk_eq`, `sup`. See `Flag.Map.IsQuot.map_add`. -/
structure Map.IsQuot (f : Map α β) (A B : α) (w : ℝ) : Prop where
  le : A ≤ B
  pos : 0 < w
  rk_eq (X) : w * rk (f X) = rk (X ⊓ B) - rk (X ⊓ A)
  sup (X Y) : X ≤ B → Y ≤ B → f (X ⊔ Y) = f X ⊔ f Y

theorem isQuot_induce {A B : α} (h : A ≤ B) : (induce A B).IsQuot A B 1 :=
  ⟨h, one_pos, by simp [rk_induce h], fun X Y a b => by ext; simp [a, b]; order⟩

theorem mean_map_eq {f : Map α β} {A B : α} {w : ℝ} (h : ∀ X, w * rk (f X) = rk (X ⊓ B) - rk (X ⊓ A)) (y : Flag α) :
    w * (y.map f).mean = y.meanOn B - y.meanOn A :=
  ((y.map f).integrates_mean.mul w).unique ((y.integrates_meanOn B).sub (y.integrates_meanOn A)) fun t => by
    have := h ⊤; simp only [f.top, top_inf_eq] at this
    rw [map_apply]; split_ifs <;> linarith [h (y t)]

theorem mean_induce {A B : α} (h : A ≤ B) (y : Flag α) : (y.map (induce A B)).mean = y.meanOn B - y.meanOn A := by
  simpa using mean_map_eq (isQuot_induce h).rk_eq y

theorem grades_chain {W : ℕ → α} (h : Monotone W) {n : ℕ} (bot : W 0 = ⊥) (top : W n = ⊤) :
    Grades (Finset.range n) (fun _ => 1) fun i => induce (W i) (W (i + 1)) :=
  ⟨fun _ => zero_le_one, fun X => by
    simp only [one_mul, rk_induce (h (Nat.le_succ _))]; rw [Finset.sum_range_sub fun i => rk (X ⊓ W i)]; simp [bot, top]⟩

variable [CompleteSpace α] (y y' z z' : Flag α)

theorem le_meanOn_add (Z : α) : y.meanOn Z + y'.meanOn Z ≤ (y + y').meanOn Z := by
  simpa [mean_induce] using mean_mono (le_map_add (y := y) (z := y') fun _ _ => induce_bot_inf Z ..)

variable {y z} in
theorem Map.IsQuot.map_add [CompleteSpace β] {f : Map α β} {A B : α} {w : ℝ} (h : f.IsQuot A B w)
    (a : (y + z).meanOn A = y.meanOn A + z.meanOn A) (b : (y + z).meanOn B = y.meanOn B + z.meanOn B) : (y + z).map f = y.map f + z.map f := by
  have e X : f (X ⊓ B) = f X := eq_of_le_of_rk_le (f.mono inf_le_left) (le_of_mul_le_mul_left (by simp [h.rk_eq, inf_assoc, h.le]) h.pos)
  let g : Map (Between ⊥ B) β := ⟨fun X => f X.1, fun _ _ l => f.mono l, by simp, by simpa using e ⊤,
    f.bound'.imp fun C hC X Y l => by simp only [Between.rk_def, sub_sub_sub_cancel_right]; exact hC _ _ l⟩
  have e' (y : Flag α) : (y.map (induce ⊥ B)).map g = y.map f := ext fun t => show f (y t ⊓ B ⊔ ⊥ ⊓ B) = _ by simp [e]
  have s := eq_of_le_of_mean_le (le_map_add (y := y) (z := z) fun _ _ => induce_bot_inf B ..) (by simp [mean_induce, b])
  have l := map_add_le (y := y.map (induce ⊥ B)) (z := z.map (induce ⊥ B)) (f := g) fun _ _ => h.sup _ _ (Between.le _) (Between.le _)
  rw [s, e', e', e'] at l
  refine eq_of_le_of_mean_le l (le_of_mul_le_mul_left ?_ h.pos)
  simp only [mean_add, mul_add, mean_map_eq h.rk_eq]; linarith

theorem integrates_pair_add : Integrates (fun t => (y + y').meanOn (z t) - (y.meanOn (z t) + y'.meanOn (z t)))
    (pair (y + y') z - (pair y z + pair y' z)) :=
  ((integrates_pair (y + y') z).sub ((integrates_pair y z).add (integrates_pair y' z))).congr (fun t => by rw [mean_add]; split_ifs <;> ring) rfl

theorem le_pair_add_left : pair y z + pair y' z ≤ pair (y + y') z :=
  sub_nonneg.1 (Integrates.zero.le (integrates_pair_add y y' z) fun _ => sub_nonneg.2 (le_meanOn_add ..))

theorem le_pair_add_right : pair y z + pair y z' ≤ pair y (z + z') := by simpa only [pair_comm y] using le_pair_add_left z z' y

theorem quadrilateral_add (a b c d : Flag α) :
    d2 (a + c) (b + d) ^ 2 ≤ d2 a b ^ 2 + d2 b c ^ 2 + d2 c d ^ 2 + d2 d a ^ 2 - d2 a c ^ 2 - d2 b d ^ 2 := by
  simp only [d2_sq, Flag.norm_add_sq]
  linarith [le_pair_add_left a c (b + d), le_pair_add_right a b d, le_pair_add_right c b d, pair_comm b c, pair_comm a d]

theorem pair_add_self : pair (y + z) y = ‖y‖ ^ 2 + pair y z := by
  linarith [le_pair_add_right (y + z) y z, le_pair_add_left y z y, le_pair_add_left y z z, pair_comm y z, y.norm_add_sq z,
    pair_self y, pair_self z, pair_self (y + z)]

@[simp] theorem d2_add_self : d2 (y + z) y = ‖z‖ := by
  rw [← sq_eq_sq₀ (by simp) (by simp), d2_sq, pair_add_self, Flag.norm_add_sq]; ring

theorem d2_add_le : d2 (y + z) (y' + z) ≤ d2 y y' := by
  refine le_of_sq_le_sq ?_ (by simp)
  simp only [d2_sq, Flag.norm_add_sq]
  linarith [le_pair_add_left y z (y' + z), le_pair_add_right y y' z, le_pair_add_right z y' z, pair_comm z y', pair_self z]

variable {y y' z}

theorem pair_add_pair_nonpos (h : y + y' = 0) (z : Flag α) : pair y z + pair y' z ≤ 0 := by simpa [h] using le_pair_add_left y y' z
theorem meanOn_add_meanOn_nonpos (h : y + y' = 0) (Z : α) : y.meanOn Z + y'.meanOn Z ≤ 0 := by simpa [h] using le_meanOn_add y y' Z

end GaussianFoundations.Flag
