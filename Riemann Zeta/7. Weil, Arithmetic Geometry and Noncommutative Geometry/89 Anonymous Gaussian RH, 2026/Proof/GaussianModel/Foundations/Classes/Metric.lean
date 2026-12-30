import GaussianModel.Foundations.Classes.DirectSums
import GaussianModel.Foundations.LinearAlgebra.Homomorphisms

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology

section lattice
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (s : Finset β) (a b : β → α)

theorem exc_finsetSup_le_sum : exc (s.sup a) (s.sup b) ≤ ∑ i ∈ s, exc (a i) (b i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h => simp only [Finset.sup_cons, Finset.sum_cons]; grw [excess_sup_sup, h]
theorem exc_finsetInf_le_sum₂ : exc (s.inf a) (s.inf b) ≤ ∑ i ∈ s, exc (a i) (b i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h => simp only [Finset.inf_cons, Finset.sum_cons]; grw [excess_inf_inf, h]
theorem dist_finsetSup : dist (s.sup a) (s.sup b) ≤ ∑ i ∈ s, dist (a i) (b i) := by
  simp only [dist_eq_excess_add_excess, Finset.sum_add_distrib]; exact add_le_add (exc_finsetSup_le_sum ..) (exc_finsetSup_le_sum ..)
theorem dist_finsetInf : dist (s.inf a) (s.inf b) ≤ ∑ i ∈ s, dist (a i) (b i) := by
  simp only [dist_eq_excess_add_excess, Finset.sum_add_distrib]; exact add_le_add (exc_finsetInf_le_sum₂ ..) (exc_finsetInf_le_sum₂ ..)
@[simp] theorem dist_bot (a : α) : dist a ⊥ = rk a := by simp [dist_eq_rk]
@[simp] theorem bot_dist (a : α) : dist ⊥ a = rk a := by simp [dist_eq_rk]
theorem rk_inf_eq_dist (a b : α) : rk (a ⊓ b) = (rk a + rk b - dist a b) / 2 := by rw [dist_eq_rk]; linarith [rk_sup_add_inf a b]
theorem rk_sup_eq_dist (a b : α) : rk (a ⊔ b) = (rk a + rk b + dist a b) / 2 := by rw [dist_eq_rk]; linarith [rk_sup_add_inf a b]

end lattice

variable {L : Lin} [Ranked L] {ι κ α : Type} [Finite ι] [Finite κ]

section
variable (X X' : L.Sub ι) (Y Y' : L.Sub κ) (Q Q' : L.Sub Unit)

@[simp] theorem excess_reindex (e : ι ≃ κ) : exc (X.reindex e) (X'.reindex e) = exc X X' := by simp [exc, ← reindex_sup]
@[simp] theorem excess_prod₂ : exc (X.prod Y) (X'.prod Y') = exc X X' + exc Y Y' := by
  rw [exc, ← Lin.Sub.prod_sup]; simp only [rk_prod, exc]; ring
@[simp] theorem excess_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (X Y : ∀ a, L.Sub (ι a)) :
    exc (sigma X) (sigma Y) = ∑ a, exc (X a) (Y a) := by simp [exc, ← sigma_sup]
@[simp] theorem excess_pi₂ [Fintype α] (X Y : α → L.Sub ι) : exc (pi X) (pi Y) = ∑ a, exc (X a) (Y a) := by simp [exc, ← pi_sup]
@[simp] theorem excess_left₂ : exc (X.left κ) (X'.left κ) = Nat.card κ * exc X X' := by simp [exc, ← left_sup, mul_sub]
@[simp] theorem excess_right₃ : exc (X.right κ) (X'.right κ) = Nat.card κ * exc X X' := by simp [exc, ← right_sup, mul_sub]
@[simp] theorem excess_pow : exc (Q.pow κ) (Q'.pow κ) = Nat.card κ * exc Q Q' := by simp [exc, ← Lin.Sub.pow_sup, mul_sub]
theorem excess_inter_le_sum [Fintype α] (X Y : α → L.Sub ι) : exc (inter X) (inter Y) ≤ ∑ a, exc (X a) (Y a) := by
  simpa only [inter_eq_inf] using exc_finsetInf_le_sum₂ _ X Y
theorem excess_tens_le_card : exc (X.tens Y) (X'.tens Y') ≤ Nat.card κ * exc X X' + Nat.card ι * exc Y Y' :=
  (excess_inf_inf ..).trans (by simp)

@[simp] theorem dist_reindex (e : ι ≃ κ) : dist (X.reindex e) (X'.reindex e) = dist X X' := by simp [dist_eq_excess_add_excess]
@[simp] theorem dist_prod : dist (X.prod Y) (X'.prod Y') = dist X X' + dist Y Y' := by simp [dist_eq_excess_add_excess]; ring
@[simp] theorem dist_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (X Y : ∀ a, L.Sub (ι a)) :
    dist (sigma X) (sigma Y) = ∑ a, dist (X a) (Y a) := by simp [dist_eq_excess_add_excess, Finset.sum_add_distrib]
@[simp] theorem dist_pi [Fintype α] (X Y : α → L.Sub ι) : dist (pi X) (pi Y) = ∑ a, dist (X a) (Y a) := by
  simp [dist_eq_excess_add_excess, Finset.sum_add_distrib]
@[simp] theorem dist_left : dist (X.left κ) (X'.left κ) = Nat.card κ * dist X X' := by simp [dist_eq_excess_add_excess, mul_add]
@[simp] theorem dist_right : dist (X.right κ) (X'.right κ) = Nat.card κ * dist X X' := by simp [dist_eq_excess_add_excess, mul_add]
@[simp] theorem dist_pow : dist (Q.pow κ) (Q'.pow κ) = Nat.card κ * dist Q Q' := by simp [dist_eq_excess_add_excess, mul_add]
theorem dist_inter [Fintype α] (X Y : α → L.Sub ι) : dist (inter X) (inter Y) ≤ ∑ a, dist (X a) (Y a) := by
  simpa only [inter_eq_inf] using dist_finsetInf _ X Y
theorem dist_tens_le_card : dist (X.tens Y) (X'.tens Y') ≤ Nat.card κ * dist X X' + Nat.card ι * dist Y Y' :=
  (dist_inf_inf ..).trans (by simp)

theorem rk_eq_card {X : L.Sub ι} : rk X = Nat.card ι ↔ X = ⊤ := ⟨fun h => eq_of_le_of_rk_le le_top (by simp [h]), fun h => by simp [h]⟩

end

namespace Lin.Sub
variable [Finite α] {T : Type*} {X : T → L.Sub ι} {Y : T → L.Sub κ}

section
variable [TopologicalSpace T]

@[fun_prop] theorem continuous_reindex (e : ι ≃ κ) : Continuous (reindex (L := L) e) := continuous_comap _
@[fun_prop] theorem continuous_prod (h : Continuous X) (h' : Continuous Y) : Continuous fun t => (X t).prod (Y t) := by unfold prod; fun_prop
@[fun_prop] theorem continuous_inter : Continuous (inter : (α → L.Sub ι) → _) := .finset_inf_apply fun a _ => continuous_apply a
@[fun_prop] theorem continuous_piSub : Continuous (pi : (α → L.Sub ι) → _) := by unfold pi; fun_prop
@[fun_prop] theorem continuous_sigmaSub {ι : α → Type} [∀ a, Finite (ι a)] : Continuous (sigma : (∀ a, L.Sub (ι a)) → _) := by
  unfold sigma; fun_prop
@[fun_prop] theorem continuous_left : Continuous (left κ : L.Sub ι → _) := by unfold left; fun_prop
@[fun_prop] theorem continuous_right : Continuous (right κ : L.Sub ι → _) := by unfold right; fun_prop
@[fun_prop] theorem continuous_powSub : Continuous (pow κ : L.Sub Unit → _) := by unfold pow; fun_prop
@[fun_prop] theorem continuous_tens (h : Continuous X) (h' : Continuous Y) : Continuous fun t => (X t).tens (Y t) := by unfold tens; fun_prop

end

variable {l : Filter T} {X₀ : L.Sub ι} {Y₀ : L.Sub κ}

theorem tendsto_mapSub (f : Mat ι κ) (h : Tendsto X l (𝓝 X₀)) : Tendsto (fun t => (X t).map f) l (𝓝 (X₀.map f)) :=
  ((continuous_map f).tendsto _).comp h
theorem tendsto_comapSub (f : Mat κ ι) (h : Tendsto X l (𝓝 X₀)) : Tendsto (fun t => (X t).comap f) l (𝓝 (X₀.comap f)) :=
  ((continuous_comap f).tendsto _).comp h
theorem tendsto_prod (h : Tendsto X l (𝓝 X₀)) (h' : Tendsto Y l (𝓝 Y₀)) : Tendsto (fun t => (X t).prod (Y t)) l (𝓝 (X₀.prod Y₀)) :=
  (tendsto_comapSub _ h).inf_nhds (tendsto_comapSub _ h')
theorem tendsto_inter {X : T → α → L.Sub ι} {X₀ : α → L.Sub ι} (h : ∀ a, Tendsto (X · a) l (𝓝 (X₀ a))) :
    Tendsto (fun t => inter (X t)) l (𝓝 (inter X₀)) := (continuous_inter.tendsto _).comp (tendsto_pi_nhds.2 h)
theorem tendsto_piSub {X : T → α → L.Sub ι} {X₀ : α → L.Sub ι} (h : ∀ a, Tendsto (X · a) l (𝓝 (X₀ a))) :
    Tendsto (fun t => pi (X t)) l (𝓝 (pi X₀)) := tendsto_inter fun a => tendsto_comapSub _ (h a)
theorem tendsto_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : T → ∀ a, L.Sub (ι a)} {X₀ : ∀ a, L.Sub (ι a)}
    (h : ∀ a, Tendsto (X · a) l (𝓝 (X₀ a))) : Tendsto (fun t => sigma (X t)) l (𝓝 (sigma X₀)) := tendsto_inter fun a => tendsto_comapSub _ (h a)
theorem tendsto_left (h : Tendsto X l (𝓝 X₀)) : Tendsto (fun t => (X t).left κ) l (𝓝 (X₀.left κ)) := (continuous_left.tendsto _).comp h
theorem tendsto_right (h : Tendsto X l (𝓝 X₀)) : Tendsto (fun t => (X t).right κ) l (𝓝 (X₀.right κ)) := (continuous_right.tendsto _).comp h
theorem tendsto_powSub {Q : T → L.Sub Unit} {Q₀} (h : Tendsto Q l (𝓝 Q₀)) : Tendsto (fun t => (Q t).pow κ) l (𝓝 (Q₀.pow κ)) :=
  (continuous_powSub.tendsto _).comp h
theorem tendsto_tens (h : Tendsto X l (𝓝 X₀)) (h' : Tendsto Y l (𝓝 Y₀)) : Tendsto (fun t => (X t).tens (Y t)) l (𝓝 (X₀.tens Y₀)) :=
  (tendsto_left h).inf_nhds (tendsto_right h')

end Lin.Sub
end GaussianFoundations
