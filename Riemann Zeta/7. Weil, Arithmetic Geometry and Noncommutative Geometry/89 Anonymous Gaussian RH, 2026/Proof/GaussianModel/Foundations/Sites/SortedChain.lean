-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.LinearAlgebra.Lattice

namespace GaussianFoundations
open Finset
variable {α β σ : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β] {X Y : ℕ → α} {j r : ℕ} {a : α}

/-- Construction for sorted chain used in `sorted_le`, `le_sorted`. -/
def sorted (X : ℕ → α) : ℕ → ℕ → α
  | _, 0 => ⊤
  | 0, _ + 1 => ⊥
  | j + 1, r + 1 => sorted X j (r + 1) ⊔ sorted X j r ⊓ X j

@[simp] theorem sorted_zero (X : ℕ → α) (j) : sorted X j 0 = ⊤ := by simp [sorted]
@[simp] theorem sorted_nil (X : ℕ → α) (r) : sorted X 0 (r + 1) = ⊥ := by simp [sorted]
theorem sorted_succ (X : ℕ → α) (j r) : sorted X (j + 1) (r + 1) = sorted X j (r + 1) ⊔ sorted X j r ⊓ X j := by simp [sorted]

theorem sorted_eq_bot (X : ℕ → α) (h : j < r) : sorted X j r = ⊥ := by
  fun_induction sorted X j r <;> simp_all [Nat.le_of_lt]

theorem sorted_antitone (X : ℕ → α) (j) : Antitone (sorted X j) := by
  refine antitone_nat_of_succ_le ?_
  induction j with
  | zero => simp
  | succ j ih =>
    rintro (_ | r)
    · simp
    · rw [sorted_succ, sorted_succ]; exact sup_le_sup (ih _) (inf_le_inf_right _ (ih _))

theorem sorted_monotone (X : ℕ → α) (r) : Monotone (sorted X · r) := monotone_nat_of_le_succ fun j => by cases r <;> simp [sorted_succ]

theorem sorted_rel' (R : α → β → Prop) {Y : ℕ → β} (sup : ∀ {a b c d}, R a c → R b d → R (a ⊔ b) (c ⊔ d))
    (inf : ∀ {a b c d}, R a c → R b d → R (a ⊓ b) (c ⊓ d)) (h : ∀ i < j, R (X i) (Y i)) (h0 : 0 < r) (hr : r ≤ j) :
    R (sorted X j r) (sorted Y j r) := by
  induction j generalizing r with
  | zero => omega
  | succ j ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 h0
    replace ih r := @ih r fun i l => h i (by omega)
    have : R (sorted X j r ⊓ X j) (sorted Y j r ⊓ Y j) := by
      obtain rfl | p := r.eq_zero_or_pos
      · simpa using h j (by omega)
      · exact inf (ih r p (by omega)) (h j (by omega))
    rw [sorted_succ, sorted_succ]
    obtain l | l := lt_or_ge j (r + 1)
    · simpa [sorted_eq_bot, l]
    · exact sup (ih _ h0 l) this

theorem sorted_rel (R : α → β → Prop) {Y : ℕ → β} (top : R ⊤ ⊤) (bot : R ⊥ ⊥) (sup : ∀ {a b c d}, R a c → R b d → R (a ⊔ b) (c ⊔ d))
    (inf : ∀ {a b c d}, R a c → R b d → R (a ⊓ b) (c ⊓ d)) (h : ∀ i < j, R (X i) (Y i)) (r) : R (sorted X j r) (sorted Y j r) := by
  obtain rfl | p := r.eq_zero_or_pos
  · simpa
  obtain l | l := lt_or_ge j r
  · simpa [sorted_eq_bot, l]
  · exact sorted_rel' R sup inf h p l

theorem sorted_induction' (p : α → Prop) (sup : ∀ {a b}, p a → p b → p (a ⊔ b)) (inf : ∀ {a b}, p a → p b → p (a ⊓ b))
    (h : ∀ i < j, p (X i)) (h0 : 0 < r) (hr : r ≤ j) : p (sorted X j r) := sorted_rel' (fun a _ => p a) (Y := X) sup inf h h0 hr

theorem sorted_induction (p : α → Prop) (top : p ⊤) (bot : p ⊥) (sup : ∀ {a b}, p a → p b → p (a ⊔ b))
    (inf : ∀ {a b}, p a → p b → p (a ⊓ b)) (h : ∀ i < j, p (X i)) (r) : p (sorted X j r) :=
  sorted_rel (fun a _ => p a) (Y := X) top bot sup inf h r

theorem sorted_mono (h : ∀ i < j, X i ≤ Y i) (r) : sorted X j r ≤ sorted Y j r := sorted_rel (· ≤ ·) le_rfl le_rfl sup_le_sup inf_le_inf h r

theorem sorted_congr (h : ∀ i < j, X i = Y i) (r) : sorted X j r = sorted Y j r :=
  (sorted_mono (fun i l => (h i l).le) r).antisymm (sorted_mono (fun i l => (h i l).ge) r)

theorem sorted_one (X : ℕ → α) (j) : sorted X j 1 = (range j).sup X := by
  induction j <;> simp [sorted_succ, range_add_one, sup_comm, *]

theorem sorted_self (X : ℕ → α) (j) : sorted X j j = (range j).inf X := by
  induction j <;> simp [sorted_succ, sorted_eq_bot, range_add_one, inf_comm, *]

theorem sorted_le (h : ∀ i < j, X i ≤ a) (h0 : 0 < r) : sorted X j r ≤ a := (sorted_antitone X j h0).trans (by simpa [sorted_one])
theorem le_sorted (h : ∀ i < j, a ≤ X i) (hr : r ≤ j) : a ≤ sorted X j r := le_trans (by simpa [sorted_self]) (sorted_antitone X j hr)

theorem map_sorted (f : α → β) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (X : ℕ → α) (j r) : f (sorted X j r) = sorted (fun i => f (X i)) j r :=
  sorted_rel (f · = ·) top bot (by simp_all) (by simp_all) (fun _ _ => rfl) r

theorem _root_.GaloisConnection.l_sorted_le {l : α → β} {u : β → α} (gc : GaloisConnection l u) (X : ℕ → α) (j r) :
    l (sorted X j r) ≤ sorted (fun i => l (X i)) j r :=
  sorted_rel (l · ≤ ·) le_top gc.l_bot.le (fun h k => gc.l_sup.trans_le (sup_le_sup h k))
    (fun h k => (gc.monotone_l.map_inf_le ..).trans (inf_le_inf h k)) (fun _ _ => le_rfl) r

theorem sum_sorted_le (p : α → Prop) (f : α → ℝ) (sup : ∀ {a b}, p a → p b → p (a ⊔ b)) (inf : ∀ {a b}, p a → p b → p (a ⊓ b))
    (hf : ∀ {a b}, p a → p b → f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b) (h : ∀ i < j, p (X i)) :
    ∑ r ∈ range j, f (sorted X j (r + 1)) ≤ ∑ i ∈ range j, f (X i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h' i (l : i < j) := h i (by omega)
    have m r := @sorted_induction' _ _ _ X j r p sup inf h'
    have step : ∀ r ∈ range j, f (sorted X (j + 1) (r + 1)) + (f (sorted X j (r + 1) ⊓ X j) - f (sorted X j r ⊓ X j)) ≤
        f (sorted X j (r + 1)) := fun r hr => by
      rw [mem_range] at hr
      have := hf (b := sorted X j r ⊓ X j) (m (r + 1) (by omega) hr) (by
        obtain rfl | p := r.eq_zero_or_pos
        · simpa using h j (by omega)
        · exact inf (m r p hr.le) (h j (by omega)))
      rw [← inf_assoc, inf_eq_left.2 (sorted_antitone X j r.le_succ), ← sorted_succ] at this; linarith
    have := sum_le_sum step
    rw [sum_add_distrib, sum_range_sub fun r => f (sorted X j r ⊓ X j), sorted_zero, top_inf_eq] at this
    rw [sum_range_succ, sum_range_succ, sorted_succ, sorted_eq_bot X j.lt_add_one, bot_sup_eq]; linarith [ih h']

theorem sum_sorted (p : α → Prop) (f : α → ℝ) (sup : ∀ {a b}, p a → p b → p (a ⊔ b)) (inf : ∀ {a b}, p a → p b → p (a ⊓ b))
    (hf : ∀ {a b}, p a → p b → f (a ⊔ b) + f (a ⊓ b) = f a + f b) (h : ∀ i < j, p (X i)) :
    ∑ r ∈ range j, f (sorted X j (r + 1)) = ∑ i ∈ range j, f (X i) :=
  (sum_sorted_le p f sup inf (fun h k => (hf h k).le) h).antisymm <| by
    simpa using sum_sorted_le p (-f ·) sup inf (fun h k => by linarith [hf h k]) h

section
variable [RankLattice α] (X Y : ℕ → α) (j : ℕ)

theorem sum_rk_sorted : ∑ r ∈ range j, rk (sorted X j (r + 1)) = ∑ i ∈ range j, rk (X i) :=
  sum_sorted (fun _ => True) rk (by simp) (by simp) (fun _ _ => rk_sup_add_inf ..) (by simp)

theorem sum_excess_sorted_le₂ : ∑ r ∈ range j, exc (sorted X j (r + 1)) (sorted Y j (r + 1)) ≤ ∑ i ∈ range j, exc (X i) (Y i) := by
  simp only [exc, sum_sub_distrib, sum_rk_sorted]
  rw [← sum_rk_sorted fun i => X i ⊔ Y i]; gcongr
  exact sup_le (sorted_mono (by simp) _) (sorted_mono (by simp) _)

theorem sum_dist_sorted_le : ∑ r ∈ range j, dist (sorted X j (r + 1)) (sorted Y j (r + 1)) ≤ ∑ i ∈ range j, dist (X i) (Y i) := by
  simp only [dist_eq_excess_add_excess, sum_add_distrib]; exact add_le_add (sum_excess_sorted_le₂ ..) (sum_excess_sorted_le₂ ..)

end

/-- Construction for sorted chain used in `atLeast_one`, `atLeast_map`. -/
def atLeast (s : Finset σ) (X : σ → α) (k : ℕ) : α := (s.powersetCard k).sup fun t => t.inf X

variable {s t : Finset σ} {X Y : σ → α} {k : ℕ}

theorem atLeast_le_iff : atLeast s X k ≤ a ↔ ∀ t ⊆ s, #t = k → t.inf X ≤ a := by simp [atLeast]

theorem inf_le_atLeast (h : t ⊆ s) (hk : k ≤ #t) : t.inf X ≤ atLeast s X k :=
  let ⟨u, l, e⟩ := exists_subset_card_eq hk; (inf_mono l).trans (atLeast_le_iff.1 le_rfl u (l.trans h) e)

@[simp] theorem atLeast_zero : atLeast s X 0 = ⊤ := by simp [atLeast]
theorem atLeast_one : atLeast s X 1 = s.sup X := by simp [atLeast, powersetCard_one, Function.comp_def]
@[simp] theorem atLeast_card : atLeast s X #s = s.inf X := by simp [atLeast]
theorem atLeast_eq_bot (h : #s < k) : atLeast s X k = ⊥ := by simp [atLeast, powersetCard_eq_empty.2 h]
@[simp] theorem atLeast_empty : atLeast ∅ X (k + 1) = ⊥ := atLeast_eq_bot (by simp)

theorem atLeast_antitone (s : Finset σ) (X : σ → α) : Antitone (atLeast s X) := fun _ _ l =>
  atLeast_le_iff.2 fun _ h e => inf_le_atLeast h (e ▸ l)

theorem atLeast_mono (l : s ⊆ t) (h : ∀ i ∈ s, X i ≤ Y i) (k) : atLeast s X k ≤ atLeast t Y k :=
  atLeast_le_iff.2 fun _ m e => (inf_mono_fun fun i hi => h i (m hi)).trans (inf_le_atLeast (m.trans l) e.ge)

theorem atLeast_congr (h : ∀ i ∈ s, X i = Y i) (k) : atLeast s X k = atLeast s Y k :=
  (atLeast_mono le_rfl (fun i l => (h i l).le) k).antisymm (atLeast_mono le_rfl (fun i l => (h i l).ge) k)

theorem atLeast_map {τ : Type*} (e : τ ↪ σ) (s : Finset τ) : atLeast (s.map e) X k = atLeast s (fun i => X (e i)) k := by
  simp only [atLeast, powersetCard_map, sup_map]; exact sup_congr rfl fun t _ => inf_map t e X

theorem atLeast_insert [DecidableEq σ] {i : σ} (h : i ∉ s) :
    atLeast (insert i s) X (k + 1) = atLeast s X (k + 1) ⊔ (s.powersetCard k).sup fun t => t.inf X ⊓ X i := by
  simp [atLeast, powersetCard_succ_insert h, sup_union, Function.comp_def, inf_comm]

theorem atLeast_le_sorted (X : ℕ → α) (j k) : atLeast (range j) X k ≤ sorted X j k := by
  fun_induction sorted X j k with
  | case1 | case2 => simp
  | case3 j k h h' =>
    rw [range_add_one, atLeast_insert (by simp)]
    exact sup_le_sup h (Finset.sup_le fun t m => inf_le_inf_right _ ((le_sup (f := fun t => t.inf X) m).trans h'))

end GaussianFoundations
