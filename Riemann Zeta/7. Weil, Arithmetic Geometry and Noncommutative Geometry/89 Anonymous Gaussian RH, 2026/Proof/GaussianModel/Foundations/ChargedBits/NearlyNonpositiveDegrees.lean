-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.Height
import GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Filter Topology

/-- Structure for nearly nonpositive degrees with fields including `Bd`, `dg`, `degree_bot₂`, `degreeUnit`. See `TestsBoundedBy.subDegree_left`. -/
class Deg (𝒟 : outParam Divisors) (L : Lin) [Ranked L] where
  Bd : Class L
  dg {ι : Type} [Finite ι] : (ι → 𝒟.group) → L.Sub ι → ℝ
  degree_bot₂ {ι : Type} [Finite ι] (D) : dg D (⊥ : L.Sub ι) = 0
  degreeUnit : dg (fun _ => 0) (⊤ : L.Sub Unit) = 0
  degree_fibre {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {D E X Z} : f.Integral D E → Bd X → Bd Z →
    dg D X + dg E Z ≤ dg D (X ⊓ Z.comap f) + dg E (X.map f ⊔ Z)
  degreeAdd {ι : Type} [Finite ι] (D E) {X : L.Sub ι} : Bd X → dg (fun i => D i + E) X = dg D X + rk X * 𝒟.degree E
  degree_local {ι : Type} [Finite ι] (F) {D E : ι → 𝒟.group} {U V} {X : L.Sub ι} : (∀ i, |D i| ≤ U) → (∀ i, |E i| ≤ V) → U ⊓ V = 0 → Bd X →
    dg (fun i => D i + (E i + F i)) X + dg F X = dg (fun i => D i + F i) X + dg (fun i => E i + F i) X

export Deg (Bd dg degree_bot₂ degreeUnit degree_fibre degreeAdd degree_local)
/-- Class of subspaces on which the degree laws hold, exported from `Deg.Bd`. -/
add_decl_doc Bd
/-- Degree of a subspace with the indicated divisor weights, exported from `Deg.dg`. -/
add_decl_doc dg
attribute [simp] degree_bot₂

variable {𝒟 : Divisors} {L L' : Lin} [Ranked L] [Ranked L'] {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι}
  {D D' : ι → 𝒟.group} {E : κ → 𝒟.group} {f : Mat ι κ} {ε : ℝ}

theorem rank_fibre (f : Mat ι κ) (X : L.Sub ι) (Z) : rk (X ⊓ Z.comap f) + rk (X.map f ⊔ Z) = rk X + rk Z := by
  have h := rk_exact f (X ⊓ Z.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at h
  linarith [rk_exact f X, rk_sup_add_inf (X.map f) Z]

theorem tilt_fibre {A : L.Sub ι} {B} (h : A ≤ B.comap f) (X Z) :
    rk (X ⊓ A) + rk (Z ⊓ B) ≤ rk (X ⊓ Z.comap f ⊓ A) + rk ((X.map f ⊔ Z) ⊓ B) := by
  rw [← rank_fibre f]
  refine add_le_add (rk_mono fun x m => ⟨⟨m.1.1, m.2.1⟩, m.1.2⟩) (rk_mono (sup_le (le_inf ?_ ?_) (by order)))
  · exact le_sup_of_le_left (map_mono f inf_le_left)
  · exact map_le_iff.2 (inf_le_right.trans h)

variable [Deg 𝒟 L]

theorem subDegree_supermodular (D) (h : Bd X) (h' : Bd Y) : dg D X + dg D Y ≤ dg D (X ⊓ Y) + dg D (X ⊔ Y) := by
  simpa using degree_fibre (.refl D) h h'

theorem subDegree_le_map_of_injective (i : f.Integral D E) (h : Bd X) (inj : ∀ x ∈ X, f.app x = 0 → x = 0) : dg D X ≤ dg E (X.map f) := by
  have : X ⊓ ker f = ⊥ := le_bot_iff.1 fun x m => inj x m.1 m.2
  simpa [this] using degree_fibre i h Bd.bot

theorem degree_map_of_integral {g : Mat κ ι} (i : f.Integral D E) (j : g.Integral E D) (h : Bd X) (e : ∀ x ∈ X, g.app (f.app x) = x) :
    dg E (X.map f) = dg D X := by
  refine le_antisymm ?_ (subDegree_le_map_of_injective i h fun x m z => by rw [← e x m, z, map_zero])
  convert subDegree_le_map_of_injective j (Bd.map (f := f) h) ?_
  · ext; aesop
  · rintro _ ⟨x, m, rfl⟩ z; rw [e x m] at z; simp [z]

theorem subDegree_reindex (e : ι ≃ κ) (E) (h : Bd X) : dg E (X.reindex e) = dg (fun i => E (e i)) X := by
  rw [reindex_eq_map]; exact degree_map_of_integral (g := .pull e) (.pull (by simp)) (.pull (by simp)) h (by simp)

theorem degree_prod_sumElim (D E) {Y : L.Sub κ} (h : Bd X) (h' : Bd Y) : dg (Sum.elim D E) (X.prod Y) = dg D X + dg E Y := by
  have a := degree_map_of_integral (f := .inl) (E := Sum.elim D E) (.pair (.refl D) .zero) .fst h (by simp)
  have b := degree_map_of_integral (f := .inr) (E := Sum.elim D E) (.pair .zero (.refl E)) .snd h' (by simp)
  rw [map_inl] at a; rw [map_inr] at b
  have c := subDegree_supermodular (Sum.elim D E) (Bd.prod h Bd.bot) (Bd.prod Bd.bot h')
  have d := degree_fibre (.fst (D := D) (E := E)) (Bd.prod h h') Bd.bot
  rw [← Lin.Sub.prod_inf, ← Lin.Sub.prod_sup] at c; rw [comap_fst, ← Lin.Sub.prod_inf] at d
  simp at c d; linarith

theorem degree_pi_eq_sum [Fintype κ] (D) {X : κ → L.Sub ι} (h : ∀ k, Bd (X k)) : dg D (.pi X) = ∑ k, dg (fun i => D (k, i)) (X k) := by
  rw [pi_eq_sigma, subDegree_reindex _ _ (Bd.sigma h)]
  exact sigma_sum Bd dg degree_bot₂ (fun e D _ => subDegree_reindex e D) (fun D E _ _ => degree_prod_sumElim D E) _ _ h

theorem degree_top_eq_sum [Fintype κ] (E) : dg E (⊤ : L.Sub κ) = ∑ k, 𝒟.degree (E k) := by
  rw [← reindex_top (.prodPUnit κ), subDegree_reindex _ _ Bd.top, ← Lin.Sub.pi_top, degree_pi_eq_sum _ fun _ => Bd.top]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa [degreeUnit] using degreeAdd (fun _ : Unit => 0) (E k) (Bd (L := L)).top

@[simp] theorem subDegree_zero_top : dg (fun _ => 0) (⊤ : L.Sub κ) = 0 := by have := Fintype.ofFinite κ; simp [degree_top_eq_sum]

theorem degree_right_eq (E : κ → 𝒟.group) (D) (h : Bd X) :
    dg (fun p => E p.1 + D p.2) (X.right κ) = Nat.card κ * dg D X + rk X * dg E (⊤ : L.Sub κ) := by
  have := Fintype.ofFinite κ
  rw [right, degree_pi_eq_sum _ fun _ => h]
  simp [add_comm (E _), degreeAdd _ _ h, Finset.sum_add_distrib, degree_top_eq_sum, Finset.mul_sum]

theorem subDegree_left (D) (E : κ → 𝒟.group) (h : Bd X) :
    dg (fun p => D p.1 + E p.2) (X.left κ) = Nat.card κ * dg D X + rk X * dg E (⊤ : L.Sub κ) := by
  rw [left_eq_right, subDegree_reindex _ _ (Bd.right h), ← degree_right_eq E D h]; simp [add_comm]

theorem subDegree_sub_mono (l : ∀ i, D i ≤ D' i) (h : Bd X) (h' : Bd Y) (le : X ≤ Y) : dg D' X - dg D X ≤ dg D' Y - dg D Y := by
  have := degree_fibre (.one l) h' h
  simp [le] at this; linarith

theorem exists_bound (D : ι → 𝒟.group) : ∃ V : 𝒟.group, 0 ≤ V ∧ ∀ i, -V ≤ D i ∧ D i ≤ V := by
  obtain ⟨V, h⟩ := Finite.exists_le fun i => D i ⊔ -D i
  exact ⟨V ⊔ 0, le_sup_right, fun i => ⟨neg_le.1 (le_sup_of_le_left (le_sup_right.trans (h i))), le_sup_of_le_left (le_sup_left.trans (h i))⟩⟩

/-- `𝒟.degree (exists_bound D).choose`, as used in `TestsBoundedBy.spread_nonneg`, `TestsBoundedBy.Err.dg_le_spread_add_mul_rk`. -/
def spread (D : ι → 𝒟.group) : ℝ := 𝒟.degree (exists_bound D).choose

theorem spread_nonneg (D : ι → 𝒟.group) : 0 ≤ spread D := 𝒟.degree_nonneg _ (exists_bound D).choose_spec.1

theorem subDegree_lipschitz (D) (h : Bd X) (h' : Bd Y) : |dg D X - dg (fun _ => 0) X - (dg D Y - dg (fun _ => 0) Y)| ≤ spread D * dist X Y := by
  have key {X Y : L.Sub ι} (h : Bd X) (h' : Bd Y) (le : X ≤ Y) :
      |dg D X - dg (fun _ => 0) X - (dg D Y - dg (fun _ => 0) Y)| ≤ spread D * (rk Y - rk X) := by
    have s := (exists_bound D).choose_spec.2
    have a := subDegree_sub_mono (fun i => (s i).2.trans (zero_add _).ge) h h' le
    have b := subDegree_sub_mono (fun i => (zero_add _).trans_le (s i).1) h h' le
    rw [degreeAdd _ _ h, degreeAdd _ _ h'] at a b
    rw [map_neg] at b; rw [abs_le, spread]; constructor <;> linarith
  have a := key (Bd.inf h h') h inf_le_left
  have b := key (Bd.inf h h') h' inf_le_right
  rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y]
  rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]

variable (L) in
/-- Predicate for nearly nonpositive degrees used in `TestsBoundedBy.Err.mono`, `TestsBoundedBy.Err.of_unit`. -/
def Err (ε : ℝ) : Prop := ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bd X → dg (fun _ => 0) X ≤ ε * rk X

theorem Err.mono {δ : ℝ} (h : Err L ε) (l : ε ≤ δ) : Err L δ := fun b => (h b).trans (by gcongr; simp)

theorem Err.of_unit (H : ∀ X : L.Sub Unit, Bd X → dg (fun _ => 0) X ≤ ε * rk X) : Err L ε := by
  intro ι _ X h
  have := Fintype.ofFinite ι
  obtain ⟨s, z⟩ : ∃ s : Finset ι, ∀ x ∈ X, ∀ i ∉ s, x i = 0 := ⟨.univ, by simp⟩
  induction s using Finset.cons_induction generalizing X with
  | empty => simp [show X = ⊥ from le_bot_iff.1 fun x m => funext fun i => z x m i (by simp)]
  | cons i s _ ih =>
    have a := degree_fibre (.const (.pull fun _ : Unit => i) 0) h Bd.bot
    have b := ih (X := X ⊓ ker (.pull fun _ : Unit => i)) (by in_class) fun x m j hj => by
      obtain rfl | e := eq_or_ne j i
      · simpa [funext_iff] using (mem_inf.1 m).2
      · exact z x m.1 j (by simp [e, hj])
    rw [← rk_exact (.pull fun _ : Unit => i) X]
    simp at a; linarith [H (X.map (.pull fun _ : Unit => i)) (Bd.map h)]

theorem Err.dg_le_spread_add_mul_rk (e : Err L ε) (D) (h : Bd X) : dg D X ≤ (spread D + ε) * rk X := by
  have := (abs_le.1 (subDegree_lipschitz D h Bd.bot)).2
  simp at this; linarith [e h]

theorem Err.subDegree_le_spread_mul_card (e : Err L 1) (D) (h : Bd X) : dg D X ≤ (spread D + 1) * Nat.card ι :=
  (e.dg_le_spread_add_mul_rk D h).trans (mul_le_mul_of_nonneg_left (rk_le_card X) (by linarith [spread_nonneg D]))

theorem Err.subDegree_le_top_add_spread (e : Err L 0) (D) (h : Bd X) : dg D X ≤ dg D (⊤ : L.Sub ι) + spread D * (Nat.card ι - rk X) := by
  have := (abs_le.1 (subDegree_lipschitz D h Bd.top)).2
  simp [dist_of_le] at this; linarith [e h]

variable (L) in
/-- Structure for nearly nonpositive degrees with fields `err`, `closed`. See `TestsBoundedBy.Exact.toComplete`. -/
class Exact : Prop extends Complete L where
  err : Err L 0
  closed {ι : Type} [Finite ι] (c : ℝ) : IsClosed {X : L.Sub ι | Bd X ∧ c ≤ dg (fun _ => 0) X}

/-- Construction for nearly nonpositive degrees in terms of `Divisors`, `Lin`. -/
abbrev Deg.comap (φ : Emb L' L) : Deg 𝒟 L' where
  Bd := ⟨fun X => Bd (φ X), by simp, fun h h' => by simpa using Bd.inf h h', fun h => by simpa using Bd.map h, fun h => by simpa using Bd.comap h⟩
  dg D X := dg D (φ X)
  degree_bot₂ := by simp
  degreeUnit := by simp
  degree_fibre i h h' := by simpa using degree_fibre (L := L) i h h'
  degreeAdd D E _ h := by simpa using degreeAdd (L := L) D E h
  degree_local F _ _ _ _ _ := degree_local (L := L) F

end GaussianFoundations.TestsBoundedBy
