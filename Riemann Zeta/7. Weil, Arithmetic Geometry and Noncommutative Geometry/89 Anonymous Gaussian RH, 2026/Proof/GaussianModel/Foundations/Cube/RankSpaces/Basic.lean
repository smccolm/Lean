-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cube.Space
open Matrix
variable {Λ : Type} [Ring Λ] {ι ι' κ κ' μ μ' Ω : Type}

section Act
variable {V : Type} [AddCommGroup V] [Module Λ V] [Fintype κ] [Fintype κ']

/-- Construction for rank spaces used in `Cube.Space.act_mul`, `Cube.Space.act_one`. -/
def act (m : Matrix ι κ Λ) : (κ → V) →+ (ι → V) where
  toFun x i := ∑ k, m i k • x k
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [Finset.sum_add_distrib]

theorem act_apply (m : Matrix ι κ Λ) (x : κ → V) (i : ι) : act m x i = ∑ k, m i k • x k := rfl

@[simp] theorem act_mul (m : Matrix ι κ Λ) (a : Matrix κ κ' Λ) (x : κ' → V) : act (m * a) x = act m (act a x) := by
  ext; simp only [act_apply, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm
@[simp] theorem act_one [DecidableEq κ] (x : κ → V) : act (1 : Matrix κ κ Λ) x = x := by
  ext; simp [act_apply, one_apply]
@[simp] theorem act_zero (x : κ → V) : act (0 : Matrix ι κ Λ) x = 0 := by ext; simp [act_apply]
@[simp] theorem act_add (m n : Matrix ι κ Λ) (x : κ → V) : act (m + n) x = act m x + act n x := by
  ext; simp [act_apply, add_smul, Finset.sum_add_distrib]
@[simp] theorem act_smul (z : Λ) (m : Matrix ι κ Λ) (x : κ → V) : act (z • m) x = z • act m x := by
  ext; simp [act_apply, mul_smul, Finset.smul_sum]
theorem act_central {z : Λ} (h : ∀ x, z * x = x * z) (m : Matrix ι κ Λ) (x : κ → V) : act m (z • x) = z • act m x := by
  ext; simp [act_apply, smul_smul, Finset.smul_sum, h]
@[simp] theorem act_fromRows (m : Matrix ι κ Λ) (n : Matrix ι' κ Λ) (x : κ → V) :
    act (fromRows m n) x = Sum.elim (act m x) (act n x) := by ext (i | i) <;> rfl
@[simp] theorem act_fromCols (m : Matrix ι κ Λ) (n : Matrix ι κ' Λ) (x : κ ⊕ κ' → V) :
    act (fromCols m n) x = act m (x ∘ .inl) + act n (x ∘ .inr) := by ext; simp [act_apply]
@[simp] theorem act_fromBlocks (a : Matrix ι κ Λ) (b : Matrix ι κ' Λ) (c : Matrix ι' κ Λ) (d : Matrix ι' κ' Λ) (x : κ ⊕ κ' → V) :
    act (fromBlocks a b c d) x = Sum.elim (act a (x ∘ .inl) + act b (x ∘ .inr)) (act c (x ∘ .inl) + act d (x ∘ .inr)) := by
  ext (i | i) <;> simp [act_apply]

@[simp] theorem map_act_one [DecidableEq κ] (X : AddSubgroup (κ → V)) : X.map (act (1 : Matrix κ κ Λ)) = X := by ext; simp
@[simp] theorem comap_act_one [DecidableEq κ] (X : AddSubgroup (κ → V)) : X.comap (act (1 : Matrix κ κ Λ)) = X := by ext; simp

@[simp] theorem elim_eq_zero {x : ι → V} {y : ι' → V} : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by simp [funext_iff]

/-- Construction for rank spaces used in `Cube.Space.mem_directSumSubgroup`, `Cube.Space.Order.Thick.thick_directSum`. -/
def directSumSubgroup (X : AddSubgroup (ι → V)) (Y : AddSubgroup (ι' → V)) : AddSubgroup (ι ⊕ ι' → V) where
  carrier := {x | x ∘ .inl ∈ X ∧ x ∘ .inr ∈ Y}
  zero_mem' := ⟨X.zero_mem, Y.zero_mem⟩
  add_mem' h h' := ⟨X.add_mem h.1 h'.1, Y.add_mem h.2 h'.2⟩
  neg_mem' h := ⟨X.neg_mem h.1, Y.neg_mem h.2⟩

@[simp] theorem mem_directSumSubgroup {X : AddSubgroup (ι → V)} {Y : AddSubgroup (ι' → V)} {x} :
    x ∈ directSumSubgroup X Y ↔ x ∘ .inl ∈ X ∧ x ∘ .inr ∈ Y := .rfl

end Act

/-- `∀ N : Σ n, Submodule Λ (Fin n → Λ), (Fin N.1 → Λ) ⧸ N.2`, as used in `Cube.Space.Order.generic`, `Cube.Space.Order.mem_cut`. -/
def Univ (Λ : Type) [Ring Λ] : Type := ∀ N : Σ n, Submodule Λ (Fin n → Λ), (Fin N.1 → Λ) ⧸ N.2

instance : AddCommGroup (Univ Λ) := Pi.addCommGroup
instance : Module Λ (Univ Λ) := Pi.module ..

/-- Structure for rank spaces with fields `O`, `Z`, `mem`, `comm`. See `Cube.Space.Order.generic`. -/
structure Order (Λ : Type) [Ring Λ] where
  /-- Field of `Order` used by `Cube.Space.Order.generic`, `Cube.Space.Order.smul_mem`. -/
  O : Subring Λ
  /-- Field of `Order` used by `Cube.Space.Order.open_iff`, `Cube.Space.Order.Thick.both`. -/
  Z : Submonoid Λ
  mem : ∀ z ∈ Z, z ∈ O
  comm : ∀ z ∈ Z, ∀ x, z * x = x * z

namespace Order
variable (o : Order Λ)

/-- Construction for rank spaces used in `Cube.Space.Order.generic`, `Cube.Space.Order.mem_cut`. -/
def unit : AddSubgroup (Univ Λ) where
  carrier := {x | ∀ N, ∃ a : Fin N.1 → Λ, (∀ i, a i ∈ o.O) ∧ N.2.mkQ a = x N}
  zero_mem' N := ⟨0, fun _ => zero_mem _, rfl⟩
  add_mem' h h' N := by
    obtain ⟨a, ha, e⟩ := h N; obtain ⟨b, hb, e'⟩ := h' N
    exact ⟨a + b, fun i => add_mem (ha i) (hb i), by rw [map_add, e, e']; rfl⟩
  neg_mem' h N := by
    obtain ⟨a, ha, e⟩ := h N
    exact ⟨-a, fun i => neg_mem (ha i), by rw [map_neg, e]; rfl⟩

theorem smul_mem {c : Λ} (hc : c ∈ o.O) {x : Univ Λ} (h : x ∈ o.unit) : c • x ∈ o.unit := fun N => by
  obtain ⟨a, ha, e⟩ := h N
  exact ⟨c • a, fun i => mul_mem hc (ha i), by rw [map_smul, e]; rfl⟩

variable [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype μ']

theorem generic (s : Matrix μ κ Λ) : ∃ x : κ → Univ Λ, (∀ k, x k ∈ o.unit) ∧ act s x = 0 ∧
    ∀ {ι κ' : Type} [Fintype κ'] (q : Matrix ι κ Λ) (q' : Matrix ι κ' Λ) (y : κ' → Univ Λ), (∀ k, y k ∈ o.unit) →
      act q x = act q' y → ∃ (a : Matrix κ' κ Λ) (b : Matrix ι μ Λ), (∀ i j, a i j ∈ o.O) ∧ q = q' * a + b * s := by
  classical
  let e : (κ → Λ) ≃ₗ[Λ] (Fin (Fintype.card κ) → Λ) := LinearEquiv.funCongrLeft Λ Λ (Fintype.equivFin κ).symm
  let N : Σ n, Submodule Λ (Fin n → Λ) := ⟨_, (Submodule.span Λ (Set.range fun m => s m)).map e.toLinearMap⟩
  let T : (κ → Λ) →ₗ[Λ] Univ Λ :=
    LinearMap.single Λ (fun N : Σ n, Submodule Λ (Fin n → Λ) => (Fin N.1 → Λ) ⧸ N.2) N ∘ₗ N.2.mkQ ∘ₗ e.toLinearMap
  let P : Univ Λ →ₗ[Λ] (Fin N.1 → Λ) ⧸ N.2 := LinearMap.proj N
  let Q : (κ → Λ) →ₗ[Λ] (Fin N.1 → Λ) ⧸ N.2 := N.2.mkQ ∘ₗ e.toLinearMap
  have hP c : P (T c) = Q c := Pi.single_eq_same (M := fun N : Σ n, Submodule Λ (Fin n → Λ) => (Fin N.1 → Λ) ⧸ N.2) N _
  have hT c N' (h : N' ≠ N) : T c N' = 0 :=
    Pi.single_eq_of_ne (M := fun N : Σ n, Submodule Λ (Fin n → Λ) => (Fin N.1 → Λ) ⧸ N.2) h _
  have hQ c : Q c = 0 ↔ c ∈ Submodule.span Λ (Set.range fun m => s m) :=
    (Submodule.Quotient.mk_eq_zero _).trans (by simp [N, Submodule.mem_map_equiv])
  have hx {ι : Type} (q : Matrix ι κ Λ) i : act q (fun k => T (Pi.single k 1)) i = T (q i) := by
    simp only [act_apply, ← map_smul, ← map_sum]; congr 1; ext; simp [Pi.single_apply]
  refine ⟨fun k => T (Pi.single k 1), fun k N' => ?_, funext fun m => ?_, fun q q' y hy h => ?_⟩
  · obtain rfl | h := eq_or_ne N' N
    · refine ⟨e (Pi.single k 1), fun i => ?_, (hP _).symm⟩
      change (Pi.single k 1 : κ → Λ) _ ∈ _
      rw [Pi.single_apply]; split <;> simp
    · exact ⟨0, fun _ => zero_mem _, (hT _ _ h).symm⟩
  · rw [hx]; funext N'
    obtain rfl | h := eq_or_ne N' N
    · exact (hP _).trans ((hQ _).2 (Submodule.subset_span ⟨m, rfl⟩))
    · exact hT _ _ h
  have ha k : ∃ a : κ → Λ, (∀ i, a i ∈ o.O) ∧ Q a = P (y k) := by
    obtain ⟨a, ha, h⟩ := hy k N
    exact ⟨e.symm a, fun i => ha _, Eq.trans (congrArg N.2.mkQ (e.apply_symm_apply a)) h⟩
  choose a ha ea using ha
  have hb i : Q (q i - ∑ k, q' i k • a k) = 0 := by
    rw [map_sub, ← hP, ← hx, h]; simp [act_apply, ea]
  simp only [hQ, Submodule.mem_span_range_iff_exists_fun] at hb
  choose b hb using hb
  refine ⟨.of a, .of b, ha, Matrix.ext fun i k => ?_⟩
  have := congrFun (hb i) k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this
  simp [mul_apply, this]

/-- Construction for rank spaces used in `Cube.Space.Order.mem_cut`, `Cube.Space.Order.cut_map`. -/
def cut (p : Matrix ι κ Λ) (s : Matrix μ κ Λ) : AddSubgroup (ι → Univ Λ) :=
  (AddSubgroup.pi .univ (fun _ => o.unit) ⊓ (act s).ker).map (act p)

/-- `o.cut m (0 : Matrix Empty κ Λ)`, as used in `Cube.Space.Order.mem_span`, `Cube.Space.Order.IsLat.span`. -/
def span (m : Matrix ι κ Λ) : AddSubgroup (ι → Univ Λ) := o.cut m (0 : Matrix Empty κ Λ)

/-- `∃ z ∈ o.Z, ∀ y : ι → Univ Λ, (∀ i, y i ∈ o.unit) → z • y ∈ X`, as used in `Cube.Space.Order.Thick.inf`, `Cube.Space.Order.Thick.mono`. -/
def Thick (X : AddSubgroup (ι → Univ Λ)) : Prop := ∃ z ∈ o.Z, ∀ y : ι → Univ Λ, (∀ i, y i ∈ o.unit) → z • y ∈ X

/-- `o.Thick (o.span m)`, as used in `Cube.Space.Order.open_iff`, `Cube.Space.Order.Open.diag`. -/
def Open (m : Matrix ι κ Λ) : Prop := o.Thick (o.span m)

variable {o} {p m : Matrix ι κ Λ} {s : Matrix μ κ Λ} {p' : Matrix ι' κ' Λ} {s' : Matrix μ' κ' Λ}
  {X X' : AddSubgroup (ι → Univ Λ)} {Y : AddSubgroup (ι' → Univ Λ)}

omit [Fintype μ] in
theorem mem_cut {y} : y ∈ o.cut p s ↔ ∃ x : κ → Univ Λ, (∀ k, x k ∈ o.unit) ∧ act s x = 0 ∧ act p x = y := by
  simp [cut, AddSubgroup.mem_pi, and_assoc]

theorem mem_span {y} : y ∈ o.span m ↔ ∃ x : κ → Univ Λ, (∀ k, x k ∈ o.unit) ∧ act m x = y := by simp [span, mem_cut]

omit [Fintype μ] [Fintype μ'] in
theorem directSum_cut_eq_cut_fromBlocks : directSumSubgroup (o.cut p s) (o.cut p' s') = o.cut (fromBlocks p 0 0 p') (fromBlocks s 0 0 s') := by
  ext y; simp only [mem_directSumSubgroup, mem_cut]; constructor
  · rintro ⟨⟨x, h⟩, x', h'⟩; exact ⟨Sum.elim x x', by simp [h, h']⟩
  · rintro ⟨x, h, e, rfl⟩; simp at e; exact ⟨⟨x ∘ .inl, by simp [h, e]⟩, x ∘ .inr, by simp [h, e]⟩

omit [Fintype μ] in
theorem cut_map [Fintype ι] (f : Matrix ι' ι Λ) : (o.cut p s).map (act f) = o.cut (f * p) s := by
  rw [cut, cut, AddSubgroup.map_map]; congr 1; exact AddMonoidHom.ext fun x => by simp

omit [Fintype μ] [Fintype μ'] in
theorem cut_push [Fintype ι] (f : Matrix ι' ι Λ) :
    (o.cut p s).map (act f) ⊔ o.cut p' s' = o.cut (fromCols (f * p) p') (fromBlocks s 0 0 s') := by
  ext y; simp only [cut_map, AddSubgroup.mem_sup, mem_cut]; constructor
  · rintro ⟨_, ⟨x, h, e, rfl⟩, _, ⟨x', h', e', rfl⟩, rfl⟩; exact ⟨Sum.elim x x', by simp [h, h', e, e']⟩
  · rintro ⟨x, h, e, rfl⟩; simp at e
    exact ⟨_, ⟨x ∘ .inl, fun _ => h _, e.1, rfl⟩, _, ⟨x ∘ .inr, fun _ => h _, e.2, rfl⟩, by simp⟩

omit [Fintype μ] [Fintype μ'] in
theorem cut_pull [Fintype ι] (f : Matrix ι' ι Λ) : o.cut p s ⊓ (o.cut p' s').comap (act f) =
    o.cut (fromCols p 0) (fromRows (fromCols (f * p) p') (fromBlocks s 0 0 s')) := by
  ext y; simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, mem_cut]; constructor
  · rintro ⟨⟨x, h⟩, x', h'⟩; exact ⟨Sum.elim x (-x'), by simp [h, h']⟩
  · rintro ⟨x, h, e, rfl⟩; simp at e
    exact ⟨⟨x ∘ .inl, by simp [h, e]⟩, -(x ∘ .inr), by simp [h, e, neg_eq_of_add_eq_zero_left e.1]⟩

theorem Thick.mono (h : o.Thick X) (l : X ≤ X') : o.Thick X' := h.imp fun _ h => ⟨h.1, fun y hy => l (h.2 y hy)⟩

theorem Thick.both (h : o.Thick X) (h' : o.Thick Y) : ∃ z ∈ o.Z, (∀ y : ι → Univ Λ, (∀ i, y i ∈ o.unit) → z • y ∈ X) ∧
    ∀ y : ι' → Univ Λ, (∀ i, y i ∈ o.unit) → z • y ∈ Y := by
  obtain ⟨z, hz, h⟩ := h; obtain ⟨z', hz', h'⟩ := h'
  refine ⟨z * z', mul_mem hz hz', fun y hy => ?_, fun y hy => ?_⟩
  · rw [mul_smul]; exact h _ fun i => o.smul_mem (o.mem _ hz') (hy i)
  · rw [o.comm z hz, mul_smul]; exact h' _ fun i => o.smul_mem (o.mem _ hz) (hy i)

theorem Thick.inf (h : o.Thick X) (h' : o.Thick X') : o.Thick (X ⊓ X') :=
  (h.both h').imp fun _ h => ⟨h.1, fun y hy => ⟨h.2.1 y hy, h.2.2 y hy⟩⟩

theorem Thick.thick_directSum (h : o.Thick X) (h' : o.Thick Y) : o.Thick (directSumSubgroup X Y) :=
  (h.both h').imp fun _ h => ⟨h.1, fun y hy => ⟨h.2.1 (y ∘ .inl) fun _ => hy _, h.2.2 (y ∘ .inr) fun _ => hy _⟩⟩

theorem Thick.comap [Fintype ι] (h : o.Thick Y) {f : Matrix ι' ι Λ} (hf : ∃ z ∈ o.Z, ∀ i j, z * f i j ∈ o.O) :
    o.Thick (Y.comap (act f)) := by
  obtain ⟨z, hz, h⟩ := h; obtain ⟨z', hz', hf⟩ := hf
  refine ⟨z * z', mul_mem hz hz', fun y hy => ?_⟩
  rw [AddSubgroup.mem_comap, act_central (o.comm _ (mul_mem hz hz')), mul_smul, ← act_smul]
  exact h _ fun i => sum_mem fun k _ => o.smul_mem (hf i k) (hy k)

theorem open_iff [Fintype ι] [DecidableEq ι] :
    o.Open m ↔ ∃ z ∈ o.Z, ∃ a : Matrix κ ι Λ, (∀ i j, a i j ∈ o.O) ∧ m * a = z • 1 := by
  refine exists_congr fun z => and_congr_right fun hz => ⟨fun h => ?_, fun ⟨a, ha, e⟩ y hy => ?_⟩
  · obtain ⟨x, hx, -, g⟩ := o.generic (0 : Matrix Empty ι Λ)
    obtain ⟨y, hy, e⟩ := mem_span.1 (h x hx)
    obtain ⟨a, b, ha, e⟩ := g (z • 1) m y hy (by simp [e])
    exact ⟨a, ha, by simp [e]⟩
  · exact mem_span.2 ⟨act a y, fun i => sum_mem fun k _ => o.smul_mem (ha i k) (hy k), by rw [← act_mul, e]; simp⟩

omit [Fintype μ] [Fintype μ'] in
theorem Open.diag (h : o.Open s) (h' : o.Open s') : o.Open (fromBlocks s 0 0 s') :=
  (Thick.thick_directSum h h').mono fun y hy => by
    simp only [mem_directSumSubgroup, mem_span] at hy ⊢
    obtain ⟨⟨x, h⟩, x', h'⟩ := hy; exact ⟨Sum.elim x x', by simp [h, h']⟩

theorem open_empty : o.Open (0 : Matrix Empty κ Λ) := ⟨1, one_mem _, fun y _ => by rw [Subsingleton.elim (_ • y) 0]; exact zero_mem _⟩

end Order
end GaussianFoundations.Cube.Space
