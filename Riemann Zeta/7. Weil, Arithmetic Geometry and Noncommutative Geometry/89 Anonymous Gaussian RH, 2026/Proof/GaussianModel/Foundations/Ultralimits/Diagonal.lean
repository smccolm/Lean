-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

namespace GaussianFoundations
open Filter Topology
variable {I : Type*} {l : Filter I}

/-- Conditions for diagonal with fields `out`. See `exists_slow`. -/
class Unbounded (l : Filter I) : Prop where
  out : ∃ N : I → ℕ, Tendsto N l atTop

theorem Unbounded.of_le_cofinite [Countable I] (h : l ≤ cofinite) : Unbounded l :=
  ⟨(Countable.exists_injective_nat I).imp fun _ i => Nat.cofinite_eq_atTop ▸ i.tendsto_cofinite.mono_left h⟩

theorem Unbounded.of_le_atTop {l : Filter ℕ} (h : l ≤ atTop) : Unbounded l := ⟨id, h⟩

theorem Unbounded.of_tendsto {J : Type*} {l' : Filter J} [u : Unbounded l'] {f : I → J} (h : Tendsto f l l') : Unbounded l :=
  let ⟨_, t⟩ := u; ⟨_, t.comp h⟩

instance : Unbounded (atTop : Filter ℕ) := .of_le_atTop le_rfl
instance : Unbounded (atTop : Filter ℝ) := ⟨_, tendsto_nat_floor_atTop⟩
instance [Countable I] : Unbounded (cofinite : Filter I) := .of_le_cofinite le_rfl
instance [Countable I] [Infinite I] : Unbounded (hyperfilter I : Filter I) := .of_le_cofinite hyperfilter_le_cofinite
instance [l.NeBot] [Unbounded l] : Unbounded (Ultrafilter.of l : Filter I) := .of_tendsto (f := id) (Ultrafilter.of_le l)

variable [Unbounded l]

theorem exists_slow {p : ℕ → I → Prop} (h : ∀ k, ∀ᶠ i in l, p k i) : ∃ k : I → ℕ, Tendsto k l atTop ∧ ∀ᶠ i in l, ∀ j ≤ k i, p j i := by
  classical
  obtain ⟨N, t⟩ := Unbounded.out (l := l)
  have h k : ∀ᶠ i in l, ∀ j ≤ k, p j i := (Set.finite_Iic k).eventually_all.2 fun j _ => h j
  refine ⟨fun i => Nat.findGreatest (fun k => ∀ j ≤ k, p j i) (N i), tendsto_atTop.2 fun k => ?_, ?_⟩
  · filter_upwards [t.eventually_ge_atTop k, h k] with i a b using Nat.le_findGreatest a b
  · filter_upwards [h 0] with i a using Nat.findGreatest_spec (P := fun k => ∀ j ≤ k, p j i) (Nat.zero_le _) a

theorem exists_diagonal {C : Type*} [Countable C] {A : I → Type*} [∀ i, Nonempty (A i)] {p : C → ∀ i, A i → Prop}
    (h : ∀ s : Finset C, ∀ᶠ i in l, ∃ a, ∀ c ∈ s, p c i a) : ∃ a : ∀ i, A i, ∀ c, ∀ᶠ i in l, p c i (a i) := by
  obtain ⟨e, inj⟩ := Countable.exists_injective_nat C
  obtain ⟨k, t, h⟩ := exists_slow fun k => h ((Finset.Iic k).preimage e inj.injOn)
  obtain ⟨a, h⟩ := skolem.1 (h.mono fun i h => h _ le_rfl)
  refine ⟨a, fun c => ?_⟩
  filter_upwards [h, t.eventually_ge_atTop (e c)] with i h m using h c (by simpa using m)

theorem exists_diagonal_nat {A : I → Type*} [∀ i, Nonempty (A i)] {p : ℕ → ∀ i, A i → Prop}
    (h : ∀ k, ∀ᶠ i in l, ∃ a, ∀ j ≤ k, p j i a) : ∃ a : ∀ i, A i, ∀ k, ∀ᶠ i in l, p k i (a i) :=
  exists_diagonal fun s => (h (s.sup id)).mono fun _ ⟨a, h⟩ => ⟨a, fun c m => h c (s.le_sup (f := id) m)⟩

theorem exists_diagonal_pos {A : I → Type*} [∀ i, Nonempty (A i)] {p : ℝ → ∀ i, A i → Prop} (h : ∀ ε > 0, ∀ᶠ i in l, ∃ a, p ε i a)
    (mono : ∀ {ε δ i a}, 0 < ε → ε ≤ δ → p ε i a → p δ i a) : ∃ a : ∀ i, A i, ∀ ε > 0, ∀ᶠ i in l, p ε i (a i) := by
  obtain ⟨a, h⟩ := exists_diagonal_nat (l := l) (p := fun k => p (1 / (k + 1))) fun k =>
    (h (1 / (k + 1)) (by positivity)).mono fun _ ⟨a, h⟩ => ⟨a, fun j m => mono (by positivity) (by gcongr) h⟩
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (h k).mono fun _ => mono (by positivity) hk.le

theorem exists_slow_pos {p : ℝ → I → Prop} (h : ∀ ε > 0, ∀ᶠ i in l, p ε i) :
    ∃ ε : I → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε l (𝓝 0) ∧ ∀ᶠ i in l, p (ε i) i := by
  obtain ⟨k, t, h⟩ := exists_slow fun k : ℕ => h (1 / (k + 1)) (by positivity)
  exact ⟨fun i => 1 / (k i + 1), fun _ => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat.comp t, h.mono fun _ h => h _ le_rfl⟩

end GaussianFoundations
