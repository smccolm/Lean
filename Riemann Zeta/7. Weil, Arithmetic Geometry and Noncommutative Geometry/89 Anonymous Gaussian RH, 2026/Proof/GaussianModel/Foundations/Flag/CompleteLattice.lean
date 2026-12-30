-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.MonotoneFunctions

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable [CompleteSpace α] {ι : Type*} {P : α → Prop}

theorem exists_tendsto [SemilatticeSup ι] [Nonempty ι] {Y : ι → α} (h : Monotone Y ∨ Antitone Y) : ∃ a, Tendsto Y atTop (𝓝 a) := by
  have c : CauchySeq fun i => rk (Y i) := h.elim
    (fun h => (tendsto_atTop_ciSup (rk_strictMono.monotone.comp h) ⟨_, forall_mem_range.2 fun _ => rk_le_top _⟩).cauchySeq)
    fun h => (tendsto_atTop_ciInf (rk_strictMono.monotone.comp_antitone h) ⟨_, forall_mem_range.2 fun _ => rk_nonneg _⟩).cauchySeq
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => (Metric.cauchySeq_iff'.1 c ε hε).imp fun N hN n l => ?_)
  have := abs_lt.1 (Real.dist_eq .. ▸ hN n l)
  obtain h | h := h
  · rw [dist_comm, dist_of_le (h l)]; linarith
  · rw [dist_of_le (h l)]; linarith

open Classical in
theorem exists_tendsto_finset_inf (Y : ι → α) : ∃ a, Tendsto (fun s : Finset ι => s.inf Y) atTop (𝓝 a) := exists_tendsto (.inr fun _ _ => Finset.inf_mono)
open Classical in
theorem exists_lub (Y : ι → α) : ∃ a, Tendsto (fun s : Finset ι => s.sup Y) atTop (𝓝 a) := exists_tendsto (.inl fun _ _ => Finset.sup_mono)

/-- `(exists_tendsto_finset_inf Y).choose`, as used in `Flag.glb_le`, `Flag.le_glb`. -/
def glb (Y : ι → α) : α := (exists_tendsto_finset_inf Y).choose
/-- `(exists_lub Y).choose`, as used in `Flag.le_lub`, `Flag.lub_le`. -/
def lub (Y : ι → α) : α := (exists_lub Y).choose

theorem tendsto_finset_inf_glb (Y : ι → α) : Tendsto (fun s : Finset ι => s.inf Y) atTop (𝓝 (glb Y)) := (exists_tendsto_finset_inf Y).choose_spec
theorem tendsto_lub (Y : ι → α) : Tendsto (fun s : Finset ι => s.sup Y) atTop (𝓝 (lub Y)) := (exists_lub Y).choose_spec

theorem eventually_mem_finset (i : ι) : ∀ᶠ s : Finset ι in atTop, i ∈ s := (eventually_ge_atTop {i}).mono (by simp)

theorem glb_le (Y : ι → α) (i : ι) : glb Y ≤ Y i := le_of_tendsto (tendsto_finset_inf_glb Y) ((eventually_mem_finset i).mono fun _ => Finset.inf_le)
theorem le_lub (Y : ι → α) (i : ι) : Y i ≤ lub Y := ge_of_tendsto (tendsto_lub Y) ((eventually_mem_finset i).mono fun _ => Finset.le_sup)

variable {Y : ι → α} {a : α}

theorem le_glb (h : ∀ i, a ≤ Y i) : a ≤ glb Y := ge_of_tendsto' (tendsto_finset_inf_glb Y) fun _ => Finset.le_inf fun i _ => h i
theorem lub_le (h : ∀ i, Y i ≤ a) : lub Y ≤ a := le_of_tendsto' (tendsto_lub Y) fun _ => Finset.sup_le fun i _ => h i

theorem IsLat.glb (hP : IsLat P) (c : IsClosed {a | P a}) (h : ∀ i, P (Y i)) : P (glb Y) :=
  c.mem_of_tendsto (tendsto_finset_inf_glb Y) (.of_forall fun _ => Finset.inf_induction (p := P) hP.top (fun _ h _ => hP.inf h) fun i _ => h i)
theorem IsLat.lub (hP : IsLat P) (c : IsClosed {a | P a}) (h : ∀ i, P (Y i)) : P (lub Y) :=
  c.mem_of_tendsto (tendsto_lub Y) (.of_forall fun _ => Finset.sup_induction (p := P) hP.bot (fun _ h _ => hP.sup h) fun i _ => h i)

end GaussianFoundations.Flag
