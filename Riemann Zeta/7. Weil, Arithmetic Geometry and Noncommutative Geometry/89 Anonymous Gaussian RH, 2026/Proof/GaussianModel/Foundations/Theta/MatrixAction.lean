-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.BlockMatrices

noncomputable section
namespace GaussianFoundations.Theta
open Lin.Sub
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  {a a' : Big K κ ι} {b : Big K μ κ}

omit [Fintype ι] in
theorem admissible_mul (hb : Admissible b) (ha : Admissible a) : Admissible fun n => b n * a n :=
  hb.mul ha (Fintype.card κ) fun n => by simp; linarith [Real.add_one_le_exp (Fintype.card κ * n !)]

theorem op_mul (hb : Admissible b) (ha : Admissible a) (x) : op 𝓜 (fun n => b n * a n) x = op 𝓜 b (op 𝓜 a x) := by
  have e j i : block (fun n => b n * a n) j i = ∑ k, block b j k * block a k i := by
    ext n p q
    simp [block_val (admissible_mul hb ha), block_val ha, block_val hb, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  ext j
  simp only [op_apply, e, map_sum, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => AddMonoidHom.finsetSum_apply ..

omit [Fintype κ] in
theorem op_add (ha : Admissible a) (ha' : Admissible a') (x) : op 𝓜 (a + a') x = op 𝓜 a x + op 𝓜 a' x := by
  have e k i : block (a + a') k i = block a k i + block a' k i := by
    ext n p q; simp [block_val (ha.add ha'), block_val ha, block_val ha']
  ext k
  simp only [op_apply, e, map_add, Pi.add_apply, ← Finset.sum_add_distrib]; rfl

theorem act_mem {Y : L.Sub Unit} (h : On {𝓜.site}ᶜ Y) (a : Large K) {x : L.M} (hx : (fun _ => x) ∈ Y) : (fun _ => 𝓜.act a x) ∈ Y := by
  let f : Mat ((Unit ⊕ Unit) × Unit) Unit := .pull fun _ => (.inl (), ())
  have e : ((𝓜.graph a).tens Y).map f = Y := by
    refine eq_of_le_of_rk_le (map_le_iff.2 fun y hy => by simpa [f] using (mem_tens.1 hy).2 (.inl ())) ?_
    rw [rk_map_eq, Tensor.rk_tens (𝓜.on_graph a) h, ← rk_map_eq (f := .fst) (X := 𝓜.graph a), show (𝓜.graph a).map .fst = ⊤ from ?_]
    · simp
    · exact top_unique fun y _ => ⟨Sum.elim y fun _ => 𝓜.act a (y ()), by simp [𝓜.mem_graph], by simp⟩
    · intro y hy z; simp_all [𝓜.mem_graph, funext_iff]
    · intro y hy z; have := (mem_tens.1 hy).1 (); simp_all [f, 𝓜.mem_graph, funext_iff]
  obtain ⟨y, hy, z⟩ := e.ge hx
  have g := (𝓜.mem_graph _ _).1 ((mem_tens.1 hy).1 ())
  rw [show x = y (.inl (), ()) by simpa [f] using (congrFun z ()).symm, g]
  exact (mem_tens.1 hy).2 (.inr ())

theorem op_mem {Y : L.Sub Unit} (h : On {𝓜.site}ᶜ Y) (a : Big K κ ι) {x} (hx : x ∈ Y.pow ι) : op 𝓜 a x ∈ Y.pow κ :=
  mem_pow.2 fun k => by
    convert sum_mem (t := .univ) fun i _ => act_mem h (block a k i) (mem_pow.1 hx i); simp [op_apply]

end GaussianFoundations.Theta
