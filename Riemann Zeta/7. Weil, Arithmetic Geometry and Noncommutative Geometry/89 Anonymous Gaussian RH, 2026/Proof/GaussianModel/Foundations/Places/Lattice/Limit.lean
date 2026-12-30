-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Ideal.Basic
import GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace GaussianFoundations.Places
open Filter Topology
variable {Λ : Type} [Lattices Λ]

variable (Λ) in
/-- Structure for limit with fields `seq`, `value`, `tendsto'`. See `Places.Lim.col_of`. -/
structure Lim where
  /-- Field of `Lim` used by `Places.Lim.tendsto`, `Places.Proof.mk_eq_inf`. -/
  seq : ℕ → Λ
  /-- Field of `Lim` with values in `ℝ`. -/
  value : ℝ
  tendsto' : Tendsto (fun n => col (seq n)) (hyperfilter ℕ) (𝓝 value)

namespace Lim

@[ext] theorem ext {x y : Lim Λ} (h : ∀ n, x.seq n = y.seq n) : x = y := by
  obtain ⟨⟨x, a, s⟩, y, b, t⟩ := x, y
  obtain rfl : x = y := funext h
  simp [tendsto_nhds_unique s t]

/-- Construction for limit in terms of `Places.Lattices`, `Places.Lim`. -/
def ofLe (y : ℕ → Λ) (x : Lim Λ) (h : ∀ n, col (y n) ≤ col (x.seq n)) : Lim Λ := ⟨y, _, tendsto_nhds_limUnder <|
  ((isCompact_Icc (a := 0) (b := x.value + 1)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n => col (y n))
    ((x.tendsto'.eventually_le_const (lt_add_one _)).mono fun n k => And.intro (col_nonneg _) ((h n).trans k))).imp fun _ => And.right⟩

/-- Construction for limit used in `Places.Lim.col_of`, `Places.Lim.of_add`. -/
def of (x : Λ) : Lim Λ := ⟨fun _ => x, _, tendsto_const_nhds⟩

instance instZero : Zero (Lim Λ) := ⟨of 0⟩
instance instAdd : Add (Lim Λ) := ⟨fun x y => ⟨fun n => x.seq n + y.seq n, _, (x.tendsto'.add y.tendsto').congr fun _ => (col_add ..).symm⟩⟩
instance : Min (Lim Λ) := ⟨fun x y => ofLe (fun n => x.seq n ⊓ y.seq n) x fun _ => col_inf_le_left ..⟩
instance instSub : Sub (Lim Λ) := ⟨fun x y => ofLe (fun n => x.seq n - y.seq n) x fun _ => by simp [col_sub, col_nonneg]⟩
instance : Max (Lim Λ) := ⟨fun x y => ofLe (fun n => x.seq n ⊔ y.seq n) (x + y) fun _ => le_of_le_of_eq (by simp [col_sup, col_nonneg]) (col_add ..).symm⟩

instance : Lattices (Lim Λ) where
  add_assoc _ _ _ := ext fun _ => add_assoc ..
  add_comm _ _ := ext fun _ => add_comm ..
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  nsmul := nsmulRec
  col := value
  inf_comm _ _ := ext fun _ => Lattices.inf_comm ..
  inf_assoc _ _ _ := ext fun _ => Lattices.inf_assoc ..
  sup_comm _ _ := ext fun _ => Lattices.sup_comm ..
  sup_assoc _ _ _ := ext fun _ => Lattices.sup_assoc ..
  col_nonneg x := ge_of_tendsto' x.3 fun _ => col_nonneg _
  col_add _ _ := rfl
  col_sup x y := tendsto_nhds_unique ((x ⊔ y).3.congr fun _ => col_sup ..) ((x.3.add y.3).sub (x ⊓ y).3)
  col_sub x y := tendsto_nhds_unique ((x - y).3.congr fun _ => col_sub ..) (x.3.sub (x ⊓ y).3)
  supermodular _ _ _ := le_of_tendsto_of_tendsto' ((tendsto' _).add (tendsto' _)) ((tendsto' _).add (tendsto' _)) fun _ => supermodular ..
  col_sub_inf q x y := tendsto_nhds_unique (((q - x) ⊓ y).3.congr fun _ => col_sub_inf ..) ((q ⊓ (x + y)).3.sub (q ⊓ x).3)
  col_sub_inf_le _ _ _ := le_of_tendsto_of_tendsto' (tendsto' _) (tendsto' _) fun _ => col_sub_inf_le ..
  col_inf_sup_le _ _ _ := le_of_tendsto_of_tendsto' (tendsto' _) (tendsto' _) fun _ => col_inf_sup_le ..
  col_add_sub_add _ _ _ _ := le_of_tendsto_of_tendsto' (tendsto' _) ((tendsto' _).add (tendsto' _)) fun _ => col_add_sub_add ..
  col_sub_sub_sub _ _ _ _ := le_of_tendsto_of_tendsto' (tendsto' _) (tendsto' _) fun _ => col_sub_sub_sub ..
  col_sup_sub _ _ _ := le_of_tendsto_of_tendsto' ((tendsto' _).sub (tendsto' _)).abs (tendsto' _) fun _ => col_sup_sub ..

theorem tendsto (x : Lim Λ) : Tendsto (fun n => col (x.seq n)) (hyperfilter ℕ) (𝓝 (col x)) := x.3

@[simp] theorem col_of (x : Λ) : col (of x) = col x := rfl
theorem of_add (x y : Λ) : of (x + y) = of x + of y := ext fun _ => rfl
theorem of_inf (x y : Λ) : of (x ⊓ y) = of x ⊓ of y := ext fun _ => rfl
theorem of_sup (x y : Λ) : of (x ⊔ y) = of x ⊔ of y := ext fun _ => rfl
theorem of_sub (x y : Λ) : of (x - y) = of x - of y := ext fun _ => rfl

instance : Limits (Lim Λ) where
  exists_limit {z q a b} h k := by
    let f (k n : ℕ) := (col ((z k).seq n), fun i => col ((q i ⊓ z k).seq n))
    obtain ⟨U, m, B⟩ := (nhds_basis_opens (a, b)).exists_antitone_subbasis
    obtain ⟨j, e⟩ := exists_diagonal_nat (l := hyperfilter ℕ) (p := fun i n k => f k n ∈ U i) fun i => by
      obtain ⟨j, e⟩ := ((h.prodMk_nhds (tendsto_pi_nhds.2 k)).eventually_mem (B.mem i)).exists
      exact (((z j).tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => (q i ⊓ z j).tendsto)).eventually_mem ((m i).2.mem_nhds e)).mono
        fun n h => ⟨j, fun _ l => B.antitone l h⟩
    have t := B.tendsto_right_iff.2 fun i _ => e i
    let y : Lim Λ := ⟨fun n => (z (j n)).seq n, a, t.fst_nhds⟩
    exact ⟨y, rfl, fun i => tendsto_nhds_unique (q i ⊓ y).tendsto (tendsto_pi_nhds.1 t.snd_nhds i)⟩

end Lim
end GaussianFoundations.Places
