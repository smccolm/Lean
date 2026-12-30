-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.LargeMatrices

noncomputable section
namespace GaussianFoundations.Theta
open Lin.Sub
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L) {ι κ : Type}

/-- `∀ n : ℕ, Matrix (κ × Fin n !) (ι × Fin n !) K`, as used in `Theta.op_apply`, `Theta.mem_plot`. -/
abbrev Big (K κ ι : Type) := ∀ n : ℕ, Matrix (κ × Fin n !) (ι × Fin n !) K

/-- `i.1 * N + i.2`, as used in `Theta.Bubble.index_lt`, `Theta.Bubble.index_inj`. -/
def index {m N : ℕ} (i : Fin m × Fin N) : ℕ := i.1 * N + i.2

open Classical in
/-- Construction for block matrices used in `Theta.block_val`, `Theta.op_apply`. -/
def block (a : Big K κ ι) (k : κ) (i : ι) : Large K :=
  if h : (fun n => (a n).submatrix (k, ·) (i, ·)) ∈ Large K then ⟨_, h⟩ else 0

theorem block_val {a : Big K κ ι} (h : Admissible a) (k i n p q) : (block a k i).1 n p q = a n (k, p) (i, q) := by
  unfold block; split_ifs with e
  exacts [rfl, (e (h.imp fun _ h v n _ _ => h v n _ _)).elim]

variable [Fintype ι] [Fintype κ] {a : Big K κ ι}

/-- Construction for block matrices used in `Theta.op_apply`, `Theta.mem_plot`. -/
def op (a : Big K κ ι) : (ι → L.M) →+ (κ → L.M) :=
  .mk' (fun x k => ∑ i, 𝓜.act (block a k i) (x i)) fun x y => by ext; simp [Finset.sum_add_distrib]

omit [Fintype κ] in
theorem op_apply (x k) : op 𝓜 a x k = ∑ i, 𝓜.act (block a k i) (x i) := rfl

/-- Construction for block matrices used in `Theta.mem_plot`, `Theta.class_plot`. -/
def plot (a : Big K κ ι) : L.Sub (ι ⊕ κ) :=
  (inter fun p : κ × ι => (𝓜.graph (block a p.1 p.2)).comap (.pull (Sum.map (fun _ => p.2) fun _ => p))).map
    (.pair .fst (.of fun x k => ∑ i, x (.inr (k, i))))

/-- `(plot 𝓜 a ⊓ X.comap .fst).map .snd`, as used in `Theta.mem_image`, `Theta.class_image`. -/
def image (a : Big K κ ι) (X : L.Sub ι) : L.Sub κ := (plot 𝓜 a ⊓ X.comap .fst).map .snd
/-- `(plot 𝓜 a ⊓ Y.comap .snd).map .fst`, as used in `Theta.mem_preimage`, `Theta.class_preimage`. -/
def preimage (a : Big K κ ι) (Y : L.Sub κ) : L.Sub ι := (plot 𝓜 a ⊓ Y.comap .snd).map .fst

variable {𝓜}

@[simp] theorem mem_plot {x} : x ∈ plot 𝓜 a ↔ op 𝓜 a (fun i => x (.inl i)) = fun k => x (.inr k) := by
  constructor
  · rintro ⟨y, h, rfl⟩
    replace h := mem_inter.1 h
    ext k; simp_all [𝓜.mem_graph, op_apply]
  · refine fun h => ⟨Sum.elim (fun i => x (.inl i)) fun p => 𝓜.act (block a p.1 p.2) (x (.inl p.2)), by simp [𝓜.mem_graph], ?_⟩
    ext (i | k)
    · simp
    · simpa [op_apply] using congrFun h k

@[simp] theorem mem_image {X : L.Sub ι} {y} : y ∈ image 𝓜 a X ↔ ∃ x ∈ X, op 𝓜 a x = y :=
  ⟨by rintro ⟨x, h, rfl⟩; exact ⟨_, h.2, by simpa using h.1⟩, fun ⟨x, h, e⟩ => ⟨Sum.elim x y, by simpa using ⟨e, h⟩, by simp⟩⟩

@[simp] theorem mem_preimage {Y : L.Sub κ} {x} : x ∈ preimage 𝓜 a Y ↔ op 𝓜 a x ∈ Y :=
  ⟨by rintro ⟨x, h, rfl⟩; simp_all, fun h => ⟨Sum.elim x (op 𝓜 a x), by simpa using h, by simp⟩⟩

variable {P : Class L} (h : ∀ a, P (𝓜.graph a))
include h

theorem class_plot : P (plot 𝓜 a) := P.map (P.inter fun _ => P.comap (h _))
theorem class_image {X : L.Sub ι} (hX : P X) : P (image 𝓜 a X) := P.map (P.inf (class_plot h) (P.comap hX))
theorem class_preimage {Y : L.Sub κ} (hY : P Y) : P (preimage 𝓜 a Y) := P.map (P.inf (class_plot h) (P.comap hY))

end GaussianFoundations.Theta
