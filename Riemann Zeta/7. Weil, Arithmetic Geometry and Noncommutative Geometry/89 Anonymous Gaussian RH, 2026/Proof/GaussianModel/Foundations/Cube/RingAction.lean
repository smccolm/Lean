-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.LinearAlgebra.Homomorphisms

noncomputable section
namespace GaussianFoundations.Cube
open Lin.Sub

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {ι κ μ : Type}

/-- Construction for ring action used in `Cube.act_mul`, `Cube.act_one`. -/
def act [Fintype κ] (f : Matrix ι κ R) : (κ → M) →+ (ι → M) :=
  .mk' (fun x i => ∑ k, f i k • x k) fun x y => by ext; simp [Finset.sum_add_distrib]

theorem act_apply [Fintype κ] (f : Matrix ι κ R) (x : κ → M) (i) : act f x i = ∑ k, f i k • x k := rfl

@[simp] theorem act_mul [Fintype κ] [Fintype μ] (f : Matrix ι κ R) (g : Matrix κ μ R) (x : μ → M) :
    act (f * g) x = act f (act g x) := by
  ext; simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
@[simp] theorem act_one [Fintype κ] [DecidableEq κ] (x : κ → M) : act (1 : Matrix κ κ R) x = x := by
  ext; simp [act_apply, Matrix.one_apply]
@[simp] theorem act_zero [Fintype κ] (x : κ → M) : act (0 : Matrix ι κ R) x = 0 := by ext; simp [act_apply]
@[simp] theorem act_neg [Fintype κ] (f : Matrix ι κ R) (x : κ → M) : act (-f) x = -act f x := by
  ext; simp [act_apply]
@[simp] theorem act_fromRows [Fintype κ] (f : Matrix ι κ R) (g : Matrix μ κ R) (x : κ → M) :
    act (f.fromRows g) x = Sum.elim (act f x) (act g x) := by ext (i | i) <;> rfl
@[simp] theorem act_fromCols [Fintype κ] [Fintype μ] (f : Matrix ι κ R) (g : Matrix ι μ R) (x : κ ⊕ μ → M) :
    act (f.fromCols g) x = act f (fun k => x (.inl k)) + act g fun k => x (.inr k) := by
  ext; simp [act_apply]

variable (R) in
/-- Construction for ring action used in `Cube.act_ofMat`, `Cube.image_ofMat`. -/
def ofMat (f : Mat κ ι) : Matrix ι κ R := .of fun i k => f.row i k

@[simp] theorem act_ofMat [Fintype κ] (f : Mat κ ι) (x : κ → M) : act (ofMat R f) x = f.app x := by
  ext; simp [act_apply, ofMat, Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
    Int.cast_smul_eq_zsmul]

variable (R) in
/-- Conditions for ring action with fields `graph`. See `Cube.mem_image`. -/
class Acts (L : Lin) [Module R L.M] : Prop where
  graph (r : R) : ∃ X : L.Sub (Unit ⊕ Unit), ∀ x, x ∈ X ↔ r • x (.inl ()) = x (.inr ())

variable {L : Lin} [Module R L.M] [Acts R L] [Fintype ι] [Fintype κ] [Fintype μ]

theorem exists_graph (f : Matrix ι κ R) :
    ∃ X : L.Sub (κ ⊕ ι), ∀ x, x ∈ X ↔ (act f fun k => x (.inl k)) = fun i => x (.inr i) := by
  choose G hG using Acts.graph (R := R) (L := L)
  refine ⟨(inter fun p : ι × κ => (G (f p.1 p.2)).comap
    (.pull (Sum.elim (fun _ => .inl p.2) fun _ => .inr p) : Mat (κ ⊕ ι × κ) _)).map
      (.pair .fst (.of fun x i => ∑ k, x (.inr (i, k)))), fun x => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨y, h, rfl⟩; ext; simp_all [act_apply]
  · exact ⟨Sum.elim (fun k => x (.inl k)) fun p => f p.1 p.2 • x (.inl p.2), by simp [hG],
      by simpa [funext_iff, act_apply] using h⟩

/-- Construction for ring action used in `Cube.mem_image`, `Cube.image_one`. -/
def image (f : Matrix ι κ R) (X : L.Sub κ) : L.Sub ι := ⟨X.group.map (act f), by
  obtain ⟨G, hG⟩ := exists_graph (L := L) f
  convert ((G ⊓ X.comap .fst).map .snd).isSub; ext y
  exact ⟨fun ⟨x, h, e⟩ => ⟨Sum.elim x y, by simpa [hG, e] using h, by simp⟩, by aesop⟩⟩

/-- Construction for ring action used in `Cube.mem_preimage`, `Cube.preimage_ofMat`. -/
def preimage (f : Matrix ι κ R) (X : L.Sub ι) : L.Sub κ := ⟨X.group.comap (act f), by
  obtain ⟨G, hG⟩ := exists_graph (L := L) f
  convert ((G ⊓ X.comap .snd).map .fst).isSub; ext y
  exact ⟨fun h => ⟨Sum.elim y (act f y), by simpa [hG] using h, by simp⟩, by aesop⟩⟩

/-- `preimage f ⊥`, as used in `Cube.rk_kernel_add_image`, `Cube.Form.sub_ker`. -/
abbrev kernel (f : Matrix ι κ R) : L.Sub κ := preimage f ⊥

@[simp] theorem mem_image {f : Matrix ι κ R} {X : L.Sub κ} {y} : y ∈ image f X ↔ ∃ x ∈ X, act f x = y := .rfl
@[simp] theorem mem_preimage {f : Matrix ι κ R} {X : L.Sub ι} {x} : x ∈ preimage f X ↔ act f x ∈ X := .rfl

theorem image_image (f : Matrix ι κ R) (g : Matrix κ μ R) (X : L.Sub μ) :
    image f (image g X) = image (f * g) X := by ext; simp
@[simp] theorem image_one [DecidableEq κ] (X : L.Sub κ) : image (1 : Matrix κ κ R) X = X := by ext; simp
@[simp] theorem image_ofMat (f : Mat κ ι) (X : L.Sub κ) : image (ofMat R f) X = X.map f := by ext; simp
@[simp] theorem preimage_ofMat (f : Mat κ ι) (X : L.Sub ι) : preimage (ofMat R f) X = X.comap f := by ext; simp

/-- Construction for ring action used in `Cube.mem_const`, `Cube.const_elim`. -/
def const (c : κ → L.Sub Unit) : L.Sub κ := inter fun k => (c k).comap (.pull fun _ => k)

@[simp] theorem mem_const {c : κ → L.Sub Unit} {x} : x ∈ const c ↔ ∀ k, (fun _ => x k) ∈ c k := by simp [const]

theorem rk_kernel_add_image [Ranked L] (f : Matrix ι κ R) (X : L.Sub κ) :
    rk (X ⊓ kernel f) + rk (image f X) = rk X := by
  classical
  have h := rk_exact .snd (image ((1 : Matrix κ κ R).fromRows f) X)
  rw [← rk_map_eq (f := .fst) (X := _ ⊓ _), ← rk_map_eq (f := .fst) (X := image _ _)] at h
  · convert h using 3 <;> ext <;> aesop
  all_goals aesop

end GaussianFoundations.Cube
