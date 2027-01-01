-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.BiproductWidth

/-! # Grading (revealing) by keys -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

/-- Data for reveal with fields `key`, `order`. See `Recording.Reveal.path_nil`, `Recording.Reveal.path_cons`. -/
structure Reveal (S H : Type) where
  /-- Field of `Reveal` with type `S → H`. See `Recording.Reveal.incl_insert`, `Recording.Reveal.select_proj`. -/
  key : S → H
  /-- Field of `Reveal` with type `LinearOrder H`. See `Recording.Reveal.read`, `Recording.Reveal.reindex`. -/
  order : LinearOrder H

namespace Reveal

variable {S H : Type} (k : Reveal S H)
variable {C : Ac} (X : S → C)

/-- In reveal, `reindex` denotes `⟨k.key ∘ i, k.order⟩`. -/
def reindex {S' : Type} (i : S' → S) : Reveal S' H :=
  ⟨k.key ∘ i, k.order⟩

/-- In reveal, `fiber` denotes `{s // k.key s = j}`. See `Recording.Reveal.incl_insert`, `Recording.Reveal.select_proj`. -/
abbrev fiber (j : H) := {s // k.key s = j}

/-- In reveal, `restrict` denotes `X s`. See `Recording.Reveal.incl_insert`, `Recording.Reveal.select_proj`. -/
abbrev restrict (j : H) (s : k.fiber j) := X s

variable [Finite S]

/-- In reveal, `groups` denotes `bipro (k.restrict X j)`. See `Recording.Reveal.select_proj`, `Recording.Reveal.incl_join_inv`. -/
abbrev groups (j : H) := bipro (k.restrict X j)

variable [Finite H]

/-- Construction for reveal used in `Recording.Reveal.incl_join_inv`, `Recording.Reveal.join_hom_proj`. -/
def joinIso : IsoA (bipro (k.groups X)) (bipro X) :=
  (bipro.flatten (fun s : Σ j, k.fiber j => X s.2)).trans
    (bipro.reindex X (Equiv.sigmaFiberEquiv k.key))

open bipro

lemma join_hom_proj (j) (s : k.fiber j) :
    (k.joinIso X).hom ≫ₐ proj X s = proj (k.groups X) j ≫ₐ proj (k.restrict X j) s := by
  let e := Equiv.sigmaFiberEquiv k.key
  change ((flatten (fun s => X (e s))).hom ≫ₐ (bipro.reindex X e).hom) ≫ₐ proj X (e ⟨j,s⟩) = _
  rw [Mor.seq_assoc, reindex_hom_proj X e ⟨j,s⟩]
  exact flatten_hom_proj (fun s => X (e s)) j s

lemma incl_join_inv (j) (s : k.fiber j) :
    incl X s ≫ₐ (k.joinIso X).inv = incl (k.restrict X j) s ≫ₐ incl (k.groups X) j := by
  let e := Equiv.sigmaFiberEquiv k.key
  change incl X (e ⟨j,s⟩) ≫ₐ (bipro.reindex X e).inv ≫ₐ (flatten (fun s => X (e s))).inv = _
  rw [← Mor.seq_assoc, incl_reindex_inv]
  exact incl_flatten_inv (fun s => X (e s)) j s

/-- In reveal, `insert` denotes `incl (k.groups X) j ≫ₐ (k.joinIso X).hom`. See `Recording.Reveal.incl_insert`. -/
def insert (j) : Mor (k.groups X j) (bipro X) :=
  incl (k.groups X) j ≫ₐ (k.joinIso X).hom

/-- In reveal, `select` denotes `(k.joinIso X).inv ≫ₐ proj (k.groups X) j`. See `Recording.Reveal.select_proj`. -/
def select (j) : Mor (bipro X) (k.groups X j) :=
  (k.joinIso X).inv ≫ₐ proj (k.groups X) j

lemma incl_insert (j) (s : k.fiber j) :
    incl (k.restrict X j) s ≫ₐ k.insert X j = incl X s := by
  rw [insert, ← Mor.seq_assoc, ← k.incl_join_inv, Mor.seq_assoc]
  simp

lemma select_proj (j) (s : k.fiber j) :
    k.select X j ≫ₐ proj (k.restrict X j) s = proj X s := by
  rw [select, Mor.seq_assoc, ← k.join_hom_proj, ← Mor.seq_assoc]
  simp

/-- Projector onto a fiber. -/
def mask (j : H) : Mor (bipro X) (bipro X) := by
  classical
  exact bipro.map fun s => if k.key s = j then aid (X s) else 0

variable {X} [Abel C] [Measured C] [LengthComplete C] (F : Score (Sb (bipro X)))

/-- In reveal, `Loss` denotes `∀ j t, (k.mask X j).Sends (F.ge (t + L)) (F.ge t)`. -/
def Loss (L : ℝ) : Prop :=
  ∀ j t, (k.mask X j).Sends (F.ge (t + L)) (F.ge t)

/-- Scores after grading. -/
def read (j) : Score (Sb (k.groups X j)) :=
  ((k.joinIso X).symm.score F).head k.order j

/-- Grade and then sum back. -/
def step : Score (Sb (bipro X)) :=
  (k.joinIso X).score (Score.direct (k.read F))

/-- Newest reveal first. -/
def path (F : Score (Sb (bipro X))) (p : List (Reveal S H)) : Score (Sb (bipro X)) :=
  p.foldr (fun k => k.step) F

@[simp] lemma path_nil : path F ([] : List (Reveal S H)) = F := rfl

@[simp] lemma path_cons (p : List (Reveal S H)) :
    path F (k :: p) = k.step (path F p) := rfl

end Reveal

end OAI.NumberTheory.Langlands.Recording
