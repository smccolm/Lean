-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.GeneratedClasses
import GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {L L' L'' : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {P Q : Class L} {P' : Class L'} {X Y : L.Sub ι}

/-- Structure for partial embeddings with fields `toFun`, `map_inf`, `map_map`, `map_comap`. See `PHom.mono`. -/
structure PHom (P : Class L) (L' : Lin) where
  /-- Field of `PHom` used by `PHom.mono`, `PHom.map_pi`. -/
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι
  map_inf {ι : Type} [Finite ι] {X Y : L.Sub ι} : P X → P Y → toFun (X ⊓ Y) = toFun X ⊓ toFun Y
  map_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : P X → toFun (X.map f) = (toFun X).map f
  map_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub κ} : P X → toFun (X.comap f) = (toFun X).comap f

instance : CoeFun (PHom P L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨@PHom.toFun _ _ _⟩

/-- Construction for partial embeddings used in `Hom.toPHom_apply`, `PHom.id`. -/
def Hom.toPHom (φ : Hom L L') (P : Class L) : PHom P L' := ⟨fun X => φ X, by simp, by simp, by simp⟩

@[simp] theorem Hom.toPHom_apply (φ : Hom L L') : φ.toPHom P X = φ X := rfl

namespace PHom
variable (φ : PHom P L')
attribute [simp] map_inf map_map map_comap

@[simp] theorem map_top : φ (⊤ : L.Sub ι) = ⊤ := (φ.map_comap (0 : Mat ι ι) P.top).trans (comap_zero_mat _)
@[simp] theorem map_bot : φ (⊥ : L.Sub ι) = ⊥ := by simpa only [map_zero_mat] using φ.map_map (0 : Mat ι ι) P.top
@[simp] theorem map_prod {Y : L.Sub κ} (h : P X) (h' : P Y) : φ (X.prod Y) = (φ X).prod (φ Y) := by simp (disch := in_class) [prod]
@[simp] theorem map_sup (h : P X) (h' : P Y) : φ (X ⊔ Y) = φ X ⊔ φ Y := by simp (disch := in_class) [Lin.Sub.sup_eq_map]
theorem mono (h : P X) (h' : P Y) (l : X ≤ Y) : φ X ≤ φ Y := by rw [← inf_eq_left, ← φ.map_inf h h', inf_eq_left.2 l]
@[simp] theorem map_finsetInf {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : φ (s.inf X) = s.inf fun a => φ (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simp only [Finset.inf_cons, φ.map_inf h.1 (P.finsetInf h.2), ih h.2]
@[simp] theorem map_finsetSup {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : φ (s.sup X) = s.sup fun a => φ (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simp only [Finset.sup_cons, φ.map_sup h.1 (P.finsetSup h.2), ih h.2]
@[simp] theorem map_inter {X : α → L.Sub ι} (h : ∀ a, P (X a)) : φ (inter X) = inter fun a => φ (X a) := φ.map_finsetInf fun a _ => h a
@[simp] theorem map_reindex (e : ι ≃ κ) (h : P X) : φ (X.reindex e) = (φ X).reindex e := φ.map_comap _ h
@[simp] theorem map_pi {X : α → L.Sub ι} (h : ∀ a, P (X a)) : φ (pi X) = pi fun a => φ (X a) :=
  (φ.map_inter fun a => P.comap (h a)).trans (by simp [h, Lin.Sub.pi])
@[simp] theorem map_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (h : ∀ a, P (X a)) :
    φ (sigma X) = sigma fun a => φ (X a) := (φ.map_inter fun a => P.comap (h a)).trans (by simp [h, sigma])
@[simp] theorem map_left (h : P X) : φ (X.left κ) = (φ X).left κ := (φ.map_inter fun _ => P.comap h).trans (by simp [h, left])
@[simp] theorem map_right (h : P X) : φ (X.right κ) = (φ X).right κ := φ.map_pi fun _ => h
@[simp] theorem map_pow {Q : L.Sub Unit} (h : P Q) : φ (Q.pow κ) = (φ Q).pow κ := (φ.map_inter fun _ => P.comap h).trans (by simp [h, pow])
@[simp] theorem map_tens {Y : L.Sub κ} (h : P X) (h' : P Y) : φ (X.tens Y) = (φ X).tens (φ Y) := by simp (disch := in_class) [tens]

/-- `(Hom.id L).toPHom P`, as used in `PHom.id_apply`, `SameRanks.rk_eval`. -/
def id (P : Class L) : PHom P L := (Hom.id L).toPHom P

/-- Construction for partial embeddings used in `PHom.restrict_apply`, `PartialRankEmbedding.restrict`. -/
def restrict (l : Q ≤ P) : PHom Q L' :=
  ⟨fun X => φ X, fun h h' => φ.map_inf (l h) (l h'), fun f _ h => φ.map_map f (l h), fun f _ h => φ.map_comap f (l h)⟩

/-- Construction for partial embeddings used in `PHom.preimage_apply`, `PartialRankEmbedding.closed_preimage`. -/
def preimage (P' : Class L') : Class L :=
  P.sep (fun X => P' (φ X)) (by simp) (fun _ _ h h' => φ.map_inf h h' ▸ P'.inf) (fun f _ h => φ.map_map f h ▸ P'.map)
    fun f _ h => φ.map_comap f h ▸ P'.comap

/-- Construction for partial embeddings used in `PHom.range_self`, `PHom.range_apply`. -/
def range : Class L' where
  Mem Y := ∃ X, P X ∧ φ X = Y
  top := ⟨⊤, by simp⟩
  inf := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => ⟨_, P.inf h h', by rw [φ.map_inf h h', e, e']⟩
  map {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, P.map (f := f) h, by rw [φ.map_map f h, e]⟩
  comap {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, P.comap (f := f) h, by rw [φ.map_comap f h, e]⟩

/-- Construction for partial embeddings used in `PHom.equalizer_apply`. -/
def equalizer (ψ : PHom Q L') : Class L :=
  (P ⊓ Q).sep (fun X => φ X = ψ X) (by simp) (by simp +contextual) (by simp +contextual) (by simp +contextual)

/-- Construction for partial embeddings used in `PHom.comp_apply`, `PartialRankEmbedding.comp`. -/
def comp (ψ : PHom P' L'') (φ : PHom P L') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → P' (φ X)) : PHom P L'' :=
  ⟨fun X => ψ (φ X), fun h h' => by rw [φ.map_inf h h', ψ.map_inf (m h) (m h')], fun f _ h => by rw [φ.map_map f h, ψ.map_map f (m h)],
    fun f _ h => by rw [φ.map_comap f h, ψ.map_comap f (m h)]⟩

@[simp] theorem id_apply : id P X = X := rfl
@[simp] theorem restrict_apply (l : Q ≤ P) : φ.restrict l X = φ X := rfl
@[simp] theorem preimage_apply : φ.preimage P' X ↔ P X ∧ P' (φ X) := .rfl
theorem range_apply {Y : L'.Sub ι} : φ.range Y ↔ ∃ X, P X ∧ φ X = Y := .rfl
@[simp] theorem range_self (h : P X) : φ.range (φ X) := ⟨X, h, rfl⟩
@[simp] theorem equalizer_apply (ψ : PHom Q L') : φ.equalizer ψ X ↔ (P X ∧ Q X) ∧ φ X = ψ X := .rfl
@[simp] theorem comp_apply (ψ : PHom P' L'') (m) : ψ.comp φ m X = ψ (φ X) := rfl

/-- Construction for partial embeddings used in `PHom.toHom_apply`, `PartialRankEmbedding.compEmb`. -/
def toHom (φ : PHom (⊤ : Class L) L') : Hom L L' := .mk' (fun X => φ X) (by simp) (by simp) (by simp)

@[simp] theorem toHom_apply (φ : PHom (⊤ : Class L) L') : φ.toHom X = φ X := rfl

end PHom

variable [Ranked L] [Ranked L'] [Ranked L'']

/-- Structure for partial embeddings with fields `rk_eq`. See `Emb.compPEmb_apply`. -/
structure PartialRankEmbedding (P : Class L) (L' : Lin) [Ranked L'] extends PHom P L' where
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → rk (toFun X) = rk X

instance : CoeFun (PartialRankEmbedding P L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @PHom.toFun _ _ _ φ.toPHom⟩

/-- Construction for partial embeddings used in `Emb.toPEmb_apply`, `Emb.compPEmb`. -/
def Emb.toPartialRankEmbedding (φ : Emb L L') (P : Class L) : PartialRankEmbedding P L' := ⟨φ.toPHom P, by simp⟩

@[simp] theorem Emb.toPEmb_apply (φ : Emb L L') : φ.toPartialRankEmbedding P X = φ X := rfl

namespace PartialRankEmbedding
variable (φ : PartialRankEmbedding P L')
attribute [simp] rk_eq

@[simp] theorem exc_apply_apply (h : P X) (h' : P Y) : exc (φ X) (φ Y) = exc X Y := by rw [exc, exc, ← φ.map_sup h h', φ.rk_eq h', φ.rk_eq (P.sup h h')]
@[simp] theorem dist_eq (h : P X) (h' : P Y) : dist (φ X) (φ Y) = dist X Y := by simp [dist_eq_excess_add_excess, h, h']
@[simp] theorem le_iff (h : P X) (h' : P Y) : φ X ≤ φ Y ↔ X ≤ Y := by simp only [← excess_eq_zero₂, φ.exc_apply_apply h h']
@[simp] theorem eq_iff (h : P X) (h' : P Y) : φ X = φ Y ↔ X = Y := by simp [le_antisymm_iff, h, h']
theorem lipschitzOn : LipschitzOnWith 1 (fun X : L.Sub ι => φ X) {X | P X} := .mk_one fun _ h _ h' => (φ.dist_eq h h').le
theorem continuousOn : ContinuousOn (fun X : L.Sub ι => φ X) {X | P X} := φ.lipschitzOn.continuousOn
theorem continuous {T : Type*} [TopologicalSpace T] {X : T → L.Sub ι} (h : ∀ t, P (X t)) (c : Continuous X) : Continuous fun t => φ (X t) :=
  φ.continuousOn.comp_continuous c h
theorem uniformContinuous {T : Type*} [UniformSpace T] {X : T → L.Sub ι} (h : ∀ t, P (X t)) (c : UniformContinuous X) :
    UniformContinuous fun t => φ (X t) := by
  simpa only [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero, φ.dist_eq (h _) (h _)] using c
theorem tendsto_iff {T : Type*} {l : Filter T} {Y : T → L.Sub ι} (h : ∀ᶠ t in l, P (Y t)) (h' : P X) :
    Tendsto (fun t => φ (Y t)) l (𝓝 (φ X)) ↔ Tendsto Y l (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero, tendsto_iff_dist_tendsto_zero (a := X)]; exact tendsto_congr' (h.mono fun _ h => φ.dist_eq h h')

/-- Construction for partial embeddings used in `PartialRankEmbedding.id_apply`, `Curve.sameRanks`. -/
def id (P : Class L) : PartialRankEmbedding P L := ⟨.id P, fun _ => rfl⟩
/-- Construction for partial embeddings used in `PartialRankEmbedding.restrict_apply`, `PartialRankEmbedding.sameRanks`. -/
def restrict (l : Q ≤ P) : PartialRankEmbedding Q L' := ⟨φ.toPHom.restrict l, fun h => φ.rk_eq (l h)⟩
/-- Construction for partial embeddings used in `PartialRankEmbedding.comp_apply`, `PartialRankEmbedding.compEmb`. -/
def comp (ψ : PartialRankEmbedding P' L'') (φ : PartialRankEmbedding P L') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → P' (φ X)) : PartialRankEmbedding P L'' :=
  ⟨ψ.toPHom.comp φ.toPHom m, fun h => (ψ.rk_eq (m h)).trans (φ.rk_eq h)⟩
/-- Construction for partial embeddings used in `Emb.compPEmb_apply`. -/
def _root_.GaussianFoundations.Emb.compPEmb (ψ : Emb L' L'') (φ : PartialRankEmbedding P L') : PartialRankEmbedding P L'' := (ψ.toPartialRankEmbedding ⊤).comp φ fun _ _ _ _ => trivial
/-- Construction for partial embeddings used in `PartialRankEmbedding.compEmb_apply`, `PartialRankEmbedding.toEmb`. -/
def compEmb (ψ : PartialRankEmbedding P' L'') (φ : Emb L L') (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), P' (φ X)) : Emb L L'' :=
  ⟨(ψ.comp (φ.toPartialRankEmbedding ⊤) fun _ _ X _ => m X).toHom, fun X => (ψ.rk_eq (m X)).trans (φ.rk_eq X)⟩

@[simp] theorem id_apply : id P X = X := rfl
@[simp] theorem restrict_apply (l : Q ≤ P) : φ.restrict l X = φ X := rfl
@[simp] theorem comp_apply (ψ : PartialRankEmbedding P' L'') (m) : ψ.comp φ m X = ψ (φ X) := rfl
@[simp] theorem _root_.GaussianFoundations.Emb.compPEmb_apply (ψ : Emb L' L'') : ψ.compPEmb φ X = ψ (φ X) := rfl
@[simp] theorem compEmb_apply (ψ : PartialRankEmbedding P' L'') (φ : Emb L L') (m) : ψ.compEmb φ m X = ψ (φ X) := rfl

private theorem inv_apply (h : P X) : Function.invFunOn (fun X : L.Sub ι => φ X) {X | P X} (φ X) = X :=
  Set.InjOn.leftInvOn_invFunOn (f := fun X : L.Sub ι => φ X) (s := {X | P X}) (fun _ h _ h' => (φ.eq_iff h h').1) h

/-- Construction for partial embeddings used in `PartialRankEmbedding.symm_mem`, `PartialRankEmbedding.symm_apply_apply`. -/
def symm : PartialRankEmbedding φ.range L where
  toFun := Function.invFunOn (fun X => φ X) {X | P X}
  map_inf := by rintro _ _ _ _ ⟨X, h, rfl⟩ ⟨Y, h', rfl⟩; simp only [← φ.map_inf h h', φ.inv_apply, h, h', P.inf h h']
  map_map := by rintro _ _ _ _ f _ ⟨X, h, rfl⟩; simp only [← φ.map_map f h, φ.inv_apply, h, P.map h]
  map_comap := by rintro _ _ _ _ f _ ⟨X, h, rfl⟩; simp only [← φ.map_comap f h, φ.inv_apply, h, P.comap h]
  rk_eq := by rintro _ _ _ ⟨X, h, rfl⟩; simp only [φ.inv_apply h, φ.rk_eq h]

@[simp] theorem symm_apply_apply (h : P X) : φ.symm (φ X) = X := φ.inv_apply h
@[simp] theorem symm_mem {Y : L'.Sub ι} : φ.range Y → P (φ.symm Y) := by rintro ⟨X, h, rfl⟩; simp [h]
@[simp] theorem apply_symm_apply {Y : L'.Sub ι} : φ.range Y → φ (φ.symm Y) = Y := by rintro ⟨X, h, rfl⟩; simp [h]

theorem closed_range [Complete L] (c : P.Closed) : φ.range.Closed := fun ι _ => by
  have := (c ι).completeSpace_coe
  convert (Isometry.of_dist_eq (f := fun X : {X : L.Sub ι | P X} => φ X.1) fun X Y => φ.dist_eq X.2 Y.2).isClosedEmbedding.isClosed_range
  ext; simp [PHom.range_apply]

theorem closed_preimage (c : P.Closed) (c' : P'.Closed) : (φ.preimage P').Closed := fun ι _ =>
  φ.continuousOn.preimage_isClosed_of_isClosed (c ι) (c' ι)

end PartialRankEmbedding
end GaussianFoundations
