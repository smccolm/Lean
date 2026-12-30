-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Frames.Charts
import GaussianModel.Foundations.Categories.Frames.StrictSubspaces

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Statement Bridge Lin.Sub Sorts
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Braided] [Sorted ι] {A B Q T U V V' : S} {L : Lin} [World L]
  {κ ν : Type} [Finite κ] [Finite ν]

scoped instance instIsIsoMapWhiskerRight (u : U ⟶ V) [IsIso (ι.map u)] : IsIso (ι.map (u ▷ Q)) := by rw [Functor.Monoidal.map_whiskerRight]; infer_instance
scoped instance instIsIsoMapWhiskerLeft (u : U ⟶ V) [IsIso (ι.map u)] : IsIso (ι.map (Q ◁ u)) := by rw [Functor.Monoidal.map_whiskerLeft]; infer_instance
scoped instance instIsIsoMapComp (u : U ⟶ V) (v : V ⟶ A) [IsIso (ι.map u)] [IsIso (ι.map v)] : IsIso (ι.map (u ≫ v)) := by rw [ι.map_comp]; infer_instance

variable (ι) in
/-- Structure for strict factors with fields `spec`, `u`. See `Cat.Frames.Pad.sat`. -/
structure Pad (V A : S) where
  /-- Parameters of `Pad` shared by the fields that follow. -/
  {P : S}
  spec : Spectator (ι.obj P)
  /-- Field of `Pad` used by `Cat.Frames.Pad.apply_eq`, `Cat.Frames.Pad.apply_sim`. -/
  u : P ⊗ V ⟶ A
  [iso : IsIso (ι.map u)]

namespace Pad
attribute [instance] iso
variable (p : Pad ι V A) (q : Pad ι A B) (s : Spectator (ι.obj Q)) (X : SumSubobject (ι.obj V) κ)

/-- Construction for strict factors used in `Cat.Frames.Pad.sat`, `Cat.Frames.Pad.reads`. -/
def hom : Hom (lin (ι.obj V)) (lin (ι.obj A)) := (pushHom (μ ι _ V ≫ ι.map p.u)).comp (upHom p.spec (bundle V))

instance : CoeFun (Pad ι V A) fun _ => ∀ {κ : Type} [Finite κ], SumSubobject (ι.obj V) κ → SumSubobject (ι.obj A) κ := ⟨fun p => @Lax.toFun _ _ p.hom.toLax⟩

/-- `.mk s (𝟙 _)`, as used in `Cat.Frames.Pad.braid_left`, `Cat.Frames.Pad.beside_left`. -/
abbrev left : Pad ι V (Q ⊗ V) := .mk s (𝟙 _)
/-- `.mk s (β_ Q V).hom`, as used in `Cat.Frames.Pad.braid_right`, `Cat.Frames.Pad.beside_right`. -/
abbrev right : Pad ι V (V ⊗ Q) := .mk s (β_ Q V).hom
/-- Construction for strict factors used in `Cat.Frames.Pad.of_apply`, `Cat.Frames.Pad.beside_of`. -/
abbrev of (e : V ⟶ A) [IsIso (ι.map e)] : Pad ι V A :=
  .mk ⟨Sorted.const _, (adds_iso rank (ε ι)).symm.trans Spectator.unit.rank⟩ ((λ_ V).hom ≫ e)
/-- Construction for strict factors used in `Cat.Frames.Pad.trans_apply`, `Cat.Frames.Pad.chart_trans`. -/
abbrev trans : Pad ι V B := .mk (spec_tensor q.spec p.spec) ((α_ _ _ _).hom ≫ q.P ◁ p.u ≫ q.u)
/-- `.mk p.spec ((α_ _ _ _).inv ≫ p.u ▷ T)`, as used in `Cat.Frames.Pad.beside_of`, `Cat.Frames.Pad.beside_left`. -/
abbrev beside (T : S) : Pad ι (V ⊗ T) (A ⊗ T) := .mk p.spec ((α_ _ _ _).inv ≫ p.u ▷ T)

theorem apply_eq : p X = push (μ ι _ V ≫ ι.map p.u) (up _ X) := rfl

theorem apply_sim (m : κ → (U ⟶ V)) : p (sim ι m) = sim ι fun i => p.P ◁ m i ≫ p.u := by
  simp only [apply_eq, sim, up_im, push_im]; exact im_eq_im (μ ι _ U) (by simp)

theorem congr {p p' : Pad ι V A} (v : p.P ⟶ p'.P) [IsIso (ι.map v)] (e : p.u = v ▷ V ≫ p'.u) : p X = p' X := by
  obtain ⟨E, f, -, rfl⟩ := exists_im X
  simp only [apply_eq, up_im, push_im]; exact im_eq_im (ι.map v ▷ E) (by simp [e, ← whisker_exchange_assoc])

theorem trans_apply : p.trans q X = q (p X) := by
  obtain ⟨E, f, -, rfl⟩ := exists_im X
  simp only [apply_eq, up_im, push_im]; refine (im_eq_im ((α_ _ _ E).inv ≫ μ ι _ _ ▷ E) fun i => ?_).symm
  simp [← whisker_exchange_assoc]

theorem of_apply (e : V ⟶ A) [IsIso (ι.map e)] : of (ι := ι) e X = push (ι.map e) X := by
  obtain ⟨E, f, -, rfl⟩ := exists_im X
  simp only [apply_eq, up_im, push_im]; refine (im_eq_im ((λ_ E).inv ≫ ε ι ▷ E) fun i => ?_).symm
  simp [← whisker_exchange_assoc]

theorem beside_of (e : V ⟶ A) [IsIso (ι.map e)] (X : SumSubobject (ι.obj (V ⊗ T)) κ) : (of (ι := ι) e).beside T X = push (ι.map (e ▷ T)) X := by
  rw [← of_apply]; exact congr X (𝟙 _) (by simp)

theorem beside_trans (X : SumSubobject (ι.obj (V ⊗ T)) κ) : (p.trans q).beside T X = q.beside T (p.beside T X) := by
  rw [← trans_apply (p.beside T)]; exact congr X (𝟙 _) (by dsimp; monoidal)

theorem beside_right : p.beside Q (right s X) = right s (p X) := by
  rw [← trans_apply, ← trans_apply]; exact congr X (β_ _ _).hom (by simp [← comp_whiskerRight_assoc])

theorem beside_left (v : Spectator (ι.obj V)) (a : Spectator (ι.obj A)) (X : SumSubobject (ι.obj T) κ) : p.beside T (left v X) = left a X := by
  rw [← trans_apply]; exact congr X p.u (by simp)

theorem braid_left : push (ι.map (β_ Q V).hom) (left s X) = right s X := by simp [apply_eq]
theorem braid_right : push (ι.map (β_ V Q).hom) (right s X) = left s X := by simp [apply_eq]

include p in
theorem spec_iff : Spectator (ι.obj V) ↔ Spectator (ι.obj A) :=
  have e : rank (ι.obj A) = rank (ι.obj V) := by rw [← adds_iso rank (ι.map p.u), rank_tensor, p.spec.rank, one_mul]
  ⟨fun h => ⟨Sorted.const _, e.trans h.rank⟩, fun h => ⟨Sorted.const _, e.symm.trans h.rank⟩⟩

@[simp] theorem rank_apply_eq_strict : rnk (p X) = rnk X := by rw [apply_eq, size_push, subobjectRank_up p.spec (bundle V)]
@[simp] theorem degree_apply_eq_strict : dgr (p X) = dgr X := by rw [apply_eq, size_push, degree_up₂ p.spec (bundle V)]

variable {X} in
theorem sat (h : Sat X ⊤) : Sat (p X) ⊤ := p.hom.map_top (ι := κ) ▸ (h.times p.spec.bundle (bundle V) ⊤).push _

variable {X} in
theorem strict [Preadditive S] [HasFiniteBiproducts S] [ι.Additive] : strict ι V X → strict ι A (p X) :=
  fun ⟨_, m, e⟩ => ⟨_, _, e ▸ (p.apply_sim m).symm⟩

/-- Construction for strict factors used in `Cat.Frames.Pad.chart_apply`, `Cat.Frames.Pad.chart_trans`. -/
def chart (c : Chart L (ι.obj A)) : Chart L (ι.obj V) := ⟨c.toHom.comp p.hom, p.spec_iff.2 c.spec, by simp⟩

@[simp] theorem chart_apply (c : Chart L (ι.obj A)) : p.chart c X = c (p X) := rfl

theorem chart_trans (c : Chart L (ι.obj (B ⊗ T))) : (p.beside T).chart ((q.beside T).chart c) = ((p.trans q).beside T).chart c :=
  chart_ext fun X => congrArg (c ·) (beside_trans p q X).symm

theorem isQuot {X' X : SumSubobject (ι.obj V) κ} {E} (s : Sat X' ⊤) (q : IsQuot X' X E) :
    ∃ E', IsQuot (p X') (p X) E' ∧ Statement.slopes E' = Statement.slopes E :=
  ⟨_, ((isQuot_top _).times p.spec.bundle (bundle V) q).push _, by simp [slopes_const_tensor p.spec.const (bundle_quot s q), p.spec.rank]⟩

theorem keeps {c : Chart L (ι.obj A)} (h : Keeps c) : Keeps (p.chart c) :=
  ⟨fun _ => h.bdl _, fun s => by simpa using h.ht_eq (p.sat s), fun s t q w =>
    let ⟨_, q, e⟩ := p.isQuot s q; (h.h0_eq (p.sat s) (p.sat t) q w).trans (by rw [h₀, e, h₀])⟩

theorem reads [Sheaves L] {C : Constants L} {I : Type} {A' : I → L.Sub Unit} {σ : Sections C A'} {c : Chart L (ι.obj A)} {F : SumSubobject _ κ} {Y} :
    Reads σ (p.chart c) F Y → Reads σ c (p F) fun k => p (Y k) := by
  rintro ⟨_, ⟨f, s⟩, r⟩; rw [Hom.map_map]; exact ⟨_, .mk f (p.sat s), r⟩

end Pad

omit [Sorted ι] in
theorem ten_sim_sim (m : κ → (U ⟶ V)) (n : ν → (Q ⟶ V')) : subobjectTensor ι (sim ι m) (sim ι n) = sim ι fun p => m p.1 ⊗ₘ n p.2 := by
  simp only [subobjectTensor, sim, im_tensor, push_im]; exact im_eq_im (μ ι U Q) fun _ => μ_natural ..

theorem subobjectTensor_sim (v : Spectator (ι.obj V')) (X : SumSubobject (ι.obj V) κ) (m : ν → (U ⟶ V')) :
    subobjectTensor ι X (sim ι m) = (Pad.right v X).tens (sim ι fun i => V ◁ m i) := by
  obtain ⟨E, f, i, rfl⟩ := exists_im X
  have a : Pad.right v (im f) = im fun i => f i ▷ _ ≫ μ ι V V' := by
    rw [Pad.apply_eq, up_im, push_im]; exact im_eq_im (β_ _ E).hom (by simp)
  have b : (im fun i => (ι.map (m i) ▷ _ ≫ (β_ _ _).hom) ≫ μ ι V V') = sim ι fun i => V ◁ m i := im_eq_im ((β_ _ _).hom ≫ μ ι V U) (by simp)
  rw [subobjectTensor, sim, tensor_eq_inf (bundle V) v.bundle _ (sat_top_of_dgr_eq_zero v.const (dgr_im_eq_zero (Sorted.const U) v.const _)), tensor_comm ⊤,
    tensor_top (bundle_of_inj (bundle V) i) v.bundle, tensor_top (bundle U) (bundle V)]
  simp only [← pushHom_apply, Hom.map_inf, Lax.map_left, Lax.map_reindex]
  simp only [pushHom_apply, push_im, a, b]; ext; simp

end GaussianFoundations.Cat.Frames
