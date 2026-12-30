-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Product

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {K : Lin} [Ranked K]

/-- Structure for ultralimits with fields including `lim`, `surjective`, `lim_inf`, `lim_map`. See `UltraOn.lim_pi`. -/
structure UltraOn (𝒰 : Ultrafilter I) (P : Families L) (K : Lin) [Ranked K] where
  /-- Field of `UltraOn` used by `UltraOn.lim_pi`, `UltraOn.lim_top`. -/
  lim : ∀ {ι : Type} [Finite ι], (∀ i, (L i).Sub ι) → K.Sub ι
  surjective {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ X, P X ∧ lim X = Y
  lim_inf {ι : Type} [Finite ι] {X Y : ∀ i, (L i).Sub ι} : P X → P Y → lim (fun i => X i ⊓ Y i) = lim X ⊓ lim Y
  lim_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : ∀ i, (L i).Sub ι} : P X → lim (fun i => (X i).map f) = (lim X).map f
  lim_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : ∀ i, (L i).Sub κ} : P X → lim (fun i => (X i).comap f) = (lim X).comap f
  tendsto_rk {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} : P X → Tendsto (fun i => rk (X i)) 𝒰 (𝓝 (rk (lim X)))

/-- `UltraOn 𝒰 (⊤ : Families L) K`, as used in `Ultra.lim_mono`, `Ultra.lim_congr`. -/
abbrev Ultra (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Ranked (L i)] (K : Lin) [Ranked K] := UltraOn 𝒰 (⊤ : Families L) K

namespace UltraOn
variable {P : Families L} (Λ : UltraOn 𝒰 P K) {X Y : ∀ i, (L i).Sub ι}
attribute [simp] lim_inf lim_map lim_comap

@[simp] theorem lim_top : Λ.lim (fun _ => ⊤) = (⊤ : K.Sub ι) := (Λ.lim_comap (0 : Mat ι ι) P.top).trans (by ext; simp)
@[simp] theorem lim_bot : Λ.lim (fun _ => ⊥) = (⊥ : K.Sub ι) := rk_eq_zero.1 (tendsto_nhds_unique (Λ.tendsto_rk P.bot) (by simp))

@[simp] theorem lim_prod {Y : ∀ i, (L i).Sub κ} (h : P X) (h' : P Y) : Λ.lim (fun i => (X i).prod (Y i)) = (Λ.lim X).prod (Λ.lim Y) := by
  simp [prod, P.comap, h, h']

@[simp] theorem lim_sup (h : P X) (h' : P Y) : Λ.lim (fun i => X i ⊔ Y i) = Λ.lim X ⊔ Λ.lim Y := by
  simp [Lin.Sub.sup_eq_map, P.prod, h, h']

@[simp] theorem lim_finsetInf {β : Type*} {s : Finset β} {X : ∀ i, β → (L i).Sub ι} (h : ∀ a ∈ s, P (X · a)) :
    Λ.lim (fun i => s.inf (X i)) = s.inf fun a => Λ.lim (X · a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simp [h.1, P.finsetInf h.2, ih h.2]

@[simp] theorem lim_finsetSup {β : Type*} {s : Finset β} {X : ∀ i, β → (L i).Sub ι} (h : ∀ a ∈ s, P (X · a)) :
    Λ.lim (fun i => s.sup (X i)) = s.sup fun a => Λ.lim (X · a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simp [h.1, P.finsetSup h.2, ih h.2]

@[simp] theorem lim_inter {X : ∀ i, α → (L i).Sub ι} (h : ∀ a, P (X · a)) : Λ.lim (fun i => inter (X i)) = inter fun a => Λ.lim (X · a) :=
  Λ.lim_finsetInf fun a _ => h a

@[simp] theorem lim_reindex (e : ι ≃ κ) (h : P X) : Λ.lim (fun i => (X i).reindex e) = (Λ.lim X).reindex e := Λ.lim_comap _ h

@[simp] theorem lim_pi {X : ∀ i, α → (L i).Sub ι} (h : ∀ a, P (X · a)) : Λ.lim (fun i => .pi (X i)) = .pi fun a => Λ.lim (X · a) := by
  simp [Lin.Sub.pi, P.comap, h]

@[simp] theorem lim_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ i a, (L i).Sub (ι a)} (h : ∀ a, P (X · a)) :
    Λ.lim (fun i => sigma (X i)) = sigma fun a => Λ.lim (X · a) := by simp [sigma, P.comap, h]

@[simp] theorem lim_left (h : P X) : Λ.lim (fun i => (X i).left κ) = (Λ.lim X).left κ := by simp [left, P.comap, h]
@[simp] theorem lim_right (h : P X) : Λ.lim (fun i => (X i).right κ) = (Λ.lim X).right κ := Λ.lim_pi fun _ => h
@[simp] theorem lim_pow {Q : ∀ i, (L i).Sub Unit} (h : P Q) : Λ.lim (fun i => (Q i).pow κ) = (Λ.lim Q).pow κ := by simp [pow, P.comap, h]

@[simp] theorem lim_tens {Y : ∀ i, (L i).Sub κ} (h : P X) (h' : P Y) : Λ.lim (fun i => (X i).tens (Y i)) = (Λ.lim X).tens (Λ.lim Y) := by
  simp [tens, P.left, P.right, h, h']

theorem tendsto_excess₂ (h : P X) (h' : P Y) : Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 (exc (Λ.lim X) (Λ.lim Y))) := by
  rw [exc, ← Λ.lim_sup h h']; exact (Λ.tendsto_rk (P.sup h h')).sub (Λ.tendsto_rk h')

theorem tendsto_dist (h : P X) (h' : P Y) : Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 (dist (Λ.lim X) (Λ.lim Y))) :=
  (Λ.tendsto_excess₂ h h').add (Λ.tendsto_excess₂ h' h)

theorem lim_le_iff (h : P X) (h' : P Y) : Λ.lim X ≤ Λ.lim Y ↔ Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 0) :=
  excess_eq_zero₂.symm.trans ⟨(· ▸ Λ.tendsto_excess₂ h h'), tendsto_nhds_unique (Λ.tendsto_excess₂ h h')⟩

theorem lim_eq_iff (h : P X) (h' : P Y) : Λ.lim X = Λ.lim Y ↔ Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 0) :=
  dist_eq_zero.symm.trans ⟨(· ▸ Λ.tendsto_dist h h'), tendsto_nhds_unique (Λ.tendsto_dist h h')⟩

theorem lim_mono (h : P X) (h' : P Y) (l : ∀ᶠ i in 𝒰, X i ≤ Y i) : Λ.lim X ≤ Λ.lim Y :=
  (Λ.lim_le_iff h h').2 (tendsto_nhds_of_eventually_eq (by simpa using l))

theorem lim_congr (h : P X) (h' : P Y) (l : ∀ᶠ i in 𝒰, X i = Y i) : Λ.lim X = Λ.lim Y :=
  (Λ.lim_eq_iff h h').2 (tendsto_nhds_of_eventually_eq (by simpa using l))

/-- Construction for ultralimits used in `UltraOn.limHom_apply`, `UltraOn.limEmb`. -/
def limHom {J : Lin} (φ : ∀ i, Hom J (L i)) (h : ∀ {ι : Type} [Finite ι] (X : J.Sub ι), P fun i => φ i X) : Hom J K :=
  .mk' (fun X => Λ.lim fun i => φ i X) (by simp [h]) (by simp [h]) (by simp [h])

/-- Construction for ultralimits used in `UltraOn.limEmb_apply`, `Ultra.diag`. -/
def limEmb {J : Lin} [Ranked J] (φ : ∀ i, Emb J (L i)) (h : ∀ {ι : Type} [Finite ι] (X : J.Sub ι), P fun i => φ i X) : Emb J K :=
  ⟨Λ.limHom (fun i => (φ i).toHom) h, fun X => tendsto_nhds_unique (Λ.tendsto_rk (h X)) (by simp)⟩

@[simp] theorem limHom_apply {J : Lin} (φ : ∀ i, Hom J (L i)) (h) (X : J.Sub ι) : Λ.limHom φ @h X = Λ.lim fun i => φ i X := rfl
@[simp] theorem limEmb_apply {J : Lin} [Ranked J] (φ : ∀ i, Emb J (L i)) (h) (X : J.Sub ι) : Λ.limEmb φ @h X = Λ.lim fun i => φ i X := rfl

end UltraOn

namespace Ultra
variable (Λ : Ultra 𝒰 L K) (X Y : ∀ i, (L i).Sub ι)

theorem surjective (Y : K.Sub ι) : ∃ X, Λ.lim X = Y := by simpa using UltraOn.surjective Λ Y
theorem tendsto_rk : Tendsto (fun i => rk (X i)) 𝒰 (𝓝 (rk (Λ.lim X))) := UltraOn.tendsto_rk Λ trivial
theorem tendsto_excess₂ : Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 (exc (Λ.lim X) (Λ.lim Y))) := UltraOn.tendsto_excess₂ Λ trivial trivial
theorem tendsto_dist : Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 (dist (Λ.lim X) (Λ.lim Y))) := UltraOn.tendsto_dist Λ trivial trivial

variable {X Y}

theorem lim_le_iff : Λ.lim X ≤ Λ.lim Y ↔ Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 0) := UltraOn.lim_le_iff Λ trivial trivial
theorem lim_eq_iff : Λ.lim X = Λ.lim Y ↔ Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 0) := UltraOn.lim_eq_iff Λ trivial trivial
theorem lim_mono (l : ∀ᶠ i in 𝒰, X i ≤ Y i) : Λ.lim X ≤ Λ.lim Y := UltraOn.lim_mono Λ trivial trivial l
theorem lim_congr (l : ∀ᶠ i in 𝒰, X i = Y i) : Λ.lim X = Λ.lim Y := UltraOn.lim_congr Λ trivial trivial l

/-- Construction for ultralimits used in `Ultra.diag_apply`, `Ultra.diag_perm`. -/
def diag {L : Lin} [Ranked L] (Λ : Ultra 𝒰 (fun _ => L) K) : Emb L K := Λ.limEmb (fun _ => .id L) fun _ => trivial

theorem diag_apply {L : Lin} [Ranked L] (Λ : Ultra 𝒰 (fun _ => L) K) (X : L.Sub ι) : Λ.diag X = Λ.lim fun _ => X := rfl

end Ultra
end GaussianFoundations
