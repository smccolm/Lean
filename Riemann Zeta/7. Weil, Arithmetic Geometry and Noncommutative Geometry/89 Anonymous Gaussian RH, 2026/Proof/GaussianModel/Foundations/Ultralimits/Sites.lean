-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Completeness
import GaussianModel.Foundations.Ultralimits.SiteAction

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology Equiv
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} {K : Lin} {P : Families L} {S : Set Site}

section
variable [∀ i, Sited (L i)] {X : ∀ i, (L i).Sub ι} {Y : ∀ i, (L i).Sub κ}

namespace Families

variable (L) in
/-- Construction for sites used in `Families.supported_const`, `Families.closed_supported`. -/
def supported : Families L where
  Mem X := ∃ S : Set Site, S.Countable ∧ ∀ i, On S (X i)
  top := ⟨∅, by simp⟩
  inf := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.union c', fun i => (On _).inf (On.inl (h i)) (On.inr (h' i))⟩
  map := fun ⟨S, c, h⟩ => ⟨S, c, fun i => (On S).map (h i)⟩
  comap := fun ⟨S, c, h⟩ => ⟨S, c, fun i => (On S).comap (h i)⟩

@[simp] theorem supported_of_countable [Countable I] : supported L X := by
  choose S c h using fun i => exists_on (X i)
  exact ⟨_, Set.countable_iUnion c, fun i => On.mono (h i) (Set.subset_iUnion S i)⟩

@[simp] theorem supported_const {L : Lin} [Sited L] (X : L.Sub ι) : supported (fun _ : I => L) fun _ => X :=
  (exists_on X).imp fun _ h => ⟨h.1, fun _ => h.2⟩

theorem closed_supported : (supported L).Closed 𝒰 := fun X k m _ => by
  choose S c h using m
  exact ⟨_, Set.countable_iUnion c, fun i => On.mono (h _ i) (Set.subset_iUnion S _)⟩

/-- Conditions for sites with fields `perm_mem`, `exists_support`. See `Families.perm_mem`. -/
class HasSites (P : Families L) : Prop where
  perm_mem {ι : Type} [Finite ι] (g) {X : ∀ i, (L i).Sub ι} : P X → P fun i => perm g (X i)
  exists_support {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} : P X → ∃ S : Set Site, S.Countable ∧ ∀ i, On S (X i)

theorem perm_mem (P : Families L) [P.HasSites] (g) (h : P X) : P fun i => perm g (X i) := HasSites.perm_mem g h
theorem exists_support (P : Families L) [P.HasSites] (h : P X) : ∃ S : Set Site, S.Countable ∧ ∀ i, On S (X i) := HasSites.exists_support h

instance : (supported L).HasSites := ⟨fun g _ ⟨_, c, h⟩ => ⟨_, c.image g, fun i => On.image (h i) g⟩, id⟩
instance [Countable I] : (⊤ : Families L).HasSites := ⟨fun _ _ => id, fun _ => supported_of_countable⟩

theorem hasSites_inf (h : ∀ {ι : Type} [Finite ι] (g) {X : ∀ i, (L i).Sub ι}, P X → P fun i => perm g (X i)) : (P ⊓ supported L).HasSites :=
  ⟨fun g _ => And.imp (h g) ((supported L).perm_mem g), And.right⟩

end Families

namespace UltraOn

/-- Conditions for sites with fields `out`. See `UltraOn.on_lim`. -/
class Termwise [Sited K] (Λ : UltraOn 𝒰 P K) : Prop where
  out {ι : Type} [Finite ι] (g) {X : ∀ i, (L i).Sub ι} : P X → perm g (Λ.lim X) = Λ.lim fun i => perm g (X i)

section
variable [Ranked K] [P.HasSites] (Λ : UltraOn 𝒰 P K)

/-- Construction for sites used in `UltraOn.permEmb_lim`, `UltraOn.sited`. -/
def permEmb (g : Perm Site) : Emb K K := (Λ.exists_emb Λ (fun _ => perm g) (P.perm_mem g)).choose

theorem permEmb_lim (g) (h : P X) : Λ.permEmb g (Λ.lim X) = Λ.lim fun i => perm g (X i) :=
  (Λ.exists_emb Λ (fun _ => perm g) (P.perm_mem g)).choose_spec h

/-- Construction for sites used in `UltraOn.termwise`. -/
abbrev sited : Sited K where
  perm := Λ.permEmb
  perm_one X := by obtain ⟨X, p, rfl⟩ := Λ.surjective X; simp [permEmb_lim, p]
  perm_mul g h X := by obtain ⟨X, p, rfl⟩ := Λ.surjective X; simp [permEmb_lim, p, P.perm_mem, perm_mul]
  exists_fixed X := by
    obtain ⟨X, p, rfl⟩ := Λ.surjective X
    exact (P.exists_support p).imp fun S h => ⟨h.1, fun g f => by simp [permEmb_lim, p, On.fixed (h.2 _) f]⟩

theorem termwise : letI := Λ.sited; Λ.Termwise := letI := Λ.sited; ⟨fun g _ => Λ.permEmb_lim g⟩

end

variable [Sited K] (Λ : UltraOn 𝒰 P K) [Λ.Termwise]

@[simp] theorem lim_perm (g) (h : P X) : Λ.lim (fun i => perm g (X i)) = perm g (Λ.lim X) := (Termwise.out g h).symm

variable [P.HasSites]

theorem on_lim (p : P X) (h : ∀ᶠ i in 𝒰, On S (X i)) : On S (Λ.lim X) := by
  obtain ⟨T, c, m⟩ := P.exists_support p
  refine ⟨S ∩ T, Set.inter_subset_left, c.mono Set.inter_subset_right, fun g f => ?_⟩
  rw [← Λ.lim_perm g p]; exact Λ.lim_congr (P.perm_mem g p) p (h.mono fun i h => On.fixed (On.inter h (m i)) f)

theorem exists_apart (p : P X) (q : P Y) (x : On S (Λ.lim X)) (y : On Sᶜ (Λ.lim Y)) : ∃ (g h : Perm Site) (T : Set Site),
    Λ.lim (fun i => perm g (X i)) = Λ.lim X ∧ Λ.lim (fun i => perm h (Y i)) = Λ.lim Y ∧ ∀ i, On T (perm g (X i)) ∧ On Tᶜ (perm h (Y i)) := by
  obtain ⟨T, s, c, e⟩ := x; obtain ⟨T', s', c', e'⟩ := y
  obtain ⟨A, a, x⟩ := P.exists_support p; obtain ⟨B, b, y⟩ := P.exists_support q
  obtain ⟨g, h, f, f', d⟩ := Site.exists_move_apart c c' a b (disjoint_compl_right.mono s s')
  exact ⟨g, h, _, by rw [Λ.lim_perm g p, e g f], by rw [Λ.lim_perm h q, e' h f'], fun i => ⟨On.image (x i) g, On.compl (On.image (y i) h) d⟩⟩

theorem exists_sited (𝒰 : Ultrafilter I) (P : Families L) [P.HasSites] : ∃ (K : Lin) (_ : Sited K) (Λ : UltraOn 𝒰 P K), Λ.Termwise :=
  let ⟨K, _, ⟨Λ⟩⟩ := UltraOn.exists 𝒰 P; ⟨K, Λ.sited, Λ, Λ.termwise⟩

end UltraOn

theorem Ultra.exists_sited [Countable I] (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Sited (L i)] :
    ∃ (K : Lin) (_ : Sited K) (Λ : Ultra 𝒰 L K), Λ.Termwise := UltraOn.exists_sited 𝒰 ⊤

@[simp] theorem Ultra.diag_perm {L : Lin} [Sited L] [Sited K] (Λ : Ultra 𝒰 (fun _ => L) K) [Λ.Termwise] (g) (X : L.Sub ι) :
    Λ.diag (perm g X) = perm g (Λ.diag X) := Λ.lim_perm g trivial

end

variable [∀ i, Tensor (L i)]

/-- Construction for sites in terms of `Lin`, `Families`. -/
abbrev UltraOn.tensor [Sited K] [P.HasSites] (Λ : UltraOn 𝒰 P K) [Λ.Termwise] : Tensor K where
  rk_tens {_ _ _ _ S X Y} x y := by
    obtain ⟨X, p, rfl⟩ := Λ.surjective X; obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
    obtain ⟨g, h, T, e, e', o⟩ := Λ.exists_apart p q x y
    replace p := P.perm_mem g p; replace q := P.perm_mem h q
    rw [← e, ← e', ← Λ.lim_tens p q]
    exact tendsto_nhds_unique ((Λ.tendsto_rk (P.tens p q)).congr fun i => Tensor.rk_tens (o i).1 (o i).2) ((Λ.tendsto_rk p).mul (Λ.tendsto_rk q))

theorem UltraOn.exists_tensor (𝒰 : Ultrafilter I) (P : Families L) [P.HasSites] : ∃ (K : Lin) (_ : Tensor K) (Λ : UltraOn 𝒰 P K), Λ.Termwise :=
  let ⟨K, _, Λ, t⟩ := exists_sited 𝒰 P; ⟨K, Λ.tensor, Λ, t⟩

theorem Ultra.exists_tensor [Countable I] (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Tensor (L i)] :
    ∃ (K : Lin) (_ : Tensor K) (Λ : Ultra 𝒰 L K), Λ.Termwise := UltraOn.exists_tensor 𝒰 ⊤

end GaussianFoundations
