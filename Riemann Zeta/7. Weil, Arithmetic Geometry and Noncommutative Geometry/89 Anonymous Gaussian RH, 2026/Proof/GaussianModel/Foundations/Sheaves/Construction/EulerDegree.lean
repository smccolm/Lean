-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Presentations
import GaussianModel.Foundations.Ultralimits.Henkin

noncomputable section
namespace GaussianFoundations.Sheaf.Build
open Lin.Sub
variable {L : Lin} {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]

theorem map_fibre (X : L.Sub μ) (Y : L.Sub ν) (f : Mat μ ι) (f' : Mat ν κ) (g : Mat ι κ) :
    (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst)).map (f.comp .fst) = X.map f ⊓ (Y.map f').comap g := by
  ext x; simp only [mem_map, mem_inf, mem_prod, mem_comap, mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩

theorem prod_inf_ker (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) :
    X.prod Y ⊓ ker (f.copair 1) = (X ⊓ Y.comap f).map (.pair 1 (-f)) := by
  refine le_antisymm (fun x h => ?_) (map_le_iff.2 fun x h => by simp_all [funext_iff])
  have e : f.app (fun i => x (.inl i)) = -fun k => x (.inr k) := by simp_all [eq_neg_iff_add_eq_zero]
  exact ⟨fun i => x (.inl i), by simpa [e] using mem_prod.1 h.1, by simp [e, funext_iff]⟩

theorem exists_null {K : Type} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] (r : ∀ {ι : Type} [Finite ι], L.Sub ι → K)
    (exact : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), r (X ⊓ ker f) + r (X.map f) = r X)
    (mono : ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, X ≤ Y → r X ≤ r Y) :
    ∃ N : Null L, ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), N.le X Y ↔ r (X ⊓ Y) = r X := by
  have bot {ι : Type} [Finite ι] : r (⊥ : L.Sub ι) = 0 := by simpa using exact (1 : Mat ι ι) ⊥
  have inj {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} (h : ∀ x : ι → L.M, f.app x = 0 → x = 0) : r (X.map f) = r X := by
    simpa [show X ⊓ ker f = ⊥ from le_bot_iff.1 fun x hx => h x hx.2, bot] using exact f X
  have fibre {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) Y : r (X ⊓ comap f Y) + r (X.map f ⊔ Y) = r Y + r X := by
    have := (exact (f.copair 1) (X.prod Y)).trans (exact .fst _).symm
    rwa [prod_inf_ker, inj fun x h => by simp_all [funext_iff], map_copair_prod, Lin.Sub.map_one, map_fst_prod, ker, comap_fst, ← prod_inf,
      inf_bot_eq, inf_top_eq, ← map_inr, inj fun x h => by simpa [funext_iff] using h] at this
  have key {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) Y : r X ≤ r (X ⊓ comap f Y) ↔ r (X.map f ⊔ Y) ≤ r Y := by
    have := fibre f X Y; grind only
  have dual {ι : Type} [Finite ι] (X Y : L.Sub ι) : r X ≤ r (X ⊓ Y) ↔ r (X ⊔ Y) ≤ r Y := by simpa using key 1 X Y
  have weak {ι : Type} [Finite ι] {X X' Y Y' : L.Sub ι} (l : X' ≤ X) (l' : Y ≤ Y') (h : r X ≤ r (X ⊓ Y)) : r X' ≤ r (X' ⊓ Y') :=
    (dual ..).2 ((mono (by order)).trans ((dual X Y').1 (h.trans (mono (by order)))))
  have meet {ι : Type} [Finite ι] {X Y Z T : L.Sub ι} (h : r X ≤ r (X ⊓ Y)) (l : X ⊓ Y ≤ T) (h' : r T ≤ r (T ⊓ Z)) : r X ≤ r (X ⊓ (Y ⊓ Z)) :=
    inf_assoc X Y Z ▸ h.trans (weak l le_rfl h')
  exact ⟨{
    le X Y := r X ≤ r (X ⊓ Y)
    of_le h := by simp [h]
    trans h h' := weak le_rfl inf_le_right (meet h inf_le_right h')
    le_inf h h' := meet h inf_le_left h'
    map f X Y h := (dual ..).2 ((key ..).1 (weak le_rfl ((gc f).le_u_l Y) h))
    comap f X Y h := (key ..).2 ((dual ..).1 (weak ((gc f).l_u_le X) le_rfl h)) }, fun X Y => (mono inf_le_left).ge_iff_eq⟩

variable [World L] {X : L.Sub ι} {Y : L.Sub κ} {D : ι → L.Div} {E : κ → L.Div}

theorem deg_bot (D : ι → L.Div) : deg D (⊥ : L.Sub ι) = 0 := by
  have h (Y : L.Sub Unit) o b := World.deg_tens D (fun _ => 0) (S := ∅) (Y := Y) (On _).bot o Bdl.bot b
  have a := h ⊥ (by simp) (by simp)
  have b := h ⊤ (by simp) (by simp)
  simp at a b; linarith

theorem deg_prod (h : Bdl X) (h' : Bdl Y) : deg (Sum.elim D E) (X.prod Y) = deg D X + deg E Y := by
  simp only [deg, Degrees.vol_prod, Degrees.ht_prod h h']; ring

theorem deg_exact {f : Mat ι κ} (i : f.Integral D E) (h : Bdl X) : deg D X ≤ deg D (X ⊓ ker f) + deg E (X.map f) := Degrees.exact i h

end Build
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

namespace Pres

/-- Construction for euler degree used in `Sheaf.Build.euler_of`, `Sheaf.Build.formal_of`. -/
@[reducible] def of (X : L.Sub ι) (b : Bdl X) (V : ι → L.Div := fun _ => 0) (n : ∀ i, 0 ≤ V i := by simp) : Pres L ι := ⟨ι, V, X, 1, n, b⟩

/-- Construction for euler degree used in `Sheaf.Pres.val_fibre`, `Sheaf.Build.image_fibre`. -/
@[reducible] def fibre (p : Pres L ι) (g : Mat ι κ) (q : Pres L κ) : Pres L ι :=
  ⟨p.κ ⊕ q.κ, Sum.elim p.V q.V, p.X.prod q.X ⊓ ker (q.f.comp .snd - (g.comp p.f).comp .fst), p.f.comp .fst, Sum.rec p.nonneg q.nonneg,
    Bdl.inf (Bdl.prod p.bdl q.bdl) (by in_class)⟩

/-- Construction for euler degree used in `Sheaf.Pres.Factors.euler_le`, `Sheaf.Build.euler_formal`. -/
def euler (p : Pres L ι) : ℝ := deg (fun k => -p.V k) p.K - deg (fun k => -p.V k) p.X

/-- Predicate for euler degree used in `Sheaf.Pres.Factors.map_le`, `Sheaf.Pres.Factors.euler_le`. -/
def Factors (p q : Pres L ι) : Prop :=
  ∃ g : Mat p.κ q.κ, (g.Integral (fun k => -p.V k) fun k => -q.V k) ∧ ∀ x ∈ p.X, g.app x ∈ q.X ∧ q.f.app (g.app x) = p.f.app x

theorem Factors.map_le {p q : Pres L ι} : p.Factors q → p.X.map p.f ≤ q.X.map q.f := fun ⟨_, _, h⟩ => map_le_iff.2 fun x m => ⟨_, h x m⟩

theorem Factors.euler_le {p q : Pres L ι} (h : p.Factors q) (s : q.X.map q.f ≤ p.X.map p.f) : q.euler ≤ p.euler := by
  obtain ⟨g, i, h⟩ := h
  have a := Build.deg_exact (f := g.copair 1) ((i.comp .fst).add ((Mat.Integral.refl _).comp .snd)) (Bdl.prod p.bdl q.bundle_presentation_subspace)
  have onto : p.X.map g ⊔ q.K = q.X := le_antisymm (sup_le (map_le_iff.2 fun x m => (h x m).1) inf_le_left) fun y m => by
    obtain ⟨x, hx, e⟩ := s ⟨y, m, rfl⟩
    exact mem_sup.2 ⟨g.app x, ⟨x, hx, rfl⟩, y - g.app x, mem_inf.2 ⟨sub_mem m (h x hx).1, by simp [(h x hx).2, e]⟩, by simp⟩
  have k : p.X ⊓ q.K.comap g = p.K := by ext x; simp +contextual [h x]
  rw [Build.deg_prod p.bdl q.bundle_presentation_subspace, map_copair_prod, Lin.Sub.map_one, onto, Build.prod_inf_ker, k] at a
  have b := Build.deg_exact (D := Sum.elim (fun k => -p.V k) fun k => -q.V k) .fst (Bdl.map (f := .pair 1 (-g)) p.bundle_presentation_subspace)
  rw [show p.K.map (.pair 1 (-g)) ⊓ ker .fst = ⊥ from le_bot_iff.1 (by rintro _ ⟨⟨x, -, rfl⟩, e⟩; obtain rfl : x = 0 := (by simpa using e); exact map_zero _),
    Build.deg_bot, show (p.K.map (.pair 1 (-g))).map .fst = p.K by ext; simp [-mem_inf]] at b
  unfold euler; linarith

end Pres
end GaussianFoundations.Sheaf
