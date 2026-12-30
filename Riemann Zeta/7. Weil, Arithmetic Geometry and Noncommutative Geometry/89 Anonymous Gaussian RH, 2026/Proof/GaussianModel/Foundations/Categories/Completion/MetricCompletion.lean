-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Defs
import GaussianModel.Foundations.Classes.LinearEmbeddings
import GaussianModel.Foundations.Limit.Main

noncomputable section
namespace GaussianFoundations.Limit
open Filter Topology Lin.Sub
variable {L L' : Lin} [Tensor L] [Degrees L] [World L'] {ι : Type} [Finite ι] {ε : ℝ}

theorem Bound.near {L : Lin} [Ranked L] [Degrees L] {D : ι → L.Div} {w a m} {R' R : L.Sub ι} (h : Bound D w a R' R m) (p : 0 ≤ a) (Y' Y) :
    Bound D w a Y' Y (m + a * (dist R' Y' + dist R Y)) := fun X b => by
  grw [h X b, excess_triangle₄ X Y R, excess_triangle₄ R' Y' X, excess_le_dist₂ Y R, excess_le_dist₂ R' Y', dist_comm Y]; linarith

namespace Power
variable (Λ : Power L L')

/-- `((⊤ : Class L).image Λ.emb.toHom).closure`, as used in `Limit.Power.closure_emb`, `Limit.Power.closure_perm`. -/
def closure : Class L' := ((⊤ : Class L).image Λ.emb.toHom).closure

theorem closure_emb (X : L.Sub ι) : Λ.closure (Λ.emb X) := subset_closure ⟨X, trivial, rfl⟩

theorem closure_perm (g) {Y : L'.Sub ι} (h : Λ.closure Y) : Λ.closure (perm g Y) :=
  map_mem_closure (perm g).continuous h fun _ ⟨X, _, e⟩ => ⟨perm g X, trivial, e ▸ Λ.emb.map_perm g X⟩

theorem exists_near {Y : L'.Sub ι} (h : Λ.closure Y) (p : 0 < ε) : ∃ X, Bdl X ∧ dist Y (Λ.emb X) < ε := by
  obtain ⟨_, ⟨X, -, rfl⟩, d⟩ := Class.closure_iff.1 h _ (half_pos p)
  obtain ⟨Z, b, e⟩ := (Degrees.dense (L := L)).exists_dist_lt X (half_pos p)
  exact ⟨Z, b, by linarith [dist_triangle Y (Λ.emb X) (Λ.emb Z), Λ.emb.dist_eq X Z]⟩

theorem exists_low {Y : L'.Sub ι} (h : Λ.closure Y) (b : Bdl Y) (p : 0 < ε) : ∃ X, Bdl X ∧ dist (Λ.emb X) Y < ε ∧ ht X < ht Y + ε := by
  obtain ⟨Z, -, d⟩ := Λ.exists_near h (half_pos p)
  obtain ⟨X, x⟩ := Λ.exists_best b
  obtain ⟨n, e, l⟩ := (((x.lim.tendsto_dist (Λ.to_emb Z)).eventually_lt_const d).and (x.tendsto_ht.eventually_lt_const (lt_add_of_pos_right _ p))).exists
  exact ⟨X n, x.bdl n, by linarith [dist_triangle_right (Λ.emb (X n)) Y (Λ.emb Z), Λ.emb.dist_eq (X n) Z], by simpa using l⟩

/-- Construction for metric completion used in `Limit.Power.incl_move`. -/
def move (g : Equiv.Perm Site) : Emb Λ.closure.lin Λ.closure.lin :=
  Λ.closure.retractEmb.compEmb ((perm g).comp Λ.closure.emb) fun _ _ X => Λ.closure_perm g (Class.incl_mem _ X)

/-- Construction for metric completion used in `Limit.Power.incl_into`. -/
def into : Emb L Λ.closure.lin := Λ.closure.retractEmb.compEmb Λ.emb.toEmb fun _ _ => Λ.closure_emb

@[simp] theorem incl_move (g) (X : Λ.closure.lin.Sub ι) : Λ.closure.incl (Λ.move g X) = perm g (Λ.closure.incl X) :=
  congrArg (Λ.closure.incl ·) (Λ.closure.retract_apply (Λ.closure_perm g (Class.incl_mem _ X)))

@[simp] theorem incl_into (X : L.Sub ι) : Λ.closure.incl (Λ.into X) = Λ.emb X := by simp [into, Λ.closure_emb]

instance : Sited Λ.closure.lin where
  perm := Λ.move
  perm_one X := Λ.closure.incl_eq_iff.1 (by rw [incl_move, perm_one])
  perm_mul g h X := Λ.closure.incl_eq_iff.1 (by simp only [incl_move, perm_mul])
  exists_fixed X := by simpa only [← Λ.closure.incl_eq_iff, incl_move] using Sited.exists_fixed (Λ.closure.incl X)

@[simp] theorem incl_perm (g) (X : Λ.closure.lin.Sub ι) : Λ.closure.incl (perm g X) = perm g (Λ.closure.incl X) := Λ.incl_move g X

theorem on_incl {S} {X : Λ.closure.lin.Sub ι} : On S X → On S (Λ.closure.incl X) := by simp only [On, ← incl_perm, Class.incl_eq_iff]; exact id

instance : Degrees Λ.closure.lin where
  divisors := Degrees.divisors L
  Bdl := Class.preimage Λ.closure.incl Bdl
  ht X := ht (Λ.closure.incl X)
  vol D X := vol (fun i => Λ.emb.div (D i)) (Λ.closure.incl X)
  dense := Metric.dense_iff.2 fun Y _ p => let ⟨X, b, d⟩ := Λ.exists_near (Class.incl_mem _ Y) p
    ⟨Λ.into X, by rwa [Metric.mem_ball', ← Class.dist_incl, incl_into], by simpa [Λ.emb.bdl_iff]⟩
  closed c := (Degrees.closed c).preimage Λ.closure.emb.continuous
  ht_nonneg h := ht_nonneg h
  ht_top := by simp [ht_top]
  ht_prod h k := by simpa using ht_prod h k
  continuous_vol D := (continuous_vol _).comp Λ.closure.emb.continuous
  vol_zero := by simp [vol_zero]
  vol_bot := by simp [Degrees.vol_bot]
  vol_add D E X := by simp only [map_add, Degrees.vol_add]; exact congrArg (_ + _ * ·) (Λ.emb.divisorDegree_div E)
  vol_prod D E X Y := by rw [← vol_prod, Lax.map_prod]; congr 1; ext1 (_ | _) <;> rfl
  vol_diagonal D E := by
    refine Eq.trans ?_ ((Degrees.vol_diagonal (Λ.emb.div D) (Λ.emb.div E)).trans (Λ.emb.div_inf D E ▸ Λ.emb.divisorDegree_div _))
    congr 1; ext1 (_ | _) <;> rfl
  exact {_ _ _ _ f D E X} i b := by
    simpa using Degrees.exact (f := f) (D := fun i => Λ.emb.div (D i)) (E := fun i => Λ.emb.div (E i))
      (fun k x h => i k x fun j l => h j (Λ.emb.div_mono l)) b

/-- Construction for metric completion used in `Limit.Power.dist_ext`, `Limit.Power.keeps_ext`. -/
def ext : Ext L Λ.closure.lin where
  toEmb := Λ.into
  bdl_iff := (iff_of_eq (congrArg (Bdl ·) (Λ.incl_into _))).trans Λ.emb.bdl_iff
  ht_eq b := (congrArg ht (Λ.incl_into _)).trans (Λ.emb.ht_eq b)
  div := .id
  div_sup _ _ := rfl
  divisorDegree_div _ := rfl
  vol_eq D X := (congrArg (vol _) (Λ.incl_into _)).trans (Λ.emb.vol_eq D X)
  map_perm g X := Λ.closure.incl_eq_iff.1 (by rw [incl_perm, incl_into, incl_into, Λ.emb.map_perm])

theorem dist_ext (Y) (X : L.Sub ι) : dist Y (Λ.ext X) = dist (Λ.closure.incl Y) (Λ.emb X) := by rw [← incl_into, Class.dist_incl]; rfl

theorem keeps_ext : Λ.ext.Keeps := fun ι _ D w a m R' R p h X b => by
  have := Λ.keeps p h _ b
  rwa [← Λ.incl_into, ← Λ.incl_into, Class.excess_incl, Class.excess_incl] at this

theorem deg_incl (D : ι → Λ.closure.lin.Div) (X : Λ.closure.lin.Sub ι) : deg D X = deg (fun i => Λ.emb.div (D i)) (Λ.closure.incl X) := rfl

theorem incl_tens {κ : Type} [Finite κ] (X : Λ.closure.lin.Sub ι) (Y : Λ.closure.lin.Sub κ) :
    Λ.closure.incl (X.tens Y) = (Λ.closure.incl X).tens (Λ.closure.incl Y) := by simp [tens]

theorem slopesLe_incl {D a} {Y' Y : Λ.closure.lin.Sub ι} (b' : Bdl Y') (b : Bdl Y) (l : Y' ≤ Y) (h : SlopesLe D Y' Y a) :
    SlopesLe (fun i => Λ.emb.div (D i)) (Λ.closure.incl Y') (Λ.closure.incl Y) a := fun X x l' l'' => le_of_forall_pos_le_add fun ε p => by
  obtain ⟨t, q, k⟩ := exists_bound (D := D) (w := -a) (m := deg D Y' - a * rk Y') b' b l (fun X x p q => by linarith [h X x p q]) (half_pos p)
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (8 * t)
  obtain ⟨R', -, d'⟩ := Λ.exists_near (Class.incl_mem _ Y') p
  obtain ⟨R, -, d⟩ := Λ.exists_near (Class.incl_mem _ Y) p
  have := Λ.keeps (D := D) (w := -a) (R' := R') (R := R) q fun Z z => by
    simpa only [Emb.rk_eq, Emb.excess_hom_eq, ← Λ.ext.deg_eq D z] using! k.near q (Λ.ext R') (Λ.ext R) _ (Λ.ext.bdl_iff.2 z)
  have := this.near q (Λ.closure.incl Y') (Λ.closure.incl Y) X x
  simp only [excess_eq_zero₂.2 l', excess_eq_zero₂.2 l'', dist_ext, dist_comm (Λ.emb _)] at this
  change _ - deg D Y' ≤ a * (_ - rk Y') + ε
  linarith [mul_le_mul_of_nonneg_left (add_le_add d.le d'.le) q]

instance [Invariant L] [PreModel₂ L] : World Λ.closure.lin where
  toComplete := Class.complete_lin _ (Class.closed_closure _)
  rk_tens x y := by rw [← Class.rk_incl]; simpa [tens] using Tensor.rk_tens (Λ.on_incl x) (Λ.on_incl y)
  bdl_perm g X b := show Bdl (Λ.closure.incl _) by rw [incl_perm]; exact Invariant.bdl_perm g b
  ht_perm g X b := (congrArg ht (Λ.incl_perm g X)).trans (ht_perm g b)
  vol_perm g D X := (congrArg (vol _) (Λ.incl_perm g X)).trans (vol_perm ..)
  exists_packing ι _ _ := by
    obtain ⟨Φ, ⟨⟨Q, a⟩, b, f, i⟩, n⟩ := PreModel₂.exists_packing (L := L) ι
    exact ⟨Λ.ext Φ, ⟨⟨Λ.ext Q, by simpa using congrArg (Λ.ext ·) a⟩, by simpa using congrArg (Λ.ext ·) b, by simpa using congrArg (Λ.ext ·) f,
      by simpa using congrArg (Λ.ext ·) i⟩, Λ.ext.neutral_iff.2 n⟩
  deg_tens D E S X Y x y a b := by
    simpa only [Λ.deg_incl, map_add, incl_tens, Class.rk_incl] using
      World.deg_tens (fun i => Λ.emb.div (D i)) (fun i => Λ.emb.div (E i)) (Λ.on_incl x) (Λ.on_incl y) a b
  slopes_tens D E S X' X Y' Y x' x y' y a' a b' b l k := by
    have h := World.slopes_tens (fun i => Λ.emb.div (D i)) (fun i => Λ.emb.div (E i)) (Λ.on_incl x') (Λ.on_incl x) (Λ.on_incl y') (Λ.on_incl y) a' a b' b l k
    simp only [← map_add, ← incl_tens, ← Hom.map_sup] at h
    exact ⟨h.1, fun s t p q Z => h.2 s t (Λ.slopesLe_incl a' a l p) (Λ.slopesLe_incl b' b k q) (Λ.closure.incl Z)⟩

end Power

variable (L) in
theorem exists_completion [Invariant L] [PreModel₂ L] : ∃ (L' : Lin) (_ : World L') (e : Ext L L'), e.Keeps ∧
    ∀ {ι : Type} [Finite ι] {Y : L'.Sub ι}, Bdl Y → ∀ ε > 0, ∃ X, Bdl X ∧ dist (e X) Y < ε ∧ ht X < ht Y + ε := by
  obtain ⟨L', _, ⟨Λ⟩⟩ := exists_power L
  exact ⟨_, inferInstance, Λ.ext, Λ.keeps_ext, fun {ι _ Y} b ε p => (Λ.exists_low (Class.incl_mem _ Y) b p).imp fun X h => by
    rwa [dist_comm, Λ.dist_ext, dist_comm]⟩

theorem _root_.GaussianFoundations.Ext.Keeps.slopesNear_iff {e : Ext L L'} (k : e.Keeps) {Y' Y : L.Sub ι} (q : IsSubbundlePair Y' Y) (a m : ℝ) :
    SlopesNear (fun _ => 0) (e Y') (e Y) a m ↔ SlopesNear (fun _ => 0) Y' Y a m := by
  have d {X : L.Sub ι} (b : Bdl X) : deg (fun _ => 0) (e X) = deg (fun _ => 0) X := by simpa using e.deg_eq (fun _ => 0) b
  refine ⟨fun h X x l l' => by simpa [d x, d q.1] using h (e X) (e.bdl_iff.2 x) (e.mono l) (e.mono l'), fun h X x l l' => le_of_forall_pos_le_add fun ε p => ?_⟩
  obtain ⟨t, p, b⟩ := exists_bound (D := fun _ => 0) (w := -a) (m := m + deg (fun _ => 0) Y' - a * rk Y') q.1 q.2 q.3
    (fun X x p q => by linarith [h X x p q]) p
  have := k p b X x
  simp only [map_zero, excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] at this
  rw [d q.1, e.rk_eq]; linarith

end GaussianFoundations.Limit

namespace GaussianFoundations.Cat
open CategoryTheory Statement Bridge

theorem completionsExist : CompletionsExist := by
  intro C P _ _ _ _ _ _ τ
  obtain ⟨L, _, ⟨K⟩⟩ := exists_colimit (U := factor C) (·.2.2)
  let _ := K.tensor; let _ := K.atlas.degrees τ; have := K.invariant τ; have := K.incompleteModel_tensor τ
  obtain ⟨L', _, e, keeps, dense⟩ := GaussianFoundations.Limit.exists_completion L
  obtain ⟨δ, real⟩ := K.atlas.exists_realizes τ e
  have r l h : Realizes τ δ ((K.φ l h).comp e.toEmb) := by
    obtain ⟨a, b, c⟩ := real (K.mem_atlas l h)
    simp only [Chart.comp, Hom.comp_apply, Chart.pull_apply, push_id] at a b c
    exact ⟨a, b, c⟩
  refine ⟨L', _, ⟨⟨fun l h => (K.φ l h).comp e.toEmb, fun h h' X => congrArg (e ·) (K.cons h h' X), fun h' h X c => congrArg (e ·) (K.canon h' h X c)⟩,
    fun g l h X => (e.map_perm ..).symm.trans (congrArg (e ·) (K.move_apply ..)), fun l h => (r l h).bdl, fun l h => (r l h).ht_eq,
    fun {ι} _ l h X' X Q a m x' x q => ?_, fun b ε p => ?_⟩, δ, r⟩
  · have := K.atlas.near_iff τ (K.mem_atlas l h) (fun _ : ι => le_refl 0) (by rwa [ambient_self_eq_top]) (by rwa [ambient_self_eq_top]) q a m
    simp only [map_zero, sub_zero, Chart.pull_apply, push_id] at this
    refine (keeps.slopesNear_iff ⟨trivial, trivial, (K.φ l h).mono q.le⟩ a m).trans (.trans ?_ this)
    exact forall_congr' fun Z => by rw [← K.atlas.deg_eq, ← K.atlas.deg_eq]; exact ⟨fun h => h trivial, fun h _ => h⟩
  · obtain ⟨X, x, d, low⟩ := dense b ε p
    obtain ⟨l, h, X, rfl⟩ := K.onto X
    exact ⟨l, _, ⟨h, X, rfl⟩, d, (e.ht_eq x).trans_lt low⟩

end GaussianFoundations.Cat
