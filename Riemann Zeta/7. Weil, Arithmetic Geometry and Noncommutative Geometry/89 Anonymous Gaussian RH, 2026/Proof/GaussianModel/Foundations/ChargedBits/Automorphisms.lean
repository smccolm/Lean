-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.RingActionGraphs
import GaussianModel.Foundations.Slopes.Degree

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv
variable {L : Lin} {ι : Type} [Finite ι] {G : Graph L} {a : AddMonoid.End L.M}

/-- Construction for automorphisms used in `TestsBoundedBy.IsGraph.mem_act`. -/
def act (G : Graph L) (X : L.Sub ι) : L.Sub ι := (G.left ι ⊓ X.comap (.pull (.inl (), ·))).map (.pull (.inr (), ·))

theorem IsGraph.mem_act (g : IsGraph G a) {X : L.Sub ι} {y} : y ∈ act G X ↔ ∃ x ∈ X, (fun i => a (x i)) = y :=
  ⟨by rintro ⟨x, m, rfl⟩; simp [g _] at m; exact ⟨_, m.2, by simp [m.1]⟩,
    fun ⟨x, m, e⟩ => ⟨fun p => p.1.elim (fun _ => x p.2) fun _ => a (x p.2), by simpa [g _] using m, by simpa⟩⟩

theorem IsGraph.map_left (g : IsGraph G a) : (G.left ι).map (.pull (.inl (), ·)) = ⊤ :=
  top_le_iff.1 fun x _ => ⟨fun p => p.1.elim (fun _ => x p.2) fun _ => a (x p.2), by simp [g _], by simp⟩

theorem IsGraph.inj_left (g : IsGraph G a) (h : Function.Injective a) (k) {X : L.Sub _} :
    ∀ x ∈ G.left ι ⊓ X, (Mat.pull (k, ·)).app x = 0 → x = 0 := fun x m e => by
  have m i : a (x (.inl (), i)) = x (.inr (), i) := (g _).1 (mem_left.1 m.1 i)
  obtain _ | _ := k <;> simp [funext_iff, Unique.forall_iff, ← m, map_eq_zero_iff _ h] at e ⊢ <;> exact e

variable [Ranked L] [Degrees L]

/-- `(ends (Neutral : Class L))ˣ`, as used in `TestsBoundedBy.Auto.emb_le`, `TestsBoundedBy.Auto.emb_eq`. -/
abbrev Auto (L : Lin) [Ranked L] [Degrees L] := (ends (Neutral : Class L))ˣ

namespace Auto
variable (u v : Auto L) {X Y : L.Sub ι}

/-- Construction for automorphisms used in `TestsBoundedBy.Auto.mem_emb`, `TestsBoundedBy.Auto.exists_emb`. -/
def equiv : L.M ≃+ L.M := ⟨⟨u.1.1, u⁻¹.1.1, fun x => congr($(u.inv_mul).1 x), fun x => congr($(u.mul_inv).1 x)⟩, map_add _⟩

theorem exists_emb : ∃ π : Emb L L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι),
    (∀ x, (fun i => u.equiv (x i)) ∈ π X ↔ x ∈ X) ∧ (∀ C : Class L, u.1.1 ∈ ends C → C X → C (π X)) ∧ ∀ D, Bdl X → deg D X ≤ deg D (π X) := by
  obtain ⟨G, g, n⟩ := u.1.2
  have mem {ι : Type} [Finite ι] (X : L.Sub ι) (x : ι → L.M) : (fun i => u.equiv (x i)) ∈ act G X ↔ x ∈ X :=
    g.mem_act.trans ⟨fun ⟨y, m, e⟩ => u.equiv.injective.comp_left e ▸ m, fun m => ⟨x, m, rfl⟩⟩
  have sur {ι : Type} : Function.Surjective fun (x : ι → L.M) i => u.equiv (x i) := u.equiv.surjective.comp_left
  have nat {ι κ : Type} (f : Mat ι κ) (x : ι → L.M) : f.app (fun i => u.equiv (x i)) = fun k => u.equiv (f.app x k) :=
    funext (f.app_natural u.equiv.toAddMonoidHom x)
  refine ⟨⟨.mk' (act G) (fun X Y => Lin.Sub.ext (sur.forall.2 (by simp [mem])))
    (fun f X => Lin.Sub.ext (sur.forall.2 fun y => by rw [mem, mem_map (X := act G X), sur.exists]; simp [mem, nat, funext_iff]))
    fun f X => Lin.Sub.ext (sur.forall.2 (by simp [mem, nat])), fun X => ?_⟩, fun {ι} _ X => ⟨mem X, fun C c h => ?_, fun D h => ?_⟩⟩
  · refine (rk_map_eq (g.inj_left u.equiv.injective _)).trans ?_
    rw [← rk_map_eq (g.inj_left u.equiv.injective (.inl ())), map_inf_comap, g.map_left, top_inf_eq]
  · exact C.map (C.inf (C.left (g.of_ends c)) (C.comap h))
  · have := Fintype.ofFinite ι
    refine le_trans ?_ (deg_le_map (D := fun p => D p.2) (.pull fun _ => le_rfl) (Bdl.inf (Bdl.left n.1) (Bdl.comap h)) (g.inj_left u.equiv.injective _))
    have e : deg (fun p => D p.2) (G.left ι) = deg D ⊤ := by rw [deg_top, deg, vol_left, ht_left n.1, n.2]; simp [g.rk_eq]
    simpa only [g.map_left, top_sup_eq, e, add_comm (deg D ⊤), add_le_add_iff_right] using
      deg_fibre (f := .pull (.inl (), ·)) (D := fun p => D p.2) (E := D) (.pull fun _ => le_rfl) (Bdl.left n.1) h

/-- `u.exists_emb.choose`, as used in `TestsBoundedBy.Auto.emb_le`, `TestsBoundedBy.Auto.emb_eq`. -/
def emb : Emb L L := u.exists_emb.choose

theorem mem_emb {x} : (fun i => u.equiv (x i)) ∈ u.emb X ↔ x ∈ X := (u.exists_emb.choose_spec X).1 x
theorem class_emb {C : Class L} : u.1.1 ∈ ends C → C X → C (u.emb X) := (u.exists_emb.choose_spec X).2.1 C
theorem isBundle_emb : Bdl X → Bdl (u.emb X) := u.class_emb (u.1.2.imp fun _ h => ⟨h.1, h.2.1⟩)

theorem emb_le : u.emb X ≤ Y ↔ ∀ x ∈ X, (fun i => u.1.1 (x i)) ∈ Y :=
  ⟨fun h _ m => h (u.mem_emb.2 m), fun h => u.equiv.surjective.comp_left.forall.2 fun x m => h x (u.mem_emb.1 m)⟩

theorem emb_eq (h : ∀ x ∈ X, (fun i => u.1.1 (x i)) ∈ Y) (r : rk Y ≤ rk X) : u.emb X = Y := eq_of_le_of_rk_le (u.emb_le.2 h) (by simpa)

@[simp] theorem emb_one : emb 1 X = X := emb_eq _ (fun _ => id) le_rfl
theorem emb_mul : emb (u * v) X = u.emb (v.emb X) := emb_eq _ (fun _ m => u.mem_emb.2 (v.mem_emb.2 m)) (by simp)

theorem deg_emb (D) (h : Bdl X) : deg D (u.emb X) = deg D X := by
  have k (u : Auto L) {X : L.Sub ι} (h) : deg D X ≤ deg D (u.emb X) := (u.exists_emb.choose_spec X).2.2 D h
  exact le_antisymm (by simpa [← emb_mul] using k u⁻¹ (u.isBundle_emb h)) (k u h)

end Auto

/-- Construction for automorphisms used in `TestsBoundedBy.Germ.lives_emb`, `TestsBoundedBy.Germ.emb_congr`. -/
def finitary : Subgroup (Perm Site) where
  carrier := {σ | ∃ I : Finset Site, ∀ s ∉ I, σ s = s}
  one_mem' := ⟨∅, by simp⟩
  mul_mem' := fun ⟨I, a⟩ ⟨J, b⟩ => ⟨I ∪ J, by simp +contextual [a, b]⟩
  inv_mem' := .imp fun _ h s m => Perm.inv_eq_iff_eq.2 (h s m).symm

theorem swap_fix (s t : Site) : ∀ u ∉ ({s, t} : Finset Site), swap s t u = u := by simp +contextual [swap_apply_of_ne_of_ne]

theorem exists_swaps (g : Perm Site) (P : Perm Site → Prop) (one : P 1) (mul : ∀ s t h, g s ≠ s → g t ≠ t → P h → P (swap s t * h))
    (I : Finset Site) : ∃ h, P h ∧ ∀ s, s ∈ I ∨ g s = s → h s = g s := by
  induction I using Finset.induction with
  | empty => exact ⟨1, one, by simp +contextual⟩
  | insert a I _ ih =>
    obtain ⟨h, p, e⟩ := ih
    by_cases x : h a = g a; exact ⟨h, p, by grind⟩
    have := h.injective; have := g.injective
    refine ⟨_, mul (h a) (g a) h (fun y => ?_) (by grind) p, fun s m => ?_⟩
    · have := h.injective ((e _ (.inr y)).trans y); grind
    · simp only [Perm.mul_apply, swap_apply_def]; grind

end GaussianFoundations.TestsBoundedBy
