-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.RingAction
import GaussianModel.Foundations.Ultralimits.Completeness

noncomputable section
namespace GaussianFoundations.Cube
open Lin.Sub Filter Topology
variable {R : Type} [Ring R] {ι κ : Type}

theorem exists_action {L L' : Lin} [Module R L.M] [Acts R L] (φ : Hom L L') : ∃ (_ : Module R L'.M) (_ : Acts R L'),
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (X : L.Sub κ), φ (image f X) = image f (φ X) := by
  choose G hG using Acts.graph (R := R) (L := L)
  have ex r : ∃ e : L'.M →+ L'.M, ∀ x, x ∈ φ (G r) ↔ e (x (.inl ())) = x (.inr ()) := by
    have h1 : ⊤ ≤ (φ (G r)).map .fst := by
      simpa using φ.mono (show ⊤ ≤ (G r).map .fst from fun x _ => ⟨Sum.elim x (r • x), by simp [hG]⟩)
    have h2 : φ (G r) ⊓ ker .fst ≤ ker .snd := by
      simpa using φ.mono (show G r ⊓ ker .fst ≤ ker .snd from fun x => by simp +contextual [hG, funext_iff, Unique.forall_iff, eq_comm (a := r • _)])
    have t x : ∃ y ∈ φ (G r), y (.inl ()) = x := by simpa [funext_iff, Unique.forall_iff] using @h1 (fun _ => x) trivial
    choose y hy e using t
    have u x (h : x ∈ φ (G r)) : y (x (.inl ())) (.inr ()) = x (.inr ()) := by
      simpa [funext_iff, Unique.forall_iff, sub_eq_zero] using h2 (mem_inf.2 ⟨sub_mem (hy (x (.inl ()))) h, by simp [e]⟩)
    refine ⟨.mk' (fun x => y x (.inr ())) fun a b => by simpa [e] using u _ (add_mem (hy a) (hy b)), fun x => ⟨u x, fun h => ?_⟩⟩
    convert hy (x (.inl ())); ext (_ | _); exacts [(e _).symm, h.symm]
  choose e he using ex
  let π (k : Fin 3) : Mat (Fin 3) Unit := .pull fun _ => k
  have law (a b c : R) (f g h : Mat (Fin 3) (Unit ⊕ Unit)) (l : (G a).comap f ⊓ (G b).comap g ≤ (G c).comap h) x :
      f.app x ∈ φ (G a) → g.app x ∈ φ (G b) → h.app x ∈ φ (G c) := by have := φ.mono l; simpa using @this x
  let _ : SMul R L'.M := ⟨fun r => e r⟩
  have sm (r : R) (x : L'.M) : r • x = e r x := rfl
  let m : Module R L'.M := .ofMinimalAxioms (fun r => map_add (e r))
    (fun a b x => by
      simpa [he, π, sm] using law a b (a + b) (.pair (π 0) (π 1)) (.pair (π 0) (π 2)) (.pair (π 0) (π 1 + π 2))
        (fun x => by simp +contextual [hG, add_smul]) ![x, e a x, e b x])
    (fun a b x => by
      simpa [he, π, sm] using law a b (a * b) (.pair (π 1) (π 2)) (.pair (π 0) (π 1)) (.pair (π 0) (π 2))
        (fun x => by simp +contextual [hG, mul_smul]) ![x, e b x, e a (e b x)])
    fun x => by simpa [he, π, sm] using law 1 1 1 0 0 (.pair (π 0) (π 0)) (fun x => by simp [hG]) ![x, x, x]
  have a : Acts R L' := ⟨fun r => ⟨_, he r⟩⟩
  refine ⟨m, a, fun {ι κ} _ _ f X => ?_⟩
  let S : Mat (κ ⊕ ι × κ) ι := .of fun x i => ∑ k, x (.inr (i, k))
  have key {L : Lin} [Module R L.M] [Acts R L] (G : R → L.Sub (Unit ⊕ Unit)) (hG : ∀ r x, x ∈ G r ↔ r • x (.inl ()) = x (.inr ())) (X : L.Sub κ) :
      image f X = (X.comap .fst ⊓ inter fun p : ι × κ => (G (f p.1 p.2)).comap (.pull (Sum.elim (fun _ => .inl p.2) fun _ => .inr p))).map S := by
    ext y; rw [mem_image, Lin.Sub.mem_map]; constructor
    · rintro ⟨x, h, rfl⟩; exact ⟨Sum.elim x fun p => f p.1 p.2 • x p.2, by simpa [hG] using h, by ext; simp [S, act_apply]⟩
    · rintro ⟨x, h, rfl⟩; simp [hG] at h; exact ⟨_, h.1, by ext; simp [S, act_apply, h.2]⟩
  rw [key G hG, key (fun r => φ (G r)) he]; simp

theorem exists_limit {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (L : I → Lin) [∀ i, Module R (L i).M] [∀ i, Acts R (L i)]
    (r : ∀ i, Prerank (L i)) : ∃ (K : Lin) (_ : Ranked K) (_ : Complete K) (_ : Module R K.M) (_ : Acts R K)
      (lim : (∀ i, (L i).Sub Unit) → K.Sub Unit), lim (fun _ => ⊤) = ⊤ ∧ (∀ X Y, lim (fun i => X i ⊔ Y i) = lim X ⊔ lim Y) ∧
      (∀ X, Tendsto (fun i => (r i).rank (X i)) 𝒰 (𝓝 (rk (lim X)))) ∧
      (∀ (a : R) X Y, (∀ i, ∀ x ∈ X i, a • x ∈ Y i) → ∀ x ∈ lim X, a • x ∈ lim Y) ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (X : κ → ∀ i, (L i).Sub Unit),
        Tendsto (fun i => (r i).rank (image f (const fun k => X k i))) 𝒰 (𝓝 (rk (image f (const fun k => lim (X k))))) := by
  let _ : Module R (Lin.product L).M := Pi.module I (fun i => (L i).M) R
  have : Acts R (.product L) := ⟨fun a => by
    choose G h using fun i => Acts.graph (L := L i) a
    exact ⟨family G, fun x => by simp only [mem_family, h]; exact (funext_iff (f := a • x (.inl ()))).symm⟩⟩
  let Λ := ultra 𝒰 fun i => (r i).Quot
  let φ := Λ.limHom (fun i => (r i).proj.comp (term i)) fun _ => trivial
  obtain ⟨m, a, h⟩ := exists_action (R := R) φ
  have t {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι) : Tendsto (fun i => (r i).rank (X i)) 𝒰 (𝓝 (rk (φ (family X)))) := by
    simpa [φ] using Λ.tendsto_rk fun i => (r i).proj (X i)
  have im {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (X : ∀ i, (L i).Sub κ) : image f (family X) = family fun i => image f (X i) := by
    have e (x : κ → (Lin.product L).M) i j : act f x j i = act f (fun k => x k i) j := Finset.sum_apply (M := fun i => (L i).M) ..
    ext y; simp only [mem_image, mem_family]; constructor
    · rintro ⟨x, h, rfl⟩ i; exact ⟨_, h i, by simp [e]⟩
    · intro h; choose x h g using h
      exact ⟨fun k i => x i k, h, funext fun j => funext fun i => (e ..).trans (congrFun (g i) j)⟩
  refine ⟨_, inferInstance, inferInstance, m, a, fun X => φ (family X), by simp [φ], by simp [φ], t, fun a X Y l x hx => ?_, fun f X => ?_⟩
  · have := φ.mono (X := image (.of fun _ _ : Unit => a) (family X)) (Y := family Y) <| by
      rw [im, family_le_iff]; rintro i _ ⟨x, hx, rfl⟩; convert l i x hx; ext; simp [act_apply]
    rw [h] at this; exact this ⟨x, hx, by ext; simp [act_apply]⟩
  · convert t fun i => image f (const fun k => X k i) using 3
    rw [← im, h, show (family fun i => const fun k => X k i) = const fun k => family (X k) by
      ext; simp only [mem_const, mem_family]; exact forall_comm]
    simp only [const, Hom.map_inter, Hom.map_comap]

/-- Structure for layer with fields `M`, `N`, `le`. See `Cube.Layer.mem_lift`. -/
structure Layer (R V : Type) [Ring R] [AddCommGroup V] [Module R V] where
  /-- Field of `Layer` used by `Cube.Layer.mem_lift`, `Cube.Layer.mem_down`. -/
  M : Submodule R V
  /-- Field of `Layer` used by `Cube.Layer.q_eq_zero`, `Cube.Layer.mem_lift_bot`. -/
  N : Submodule R V
  le : N ≤ M

namespace Layer
variable {V : Type} [AddCommGroup V] [Module R V] (l : Layer R V)

/-- `l.M ⧸ l.N.comap l.M.subtype`, as used in `Cube.Layer.mem_lift`, `Cube.Layer.mem_down`. -/
def W : Type := l.M ⧸ l.N.comap l.M.subtype
instance : AddCommGroup l.W := Submodule.Quotient.addCommGroup _
instance : Module R l.W := Submodule.Quotient.module _

/-- `Submodule.mkQ _`, as used in `Cube.Layer.q_eq_zero`, `Cube.Layer.q_surjective`. -/
def q : l.M →ₗ[R] l.W := Submodule.mkQ _
theorem q_eq_zero {x} : l.q x = 0 ↔ x.1 ∈ l.N := Submodule.Quotient.mk_eq_zero _
theorem q_surjective (w : ι → l.W) : ∃ y : ι → l.M, (fun i => l.q (y i)) = w := (Submodule.mkQ_surjective _).comp_left w

/-- Construction for layer used in `Cube.Layer.mem_lift`, `Cube.Layer.lift_inf`. -/
def lift (X : AddSubgroup (ι → l.W)) : AddSubgroup (ι → V) :=
  (X.comap (l.q.toAddMonoidHom.compLeft ι)).map (l.M.subtype.toAddMonoidHom.compLeft ι)

/-- Construction for layer used in `Cube.Layer.mem_down`, `Cube.Layer.lift_down`. -/
def down (X : AddSubgroup (ι → V)) : AddSubgroup (ι → l.W) :=
  (X.comap (l.M.subtype.toAddMonoidHom.compLeft ι)).map (l.q.toAddMonoidHom.compLeft ι)

variable {l} {X Y : AddSubgroup (ι → l.W)}

theorem mem_lift {x} : x ∈ l.lift X ↔ ∃ y : ι → l.M, (fun i => l.q (y i)) ∈ X ∧ (fun i => (y i).1) = x := .rfl
theorem mem_down {X : AddSubgroup (ι → V)} {x} : x ∈ l.down X ↔ ∃ y : ι → l.M, (fun i => (y i).1) ∈ X ∧ (fun i => l.q (y i)) = x := .rfl

theorem mem_lift' {x} : x ∈ l.lift X ↔ ∃ h : ∀ i, x i ∈ l.M, (fun i => l.q ⟨x i, h i⟩) ∈ X :=
  mem_lift.trans ⟨by rintro ⟨y, h, rfl⟩; exact ⟨fun i => (y i).2, h⟩, fun ⟨_, h⟩ => ⟨_, h, rfl⟩⟩

@[simp] theorem mem_lift_top {x : ι → V} : x ∈ l.lift ⊤ ↔ ∀ i, x i ∈ l.M := by simp [mem_lift']
@[simp] theorem mem_lift_bot {x : ι → V} : x ∈ l.lift ⊥ ↔ ∀ i, x i ∈ l.N := by
  simpa [mem_lift', funext_iff, q_eq_zero] using fun (h : ∀ i, x i ∈ l.N) i => l.le (h i)

theorem lift_mono (h : X ≤ Y) : l.lift X ≤ l.lift Y := AddSubgroup.map_mono (AddSubgroup.comap_mono h)
theorem lift_inf : l.lift (X ⊓ Y) = l.lift X ⊓ l.lift Y := by
  ext; simp only [mem_lift', AddSubgroup.mem_inf]; exact ⟨fun ⟨h, a, b⟩ => ⟨⟨h, a⟩, h, b⟩, fun ⟨⟨h, a⟩, _, b⟩ => ⟨h, a, b⟩⟩

theorem lift_down (X : AddSubgroup (ι → V)) : l.lift (l.down X) = X ⊓ l.lift ⊤ ⊔ l.lift ⊥ := by
  simp only [lift, down, AddSubgroup.comap_map_eq, AddSubgroup.map_sup, AddSubgroup.map_comap_eq, AddSubgroup.comap_top,
    AddMonoidHom.comap_bot, AddMonoidHom.range_eq_map, inf_comm]

theorem down_lift (X : AddSubgroup (ι → l.W)) : l.down (l.lift X) = X := by
  rw [down, lift, AddSubgroup.comap_map_eq_self_of_injective, AddSubgroup.map_comap_eq_self_of_surjective]
  exacts [l.q_surjective, Subtype.val_injective.comp_left]

variable [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem lift_comap (f : Matrix ι κ R) : l.lift (X.comap (act f)) = l.lift ⊤ ⊓ (l.lift X).comap (act f) := by
  ext x; rw [AddSubgroup.mem_inf, mem_lift_top, mem_lift', ← exists_prop]
  refine exists_congr fun h => ?_
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_comap, mem_lift', exists_prop_of_true fun i => show act f x i ∈ l.M from sum_mem fun k _ => l.M.smul_mem _ (h k)]
  congr! with i
  simp only [act_apply, ← map_smul, ← map_sum]; congr 1; ext; simp

omit [Fintype κ] in
theorem lift_map (f : Matrix κ ι R) : l.lift (X.map (act f)) = (l.lift X).map (act f) ⊔ l.lift ⊥ := by
  have k : (l.lift X).map (act f) ≤ l.lift (X.map (act f)) := by
    have := lift_mono (X.le_comap_map (act f))
    rw [lift_comap, le_inf_iff] at this; exact AddSubgroup.map_le_iff_le_comap.2 this.2
  refine le_antisymm ?_ (sup_le k (lift_mono bot_le))
  suffices h : X.map (act f) ≤ l.down ((l.lift X).map (act f)) by
    have := lift_mono h
    rw [lift_down] at this; exact le_trans this (sup_le_sup_right inf_le_left _)
  rintro _ ⟨w, h, rfl⟩; obtain ⟨y, rfl⟩ := l.q_surjective w
  exact mem_down.2 ⟨act f y, ⟨_, mem_lift.2 ⟨y, h, rfl⟩, by ext; simp [act_apply]⟩, by ext; simp [act_apply]⟩

end Layer
end GaussianFoundations.Cube
