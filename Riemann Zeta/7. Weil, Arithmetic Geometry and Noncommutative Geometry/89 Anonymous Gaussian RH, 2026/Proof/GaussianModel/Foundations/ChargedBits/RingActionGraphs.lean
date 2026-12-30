-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Completeness
import GaussianModel.Foundations.Ultralimits.SubquotientRank

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub
variable {L L' : Lin} {ι κ α R : Type} [Finite ι] [Finite κ] [Finite α] [Ring R]

/-- `L.Sub (Unit ⊕ Unit)`, as used in `TestsBoundedBy.IsRep.isGraph`, `TestsBoundedBy.Sends.hom`. -/
abbrev Graph (L : Lin) := L.Sub (Unit ⊕ Unit)

/-- `∀ x, x ∈ G ↔ a (x (.inl ())) = x (.inr ())`, as used in `TestsBoundedBy.IsGraph.hom`, `TestsBoundedBy.IsRep.of_fun`. -/
def IsGraph (G : Graph L) (a : AddMonoid.End L.M) : Prop := ∀ x, x ∈ G ↔ a (x (.inl ())) = x (.inr ())

/-- Predicate for ring action graphs used in `TestsBoundedBy.Sends.hom`, `TestsBoundedBy.sends_emb`. -/
def Sends (G : Graph L) (X Y : L.Sub ι) : Prop := G.left ι ⊓ X.comap (.pull (.inl (), ·)) ≤ Y.comap (.pull (.inr (), ·))

/-- `∃ op : R →+* AddMonoid.End L.M, ∀ a, IsGraph (G a) (op a)`, as used in `TestsBoundedBy.IsRep.hom`, `TestsBoundedBy.IsRep.lim`. -/
def IsRep (G : R → Graph L) : Prop := ∃ op : R →+* AddMonoid.End L.M, ∀ a, IsGraph (G a) (op a)

variable {G : Graph L} {a b : AddMonoid.End L.M} {X Y : L.Sub ι}

theorem Sends.hom (h : Sends G X Y) (φ : Hom L L') : Sends (φ G) (φ X) (φ Y) := by simpa [Sends] using φ.mono h

@[simp] theorem sends_emb [Ranked L] [Ranked L'] (φ : Emb L L') : Sends (φ G) (φ X) (φ Y) ↔ Sends G X Y := by
  conv_rhs => rw [Sends, ← φ.le_iff]
  simp [Sends]

namespace IsGraph
variable (h : IsGraph G a)
include h

theorem sends : Sends G X Y ↔ ∀ x ∈ X, (fun i => a (x i)) ∈ Y :=
  ⟨fun s x m => by simpa using @s (fun p => p.1.elim (fun _ => x p.2) fun _ => a (x p.2)) (by simpa [h _] using m),
    fun s x m => by simp [h _] at m; simpa [m.1] using s _ m.2⟩

theorem unique {G'} (h' : IsGraph G' a) : G = G' := by ext; rw [h, h']

theorem map_fst : G.map .fst = ⊤ := top_le_iff.1 fun x _ => ⟨Sum.elim x fun i => a (x i), (h _).2 rfl, by simp⟩

theorem inj : ∀ x ∈ G, Mat.fst.app x = 0 → x = 0 := fun x m e => by
  simp [funext_iff, Unique.forall_iff, h _] at m e ⊢; simp [← m, e]

theorem rk_eq [Ranked L] : rk G = 1 := by rw [← rk_map_eq h.inj, h.map_fst]; simp

theorem rk_tens [Ranked L] (s : Sends G X X) : rk (G.tens X) = rk X := by
  refine (Ranked.rank_map (f := .pull (.inl (), ·)) (fun x m e => ?_) (le_antisymm (map_le_iff.2 fun x m => ?_) fun x m => ?_)).symm
  · simp [funext_iff, Unique.forall_iff, h _] at m e ⊢; simp [← m.1, e]
  · simpa using (mem_tens.1 m).2 _
  · exact ⟨fun p => p.1.elim (fun _ => x p.2) fun _ => a (x p.2), by simpa [h _] using ⟨m, h.sends.1 s x m⟩, by simp⟩

theorem hom (φ : Hom L L') : ∃ b, IsGraph (φ G) b := by
  have t (u : L'.M) : ∃ x ∈ φ G, x (.inl ()) = u := by
    have : (fun _ => u) ∈ (φ G).map .fst := by rw [← φ.map_map, h.map_fst]; simp
    simpa [funext_iff, Unique.forall_iff] using this
  have i {x y} (m : x ∈ φ G) (m' : y ∈ φ G) (e : x (.inl ()) = y (.inl ())) : x = y := by
    have l := φ.mono (show G ⊓ ker .fst ≤ ⊥ from fun x m => h.inj x m.1 m.2)
    simpa [sub_eq_zero] using @l (x - y) (by simpa [funext_iff, Unique.forall_iff, e] using sub_mem m m')
  choose f m e using t
  refine ⟨AddMonoidHom.mk' (f · (.inr ())) fun u v => congrFun (i (m _) (add_mem (m u) (m v)) (by simp [e])) _, fun x =>
    ⟨fun k => congrFun (i (m _) k (e _)) _, fun k => ?_⟩⟩
  convert m (x (.inl ())); ext (_ | _); exacts [(e _).symm, k.symm]

end IsGraph

/-- Construction for ring action graphs used in `TestsBoundedBy.IsGraph.of_ends`, `TestsBoundedBy.mor_zero`. -/
def ends (C : Class L) : Subring (AddMonoid.End L.M) :=
  let p (i : Fin 3) : Mat (Fin 3) Unit := .pull fun _ => i
  { carrier := {a | ∃ G, IsGraph G a ∧ C G}
    zero_mem' := ⟨ker .snd, fun x => by simp [funext_iff, Unique.forall_iff, eq_comm], by in_class⟩
    one_mem' := ⟨ker (.fst - .snd), fun x => by simp [funext_iff, Unique.forall_iff, sub_eq_zero], by in_class⟩
    neg_mem' := fun ⟨G, g, c⟩ => ⟨G.comap (.pair .fst (-.snd)), fun x => Iff.trans (by simp [g _]; rfl) neg_eq_iff_eq_neg.symm, C.comap c⟩
    add_mem' {a b} := fun ⟨G, g, c⟩ ⟨H, h, d⟩ =>
      ⟨(G.comap (.pair (p 0) (p 1)) ⊓ H.comap (.pair (p 0) (p 2))).map (.pair (p 0) (p 1 + p 2)), fun x =>
        show _ ↔ a _ + b _ = _ from ⟨by rintro ⟨y, m, rfl⟩; simp [g _, h _, p] at m; simp [p, m], fun e =>
          ⟨![x (.inl ()), a (x (.inl ())), b (x (.inl ()))], by simp [g _, h _, p], by simpa [p, funext_iff, Unique.forall_iff]⟩⟩, by in_class⟩
    mul_mem' {a b} := fun ⟨G, g, c⟩ ⟨H, h, d⟩ =>
      ⟨(H.comap (.pair (p 0) (p 1)) ⊓ G.comap (.pair (p 1) (p 2))).map (.pair (p 0) (p 2)), fun x =>
        ⟨by rintro ⟨y, m, rfl⟩; simp [g _, h _, p] at m; simp [p, m], fun e =>
          ⟨![x (.inl ()), b (x (.inl ())), x (.inr ())], by simpa [g _, h _, p], by simp [p, funext_iff]⟩⟩, by in_class⟩ }

theorem IsGraph.of_ends {C : Class L} (h : IsGraph G a) : a ∈ ends C → C G := fun ⟨_, g, c⟩ => g.unique h ▸ c

namespace IsRep
variable {G : R → Graph L}

/-- `h.choose`, as used in `TestsBoundedBy.IsRep.isGraph`. -/
def op (h : IsRep G) : R →+* AddMonoid.End L.M := h.choose
theorem isGraph (h : IsRep G) (a) : IsGraph (G a) (h.op a) := h.choose_spec a

theorem of_fun (f : R → AddMonoid.End L.M) (g : ∀ a, IsGraph (G a) (f a)) (one : ∀ u, f 1 u = u)
    (mul : ∀ a b u, f (a * b) u = f a (f b u)) (add : ∀ a b u, f (a + b) u = f a u + f b u) : IsRep G :=
  ⟨.mk' ⟨⟨f, AddMonoidHom.ext one⟩, fun a b => AddMonoidHom.ext (mul a b)⟩ fun a b => AddMonoidHom.ext (add a b), g⟩

theorem hom (h : IsRep G) (φ : Hom L L') : IsRep fun a => φ (G a) := by
  obtain ⟨op, h⟩ := h
  choose f g using fun a => (h a).hom φ
  let p (i : Fin 3) : Mat (Fin 3) Unit := .pull fun _ => i
  refine of_fun f g (fun u => ?_) (fun a b u => ?_) fun a b u => ?_
  · have l := φ.mono (X := ⊤) (Y := (G 1).comap (.pair (1 : Mat Unit Unit) 1)) fun x => by simp [h _ _]
    simpa [g _ _] using @l fun _ => u
  · have l := φ.mono (X := (G b).comap (.pair (p 0) (p 1)) ⊓ (G a).comap (.pair (p 1) (p 2))) (Y := (G (a * b)).comap (.pair (p 0) (p 2)))
      fun x => by simp +contextual [h _ _, p]
    simpa [g _ _, p] using @l ![u, f b u, f a (f b u)]
  · have l := φ.mono (X := (G a).comap (.pair (p 0) (p 1)) ⊓ (G b).comap (.pair (p 0) (p 2))) (Y := (G (a + b)).comap (.pair (p 0) (p 1 + p 2)))
      fun x => by simp [h _ _, p]; intro e e'; rw [← e, ← e']; rfl
    simpa [g _ _, p] using @l ![u, f a u, f b u]

theorem lim {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] [Ranked L'] {P : Families L} (Λ : UltraOn 𝒰 P L')
    {G : ∀ i, R → Graph (L i)} (h : ∀ i, IsRep (G i)) (p : ∀ a, P (G · a)) : IsRep fun a => Λ.lim (G · a) := by
  let φ : Hom P.toClass.lin L' := Λ.limHom (fun i => (term i).comp P.toClass.incl) P.toClass.incl_mem
  have : IsRep fun a => P.toClass.toLin (family (G · a)) (by simpa using p a) :=
    of_fun (fun a => AddMonoidHom.mk' (M := ∀ i, (L i).M) (G := ∀ i, (L i).M) (fun u i => (h i).op a (u i)) fun u v => funext fun i => map_add ..)
      (fun a x => (forall_congr' fun i => (h i).isGraph a _).trans funext_iff.symm)
      (fun u => funext fun i => congr($(map_one (h i).op) (u i))) (fun a b u => funext fun i => congr($(map_mul (h i).op a b) (u i)))
      fun a b u => funext fun i => congr($(map_add (h i).op a b) (u i))
  convert this.hom φ using 2; show _ = Λ.lim _; simp

theorem subquot (h : IsRep G) (S : Subquot L α) (top : ∀ a, Sends (G a) S.top S.top) (bot : ∀ a, Sends (G a) S.bot S.bot) :
    IsRep (fun a => S.lax (G a)) ∧
      ∀ {ι : Type} [Finite ι] (a) (X Y : S.lin.Sub ι), Sends (G a) (S.lift X) (S.lift Y) → Sends (S.lax (G a)) X Y := by
  obtain ⟨op, h⟩ := h
  let c : S.top →+ S.lin.M := .mk' (fun t => S.cls (fun _ : Unit => t) ()) fun _ _ => rfl
  have sur : Function.Surjective c := fun u => let ⟨t, e⟩ := S.cls_surjective fun _ : Unit => u; ⟨t (), congrFun e ()⟩
  have zero (t) : c t = 0 ↔ t.1 ∈ S.bot := by
    show S.cls (fun _ : Unit => t) () = 0 ↔ _; simpa [funext_iff, Unique.forall_iff, Subquot.flat] using S.cls_eq_zero (t := fun _ : Unit => t)
  let r (a) : S.top →+ S.top := .mk' (fun t => ⟨_, (h a).sends.1 (top a) _ t.2⟩) fun _ _ => by ext; simp
  have k (a) : ∃ f : AddMonoid.End S.lin.M, ∀ t, f (c t) = c (r a t) :=
    ⟨c.liftOfSurjective sur ⟨c.comp (r a), fun t m => (zero _).2 ((h a).sends.1 (bot a) _ ((zero _).1 m))⟩,
      c.liftOfRightInverse_comp_apply _ _ _⟩
  choose f e using k
  have g (a) : IsGraph (S.lax (G a)) (f a) := fun x => by
    rw [S.lax_apply, S.mem_induce]; constructor
    · rintro ⟨t, m, rfl⟩
      exact (e a (t _)).trans (congrArg c (Subtype.ext (funext fun i => (h a _).1 (mem_left.1 m i))))
    · intro k; obtain ⟨t, m⟩ := sur (x (.inl ()))
      refine ⟨Sum.elim (fun _ => t) fun _ => r a t, mem_left.2 fun i => (h a _).2 rfl, ?_⟩
      rw [← m, e] at k; ext (_ | _); exacts [m, k]
  refine ⟨of_fun f g (sur.forall.2 fun t => ?_) (fun a b => sur.forall.2 fun t => ?_) fun a b => sur.forall.2 fun t => ?_,
    fun a X Y s => (g a).sends.2 (S.cls_surjective.forall.2 fun t m => ?_)⟩
  · rw [e]; congr 1; ext; simp [r]
  · simp only [e]; congr 1; ext; simp [r]
  · simp only [e, ← map_add]; congr 1; ext i; exact congr($(map_add op a b) (t.1 i))
  · convert (S.flat_mem_lift Y (t := fun i => r a (t i))).1 ((h a).sends.1 s _ ((S.flat_mem_lift X).2 m))
    exact e a (t _)

end IsRep
end GaussianFoundations.TestsBoundedBy
