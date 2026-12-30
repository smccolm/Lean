-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.LinearRelations

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' L'' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {C : Class L} {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)]

/-- Structure for normal form with fields `α`, `g`, `K`, `const`. See `Expr.rk_eval`. -/
structure Expr (C : Class L) (σ : G → Type) [∀ g, Finite (σ g)] (κ : Type) [Finite κ] where
  /-- Field of `Expr` used by `Expr.rk_eval`, `Expr.dist_eval`. -/
  α : Type
  [finite : Finite α]
  /-- Field of `Expr` used by `Expr.rk_eval`, `Expr.dist_eval`. -/
  g : α → G
  /-- Field of `Expr` used by `Expr.rk_eval`, `Expr.dist_eval`. -/
  K : L.Sub ((Σ a, σ (g a)) ⊕ κ)
  const : C K

namespace Expr
attribute [instance] finite

/-- Construction for normal form used in `Expr.rk_eval`, `Expr.eval_mem`. -/
def eval (e : Expr C σ κ) (φ : PHom C L') (A : ∀ g, L'.Sub (σ g)) : L'.Sub κ := (φ e.K).relImage (sigma fun a => A (e.g a))

variable (σ) in
theorem exists_const {X : L.Sub κ} (h : C X) : ∃ e : Expr C σ κ, ∀ {L' : Lin} (φ : PHom C L') A, e.eval φ A = φ X :=
  ⟨⟨Empty, Empty.elim, X.comap .snd, C.comap h⟩, fun φ A => by
    ext; simp only [eval, φ.map_comap _ h, mem_relImage, rel_comap_snd]; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, zero_mem _, h⟩⟩⟩

variable (C σ) in
theorem exists_gen (g : G) : ∃ e : Expr C σ (σ g), ∀ {L' : Lin} (φ : PHom C L') A, e.eval φ A = A g :=
  ⟨⟨Unit, fun _ => g, relOfMat (.pull (⟨(), ·⟩)), C.relOfMat⟩, fun φ A => by
    simpa [eval] using map_pull_sigma (fun _ => A g) ()⟩

theorem exists_relImage (e : Expr C σ ι) {R : L.Sub (ι ⊕ κ)} (h : C R) :
    ∃ e' : Expr C σ κ, ∀ {L' : Lin} (φ : PHom C L') A, e'.eval φ A = (φ R).relImage (e.eval φ A) :=
  ⟨⟨e.α, e.g, R.relComp e.K, C.relComp h e.const⟩, fun φ A => by simp [eval, h, e.const]⟩

theorem exists_map (e : Expr C σ ι) (f : Mat ι κ) : ∃ e' : Expr C σ κ, ∀ {L' : Lin} (φ : PHom C L') A, e'.eval φ A = (e.eval φ A).map f := by
  simpa using e.exists_relImage (C.relOfMat (f := f))

theorem exists_comap (e : Expr C σ ι) (f : Mat κ ι) : ∃ e' : Expr C σ κ, ∀ {L' : Lin} (φ : PHom C L') A, e'.eval φ A = (e.eval φ A).comap f := by
  simpa using e.exists_relImage (C.relSymm (C.relOfMat (f := f)))

theorem exists_prod (e : Expr C σ ι) (e' : Expr C σ κ) :
    ∃ p : Expr C σ (ι ⊕ κ), ∀ {L' : Lin} (φ : PHom C L') A, p.eval φ A = (e.eval φ A).prod (e'.eval φ A) := by
  have key (g : e.α ⊕ e'.α → G) : ∃ m : Mat _ _, ∀ {L' : Lin} (A : ∀ g, L'.Sub (σ g)),
      (sigma fun a => A (g a)).map m = (sigma fun a => A (g (.inl a))).prod (sigma fun a => A (g (.inr a))) :=
    ⟨.pull (Equiv.sumSigmaDistrib fun a => σ (g a)).symm, fun A => by rw [← reindex_eq_map]; ext; simp⟩
  obtain ⟨γ, _, g, m, h⟩ : ∃ (γ : Type) (_ : Finite γ) (g : γ → G) (m : Mat _ _), ∀ {L' : Lin} (A : ∀ g, L'.Sub (σ g)),
      (sigma fun a => A (g a)).map m = (sigma fun a => A (e.g a)).prod (sigma fun a => A (e'.g a)) := ⟨_, _, _, key (Sum.elim e.g e'.g)⟩
  have c := C.relProd e.const e'.const
  exact ⟨⟨γ, g, (e.K.relProd e'.K).relComp (relOfMat m), C.relComp c C.relOfMat⟩, fun φ A => by simp [eval, c, h, e.const, e'.const]⟩

theorem exists_inf (e e' : Expr C σ ι) : ∃ p : Expr C σ ι, ∀ {L' : Lin} (φ : PHom C L') A, p.eval φ A = e.eval φ A ⊓ e'.eval φ A := by
  obtain ⟨p, h⟩ := e.exists_prod e'
  simpa only [h, ← inf_eq_comap] using p.exists_comap (κ := ι) (.pair 1 1)

variable (e : Expr C σ κ) {A : ∀ g, L.Sub (σ g)}

theorem eval_mem {P : Class L'} {φ : PHom C L'} {A : ∀ g, L'.Sub (σ g)} (c : φ.range ≤ P) (h : ∀ g, P (A g)) : P (e.eval φ A) :=
  P.relImage (c (φ.range_self e.const)) (P.sigma fun _ => h _)

theorem rk_eval [Ranked L'] (φ : PHom C L') (A : ∀ g, L'.Sub (σ g)) : rk (e.eval φ A) =
    rk ((sigma fun a => A (e.g a)) ⊓ φ (e.K.map .fst)) - rk ((sigma fun a => A (e.g a)) ⊓ φ (e.K.comap .inl)) + rk (φ (e.K.comap .inr)) := by
  simp only [eval, rk_relImage, φ.map_map _ e.const, φ.map_comap _ e.const]

theorem dist_eval [Ranked L'] [Fintype e.α] (φ ψ : PHom C L') (A B : ∀ g, L'.Sub (σ g)) :
    dist (e.eval φ A) (e.eval ψ B) ≤ dist (φ e.K) (ψ e.K) + ∑ a, dist (A (e.g a)) (B (e.g a)) := (dist_relImage ..).trans (by simp)

@[fun_prop] theorem continuous_eval [Ranked L'] (φ : PHom C L') : Continuous (e.eval φ) := by unfold eval; fun_prop

end Expr

namespace Class
variable {A : ∀ g, L.Sub (σ g)} {X : L.Sub κ}

theorem adjoin_iff_expr : C.adjoin A X ↔ ∃ e : Expr C σ κ, e.eval (.id C) A = X := by
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => h ▸ relImage _ (C.le_adjoin A e.const) (Class.sigma _ fun _ => C.adjoin_self A _)⟩
  apply adjoin_induction (p := fun {ι} _ X => ∃ e : Expr C σ ι, e.eval (.id C) A = X) h
  · exact fun X h => (Expr.exists_const σ h).imp fun _ h => by exact h _ _
  · exact fun g => (Expr.exists_gen C σ g).imp fun _ h => by exact h _ _
  · rintro _ _ _ _ - - ⟨e, rfl⟩ ⟨e', rfl⟩; exact (e.exists_inf e').imp fun _ h => by exact h _ _
  · rintro _ _ _ _ f _ - ⟨e, rfl⟩; exact (e.exists_map f).imp fun _ h => by exact h _ _
  · rintro _ _ _ _ f _ - ⟨e, rfl⟩; exact (e.exists_comap f).imp fun _ h => by exact h _ _

theorem _root_.GaussianFoundations.exists_sigma_eq_pi (α ι : Type) [Finite α] [Finite ι] : ∃ (n : ℕ) (k : Fin n → α) (e : Fin n × ι ≃ Σ _ : α, ι),
    ∀ {L : Lin} (X : α → L.Sub ι), Lin.Sub.sigma X = (Lin.Sub.pi fun i => X (k i)).reindex e := by
  obtain ⟨n, ⟨k⟩⟩ := Finite.exists_equiv_fin α
  exact ⟨n, k.symm, (k.symm.prodCongr (.refl ι)).trans (Equiv.sigmaEquivProd α ι).symm, fun X => by ext; simpa using k.symm.surjective.forall⟩

theorem adjoin_iff_pi {A : G → L.Sub ι} :
    C.adjoin A X ↔ ∃ (n : ℕ) (g : Fin n → G) (K : L.Sub (Fin n × ι ⊕ κ)), C K ∧ K.relImage (.pi fun k => A (g k)) = X := by
  refine ⟨fun h => ?_, fun ⟨n, g, K, c, h⟩ => h ▸ relImage _ (C.le_adjoin A c) (Class.pi _ fun _ => C.adjoin_self A _)⟩
  obtain ⟨e, rfl⟩ := adjoin_iff_expr.1 h
  obtain ⟨n, k, r, h⟩ := exists_sigma_eq_pi e.α ι
  exact ⟨n, fun i => e.g (k i), e.K.relComp (.relOfMat (.pull r.symm)), C.relComp e.const C.relOfMat, by simp [Expr.eval, h, reindex_eq_map]⟩

end Class
end GaussianFoundations
