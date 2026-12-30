-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Defs
import GaussianModel.Foundations.Sheaves.Supports
import GaussianModel.Foundations.Classes.Extension
import GaussianModel.Foundations.Ultralimits.SiteAction

noncomputable section
namespace GaussianFoundations.Places.Thin
open Lin.Sub Sheaf Filter Topology Equiv
variable {L K : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

theorem map_comap_eq (f : Mat ι κ) (g : Mat ι μ) (A : K.Sub μ) :
    (A.comap g).map f = (((⊤ : K.Sub ι).prod A).map (.pair (f.comp .fst) (g.comp .fst - .snd))).comap .inl := by
  ext y
  refine ⟨fun ⟨x, h, e⟩ => ⟨Sum.elim x (g.app x), by simpa using h, by simp [← e]⟩, fun ⟨z, h, e⟩ => ⟨fun i => z (.inl i), ?_⟩⟩
  simp_all [Sum.elim_eq_iff, sub_eq_zero]

variable [World L] [Sheaves L] [Ranked K]

/-- Structure for values with fields including `image`, `image_map`, `image_product`, `rk_move`. See `Places.Thin.Values.emb_ext`. -/
structure Values (L : Lin) [World L] [Sheaves L] (K : Lin) [Ranked K] where
  /-- Field of `Values` used by `Places.Thin.Values.made_image`, `Places.Thin.Values.emb_ext`. -/
  image : Lax (Core.lin L) K
  image_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : image (F.map f) = (image F).map f
  image_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : Sheaf.Apart F G → image (F ⊠ G) = (image F).tens (image G)
  rk_move {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) : rk (image (move g F)) = rk (image F)
  rk_sheaf {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → rk (image (sheaf X)) = rk X
  rk_tens {ι ι' κ κ' : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] {F : L.Sheaf (ι ⊕ ι')} {G : L.Sheaf (κ ⊕ κ')} : Sheaf.Apart F G →
    rk (((image F).comap .inl).tens ((image G).comap .inl)) = rk ((image F).comap .inl) * rk ((image G).comap .inl)

namespace Values
variable (V : Values L K) {P : Class (Core.lin L)} {X : K.Sub ι}

theorem exists_val [Complete K] : ∃ v : Spec L K, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → v X = V.image (sheaf X) := by
  have (ι : Type) [Finite ι] : ∃ v : L.Sub ι → K.Sub ι, Continuous v ∧ ∀ X, Bdl X → v X = V.image (sheaf X) := by
    have l {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) : exc (V.image (sheaf X)) (V.image (sheaf Y)) ≤ exc X Y := by
      have s := Bdl.sup x y
      rw [exc, exc, ← V.rk_sheaf y, ← V.rk_sheaf s]; gcongr
      exact sup_le (V.image.mono (sheaf_mono s le_sup_left)) (V.image.mono (sheaf_mono s le_sup_right))
    have u : UniformContinuous fun X : {X : L.Sub ι | Bdl X} => V.image (sheaf X.1) :=
      (LipschitzWith.mk_one fun X Y => add_le_add (l X.2 Y.2) (l Y.2 X.2)).uniformContinuous
    exact ⟨_, (Degrees.dense.uniformContinuous_extend u).continuous, fun X h => Degrees.dense.extend_of_ind u ⟨X, h⟩⟩
  choose v c e using this
  refine ⟨⟨⟨v _, by simp [e], by simp [e], fun {ι κ _ _ f X Y} l => ?_⟩, fun {ι _} X => ?_⟩, e _ _⟩
  · rw [← inf_eq_left.2 l]
    have := c ι; have := c κ
    refine (Degrees.dense.prod Degrees.dense).induction (P := fun p => v ι (p.1 ⊓ comap f p.2) ≤ (v κ p.2).comap f) (fun p ⟨x, y⟩ => ?_)
      (isClosed_le (by fun_prop) (by fun_prop)) (X, Y)
    rw [e _ _ y, e _ _ (Bdl.inf x (Bdl.comap y))]
    exact V.image.le_comap (sheaf_comap f y ▸ sheaf_mono (Bdl.comap y) inf_le_right)
  · have := c ι
    exact Degrees.dense.induction (P := fun X => rk (v ι X) = rk X) (fun X h => by rw [e _ _ h, V.rk_sheaf h])
      (isClosed_eq (by fun_prop) (by fun_prop)) X

theorem exists_form (f : Mat ι κ) (f' : Mat ι μ) {F : L.Sheaf μ} (h : P F) : ∃ G : L.Sheaf (κ ⊕ μ), P G ∧
    ∀ g, (V.image (move g G)).comap .inl = ((V.image (move g F)).comap f').map f :=
  ⟨((⊤ : L.Sheaf ι).prod F).map (.pair (f.comp .fst) (f'.comp .fst - .snd)), by in_class, fun g => by
    rw [map_comap_eq, Hom.map_map, V.image_map]; simp only [Lax.map_prod, Lax.map_top]⟩

variable (P) in
/-- Construction for values used in `Places.Thin.Values.made`. -/
def matching (g : Perm Site) : Matching K K :=
  let Rel {ι : Type} [Finite ι] (X X' : K.Sub ι) := ∃ (κ : Type) (_ : Finite κ) (F : L.Sheaf (ι ⊕ κ)),
    P F ∧ (V.image F).comap .inl = X ∧ (V.image (move g F)).comap .inl = X'
  have rel {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (f : Mat ι κ) (f' : Mat ι μ) {F} (h : P F) :
      Rel (((V.image F).comap f').map f) (((V.image (move g F)).comap f').map f) :=
    let ⟨G, p, e⟩ := V.exists_form f f' h; ⟨_, ‹_›, G, p, by simpa using e 1, e g⟩
  { Rel
    top := fun {ι _} => by simpa using rel (1 : Mat ι ι) (1 : Mat ι ι) P.top
    inf := by
      rintro ι _ _ _ _ _ ⟨_, _, F, p, rfl, rfl⟩ ⟨_, _, G, q, rfl, rfl⟩
      convert rel (1 : Mat ι ι) (.pair .inl .inl) (P.prod p q) using 1 <;> rw [Lin.Sub.map_one] <;> ext <;> simp
    map := by rintro _ _ _ _ f _ _ ⟨_, _, F, p, rfl, rfl⟩; exact rel f _ p
    comap := by rintro ι _ _ _ f _ _ ⟨_, _, F, p, rfl, rfl⟩; simpa [Lin.Sub.comap_comap] using rel (1 : Mat ι ι) (Mat.inl.comp f) p
    rk_eq := by
      rintro _ _ _ _ ⟨_, _, F, -, rfl, rfl⟩
      have := V.rk_move g (F.map .snd)
      simp only [Hom.map_map, V.image_map] at this
      linarith [rk_map_snd_add (V.image F), rk_map_snd_add (V.image (move g F)), V.rk_move g F] }

variable (P) in
/-- `(V.matching P 1).dom.closure`, as used in `Places.Thin.Values.made_image`, `Places.Thin.Values.made_induction`. -/
def made : Class K := (V.matching P 1).dom.closure

theorem made_image {F : L.Sheaf ι} (h : P F) : V.made P (V.image F) :=
  let ⟨G, p, e⟩ := V.exists_form (1 : Mat ι ι) 1 h; Class.le_closure _ ⟨_, _, ‹_›, G, p, by simpa using e 1, rfl⟩

@[elab_as_elim] theorem made_induction {V : Values L K} {p : K.Sub ι → Prop} (h : V.made P X) (c : IsClosed {X | p X})
    (e : ∀ (κ : Type) [Finite κ] (F : L.Sheaf (ι ⊕ κ)), P F → p ((V.image F).comap .inl)) : p X :=
  Class.closure_induction h c fun _ ⟨_, _, _, F, m, q, _⟩ => q ▸ e _ F m

/-- `∀ {ι : Type} [Finite ι] (X : K.Sub ι), V.made ⊤ X`, as used in `Places.Thin.Values.exists_generate`, `Places.Thin.Values.Generate.exists_emb`. -/
def Generate : Prop := ∀ {ι : Type} [Finite ι] (X : K.Sub ι), V.made ⊤ X

theorem exists_generate [Complete K] : ∃ (K' : Lin) (_ : Ranked K') (_ : Complete K') (V' : Values L K'), V'.Generate ∧
    ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), rk (V'.image F) = rk (V.image F) := by
  let C := V.made ⊤
  obtain ⟨φ, e⟩ : ∃ φ : ∀ {ι : Type} [Finite ι], L.Sheaf ι → C.lin.Sub ι, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), C.incl (φ F) = V.image F :=
    ⟨fun F => C.toLin (V.image F) (V.made_image (P := ⊤) trivial), fun _ => rfl⟩
  let V' : Values L C.lin :=
    { image := ⟨φ, C.incl_eq_iff.1 (by simp [e]), C.incl_eq_iff.1 (by simp [e]), fun l => C.incl_le_iff.1 (by simpa [e] using V.image.le_comap l)⟩
      image_map f F := C.incl_eq_iff.1 (by simp [e, V.image_map])
      image_product h := C.incl_eq_iff.1 (by simp [e, V.image_product h, tens])
      rk_move g F := by simp only [← C.rk_incl, e, V.rk_move]
      rk_sheaf h := by simp only [← C.rk_incl, e, V.rk_sheaf h]
      rk_tens h := by simpa only [← C.rk_incl, tens, Hom.map_inf, Lax.map_left, Lax.map_right, Hom.map_comap, e] using V.rk_tens h }
  refine ⟨_, _, C.complete_lin (Class.closed_closure _), V', fun X => ?_, fun F => by rw [← e, C.rk_incl]⟩
  refine Class.closure_iff.2 fun ε p => ?_
  obtain ⟨_, ⟨_, _, _, F, -, rfl, -⟩, d⟩ := Class.closure_iff.1 (C.incl_mem X) ε p
  exact ⟨_, ⟨_, _, ‹_›, F, trivial, rfl, rfl⟩, by rwa [← e, ← Hom.map_comap, C.dist_incl] at d⟩

variable {V}

theorem exists_support (h : V.made ⊤ X) : ∃ S : Set Site, S.Countable ∧ V.made (Lies S) X := by
  obtain ⟨Y, m, t⟩ := Class.closure_iff_seq.1 h
  have (n : ℕ) : ∀ᶠ S in Site.large, (V.matching (Lies S) 1).dom (Y n) :=
    let ⟨_, _, _, F, _, e⟩ := m n; (eventually_lies F).mono fun S l => ⟨_, _, ‹_›, F, l, e⟩
  exact Site.exists_large ((eventually_countable_forall.2 this).mono fun S m => Class.closure_iff_seq.2 ⟨Y, m, t⟩)

theorem emb_ext (h : V.made P X) (φ ψ : Emb K K) (e : ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), P F → φ (V.image F) = ψ (V.image F)) : φ X = ψ X :=
  made_induction h (isClosed_eq φ.continuous ψ.continuous) fun _ _ F p => by simp [e F p]

variable [Complete K]

theorem Generate.exists_emb (h : V.Generate) (g : Perm Site) :
    ∃ φ : Emb K K, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), φ (V.image F) = V.image (move g F) := by
  obtain ⟨φ, e⟩ := (V.matching ⊤ g).exists_pEmb (P := (V.matching ⊤ 1).dom) fun _ _ _ ⟨_, _, _, F, p, e, _⟩ => ⟨_, _, ‹_›, F, p, e, rfl⟩
  refine ⟨φ.closure.compEmb (.id K) fun _ _ X => h X, fun {ι} _ F => ?_⟩
  obtain ⟨G, p, q⟩ := V.exists_form (P := ⊤) (1 : Mat ι ι) 1 (F := F) trivial
  have q' : (V.image G).comap .inl = V.image F := by simpa using q 1
  exact (φ.closure_apply ⟨_, _, ‹_›, G, p, q', rfl⟩).trans (e ⟨_, ‹_›, G, p, q', by simpa using q g⟩)

theorem Generate.exists_fibre (h : V.Generate) :
    ∃ Φ : Fibre L, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), letI := Φ.tensor; rk (Φ.image F) = rk (V.image F) := by
  choose φ e using Generate.exists_emb @h
  obtain ⟨v, b⟩ := V.exists_val
  let _ : Sited K :=
    { perm := φ
      perm_one X := emb_ext (h X) _ (.id K) (by simp [e])
      perm_mul g k X := emb_ext (h X) _ ((φ g).comp (φ k)) (by simp [e, move_mul])
      exists_fixed X := (exists_support (h X)).imp fun S m => ⟨m.1, fun g f => emb_ext m.2 _ (.id K) fun F l => by simp [e, Lies.fixed l f]⟩ }
  let _ : Tensor K := .ofRepresentatives (fun S X => V.made (Lies S) X) (fun X => exists_support (h X))
    (fun g m => made_induction m ((Class.closed_closure _ _).preimage (φ g).continuous) fun _ _ F l => by
      rw [Hom.map_comap]; exact Class.comap _ (e g F ▸ V.made_image (Lies.image l g)))
    fun _ _ d x y => made_induction x (isClosed_eq (by fun_prop) (by fun_prop)) fun _ _ F l =>
      made_induction y (isClosed_eq (by fun_prop) (by fun_prop)) fun _ _ G l' => V.rk_tens (Lies.apart l l' d)
  refine ⟨⟨K, v, V.image, fun g => ?_, fun g F => (e g F).symm, fun x => (b x).symm, V.image_map, V.image_product⟩, fun _ => rfl⟩
  refine Degrees.dense.induction (fun X x => ?_) (isClosed_eq (by fun_prop) (by fun_prop))
  rw [b x, b (Invariant.bdl_perm g x), ← move_sheaf]; exact (e ..).symm

variable (V) in
theorem exists_fibre : ∃ Φ : Fibre L, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), letI := Φ.tensor; rk (Φ.image F) = rk (V.image F) :=
  let ⟨_, _, _, _, h, e⟩ := V.exists_generate
  let ⟨Φ, e'⟩ := Generate.exists_fibre @h
  ⟨Φ, fun F => (e' F).trans (e F)⟩

end Values
end GaussianFoundations.Places.Thin
