import GaussianModel.Foundations.Limit.DirectLimitSites
import GaussianModel.Foundations.Limit.Swaps

noncomputable section
namespace GaussianFoundations.Limit
open Lin.Sub Equiv
variable {L K : Lin} {ι κ : Type} [Finite ι] [Finite κ] {G : L.Sub (Unit ⊕ Unit)} {X Y : L.Sub ι} {B T : L.Sub Unit}

theorem Carries.hom (h : Carries G X Y) (φ : Hom L K) : Carries (φ G) (φ X) (φ Y) :=
  ⟨by simpa using congrArg (φ ·) h.source, by simpa using congrArg (φ ·) h.target, by simpa using congrArg (φ ·) h.functional,
    by simpa using congrArg (φ ·) h.injective, by simpa [each] using congrArg (φ ·) h.takes⟩

theorem Induces.carries [Ranked L] [Ranked K] {P : Class L} {π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι} (h : Induces P B T π)
    (c : Carries G (X.prod (B.prod T)) (Y.prod (B.prod T))) (g : P G) (x : P X) (y : P Y) (l : B.pow ι ≤ X) (l' : B.pow ι ≤ Y) :
    Carries (π G) (π X) (π Y) := by
  obtain ⟨θ, m, e⟩ := carries_iff.1 c
  have eX a : a ∈ X ↔ (fun i => θ (a i)) ∈ Y := by simpa using e (Sum.elim a 0)
  have eB a : (fun _ => θ a) ∈ B ↔ (fun _ => a) ∈ B := by simpa using (e (Sum.elim 0 (Sum.elim (fun _ => a) 0))).symm
  have eT a : (fun _ => θ a) ∈ T ↔ (fun _ => a) ∈ T := by simpa using (e (Sum.elim 0 (Sum.elim 0 fun _ => a))).symm
  have b := h.bot; have t := h.top
  have onto (f : Mat _ Unit) (l : T ≤ (G ⊓ T.pow _).map f) : (π G).map f = ⊤ := by
    rw [← h.inf_top g, ← h.map f (by in_class) inf_le_right, h.eq_top (by in_class) (by simpa)]
  have inj (f : Mat _ Unit) (l : G ⊓ B.comap f ≤ B.pow _) : π G ⊓ ker f = ⊥ := by
    rw [ker, ← h.eq_bot b (by simp), ← h.fibre f g b (by simp), h.eq_bot (by in_class) l]
  refine ⟨onto _ fun a k => ⟨Sum.elim a (θ ∘ a), ?_, by simp⟩, onto _ fun a k => ⟨Sum.elim (θ.symm ∘ a) a, ?_, by simp⟩, inj _ fun a => ?_, inj _ fun a => ?_, ?_⟩
  · simpa [m, eT, Unique.forall_iff] using k
  · simpa [m, ← eT (θ.symm _), Unique.forall_iff] using k
  · exact fun ⟨p, q⟩ => mem_pow.2 fun | .inl () => by simpa using q | .inr () => by simpa [(m _).1 p, eB] using q
  · exact fun ⟨p, q⟩ => mem_pow.2 fun | .inr () => by simpa using q | .inl () => by rw [← eB, ← (m _).1 p]; simpa using q
  have : each ι (π G) = π (each ι (B.pow _ ⊔ G)) := by
    rw [each, each, h.inter (fun _ => by in_class) fun _ => (pow_le_comap ..).trans (comap_mono _ le_sup_left)]
    simp only [h.comap _ (P.sup (P.pow b) g) le_sup_left, h.bot_sup g]
  have p : P (each ι (B.pow _ ⊔ G)) := by unfold each; in_class
  rw [this, ← h.fibre _ p x l, ← h.fibre _ p y l']
  refine congrArg π (Lin.Sub.ext fun a => and_congr_right fun (k : a ∈ each ..) => ?_)
  have : (fun i => a (.inr i)) - (fun i => θ (a (.inl i))) ∈ Y := l' <| mem_pow.2 fun i => by
    obtain ⟨u, p, q⟩ := mem_sup_iff_sub.1 (mem_comap.1 (mem_inter.1 k i))
    convert sub_mem (mem_pow.1 p (.inr ())) ((eB _).2 (mem_pow.1 p (.inl ()))) using 1
    ext; simpa [m, sub_eq_sub_iff_sub_eq_sub (b := u _)] using q
  change a ∈ X.comap _ ↔ a ∈ Y.comap _
  simp only [mem_comap, Mat.pull_app, eX]
  exact ⟨fun k => by simpa using add_mem this k, fun k => by simpa using sub_mem k this⟩

private theorem exists_finitary (g : Perm Site) (F : Finset Site) :
    ∃ (k : Perm Site) (G : Finset Site), F ⊆ G ∧ G.image k = G ∧ ∀ s, s ∈ F ∨ g s = s → k s = g s := by
  suffices ∃ (k : Perm Site) (G : Finset Site), F ⊆ G ∧ (∀ s ∉ G, k s = s) ∧ ∀ s, s ∈ F ∨ g s = s → k s = g s from
    this.imp fun k => .imp fun G h => ⟨h.1, by simpa [Finset.map_eq_image] using Finset.map_perm (σ := k) (s := G) fun s => not_imp_comm.1 (h.2.1 s), h.2.2⟩
  induction F using Finset.induction with
  | empty => exact ⟨1, ∅, by simp +contextual⟩
  | insert a F _ ih =>
    obtain ⟨k, G, l, p, q⟩ := ih
    have := k.injective; have := g.injective
    exact ⟨swap (k a) (g a) * k, {a, k a, g a} ∪ G, by grind, by simp only [Perm.mul_apply]; grind, by simp only [Perm.mul_apply]; grind⟩

theorem Constant.exactSwaps [World L] (E : Constant L) (sw : (Neutral : Class L).ExactSwaps) : (Neutral : Class E.Direct).ExactSwaps := by
  intro g R r f ι _ Y
  obtain ⟨F₀, X, h⟩ := E.exists_at Y
  obtain ⟨g', F, l, i, e⟩ := exists_finitary g F₀
  obtain ⟨k, q⟩ : ∃ k : Perm Site, ∀ s o, k (cell (s, o)) = cell (if o = none then g s else g' s, o) :=
    ⟨cell.permCongr (prodCongrLeft fun o => if o = none then g else g'), fun s o => by cases o <;> simp⟩
  have kB : perm k (E.lo F) = E.lo F := by rw [perm_eq_along, E.along_lo (σ := g') (by simp [q]), i]
  have kT : perm k (E.hi F) = E.hi F := by rw [perm_eq_along, E.along_hi (σ := g') (by simp [q]), i]
  have x := h.up l
  have y := (h.perm g).up (G := F) (Finset.image_subset_iff.2 fun s m => e s (.inl m) ▸ i ▸ Finset.mem_image_of_mem _ (l m))
  rw [along_eq (g := k) h.mem (cell.surjective.forall.2 fun ⟨s, o⟩ => by cases o <;> simp +contextual [q, e])] at y
  have w := (On _).prod (E.induces F).bot (E.induces F).top
  obtain ⟨A, m, a, o⟩ := On.exists_countable ((On _).prod ((On _).prod x.mem w) ((On _).prod y.mem w))
  obtain ⟨G, n, p, c⟩ := sw k (A ∩ owner ⁻¹' R) (a.mono (by simp))
    (cell.surjective.forall.2 fun ⟨s, o⟩ m => by have := f s (by simpa using m.2); simp [q, e s (.inr this), this])
    ((ind (E.lo F) (E.hi F) X).prod ((E.lo F).prod (E.hi F)))
  obtain ⟨C, u, v, p⟩ := On.exists_countable p
  obtain ⟨U, -, j, d⟩ := exists_infinite (r.union (a.preimage plain.injective))
  obtain ⟨t, s, z⟩ := exists_into (F := dom F ∩ owner ⁻¹' Rᶜ) a v ((j.image plain.injective.injOn).mono <| Set.image_subset_iff.2 fun s m => by
    simpa using Set.disjoint_left.1 d m)
  replace p := On.mono (T := dom F ∩ owner ⁻¹' Rᶜ) (On.image p t) (z.trans (Set.union_subset (fun s k => ⟨m k.2, fun n => u k.1 ⟨k.2, n⟩⟩) le_rfl))
  have p' := On.mono p Set.inter_subset_left
  replace s := On.fixed o s; rw [Lax.map_prod, Lin.Sub.prod_inj] at s
  rw [show perm k _ = (ind (E.lo F) (E.hi F) (perm k X)).prod ((E.lo F).prod (E.hi F)) from ?_] at c
  swap; simp [ind, kB, kT]
  replace c := c.hom (perm t).toHom; rw [s.1, s.2] at c
  replace c := (E.induces F).carries c p' x.mem y.mem le_ind le_ind; rw [x.eq, y.eq] at c
  exact ⟨_, (E.at_ind p').neutral (mem_ind (E.neutral_lo F) (E.neutral_hi F) (by simpa)), E.on_π p' (On.mono p Set.inter_subset_right), c⟩

end GaussianFoundations.Limit
