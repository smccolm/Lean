-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.Conditioning
import GaussianModel.Foundations.ChargedBits.ExtremalAction

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Filter Topology
variable {Γ : Rules} {ω : IndexedApproximation Γ} {ι α : Type} [Finite ι] [Finite α] {n m : ℕ}

/-- Construction for preserved subspaces used in `TestsBoundedBy.incl_restrictEmb`. -/
def restrictEmb {L : Lin} [Ranked L] (C : Class L) (π : Emb L L) (h : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, C X → C (π X)) : Emb C.lin C.lin :=
  ⟨.mk' (fun X => C.toLin _ (h (C.incl_mem X))) (fun _ _ => C.incl_eq_iff.1 (by simp)) (fun _ _ => C.incl_eq_iff.1 (by simp))
    fun _ _ => C.incl_eq_iff.1 (by simp), fun X => π.rk_eq (C.incl X)⟩

@[simp] theorem incl_restrictEmb {L : Lin} [Ranked L] (C : Class L) (π h) (X : C.lin.Sub ι) : C.incl (restrictEmb C π @h X) = π (C.incl X) := rfl

namespace IndexedApproximation

/-- Conditions for preserved subspaces with fields `opt`, `dense`. See `TestsBoundedBy.IndexedApproximation.exists_kept`. -/
structure Final (ω : IndexedApproximation Γ) : Prop where
  opt : Optimal sharp score ω
  dense (n : ℕ) : DenseRange (ω.val (n := n))

section
variable [Exact ω.L] (opt : Optimal sharp score ω)
include opt

theorem map_val_mem_closure (S : Term Γ m) (p : Mat (Fin m) (Fin n)) :
    (ω.val S).map p ∈ closure (ω.val '' {s | ∃ r : Name Γ, (⟨n, s⟩ : Σ n, Term Γ n) = ⟨_, r.term⟩}) := by
  refine Metric.mem_closure_iff.2 fun ε q => ?_
  obtain ⟨a, l⟩ := exists_nat_gt ((n ^ 2 - dg (fun _ => 0) ((ω.val S).map p)) / ε)
  let r : Name Γ := ⟨n, fun _ => 0, fun _ => m, fun _ => S, fun _ => p, a, -a, 1, one_pos⟩
  have h := degreeRankFunctional_le_of_optimal r opt (Bd.map (f := p) (ω.bd_val S))
  rw [degreeRankFunctional_eq, degreeRankFunctional_eq] at h
  have b := Exact.err (ω.bd_X r)
  refine ⟨_, ⟨r.term, ⟨r, rfl⟩, rfl⟩, ?_⟩
  change dist _ (ω.X r : ω.L.Sub (Fin n)) < ε
  generalize ω.X r = X at h b ⊢
  change ω.L.Sub (Fin n) at X
  have s : rk X ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr; simp; simpa using rk_le_card X
  refine lt_of_mul_lt_mul_left ?_ a.cast_nonneg
  rw [div_lt_iff₀ q] at l
  simp only [tilt, Tilt.val, r, Fintype.sum_bool, inf_idem, NNReal.coe_natCast, rk_inf_eq_dist X] at h b
  rw [dist_comm]; linarith [sq_nonneg (rk ((ω.val S).map p))]

theorem map_kept (S : Term Γ m) (p : Mat (Fin m) (Fin n)) : (ω.val S).map p ∈ closure (Set.range ω.val) :=
  closure_mono (Set.image_subset_range ..) (map_val_mem_closure opt S p)

/-- Construction for preserved subspaces in terms of `TestsBoundedBy.Rules`, `TestsBoundedBy.IndexedApproximation`. -/
def Kept : Class ω.L :=
  have inf {n} {X Y : ω.L.Sub (Fin n)} (h : X ∈ closure (Set.range ω.val)) (h' : Y ∈ closure (Set.range ω.val)) :
      X ⊓ Y ∈ closure (Set.range ω.val) :=
    map_mem_closure₂ continuous_inf h h' (by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨.inf s t, rfl⟩)
  { Mem {ι} _ X := ∀ n (f : Mat (Fin n) ι), X.comap f ∈ closure (Set.range ω.val)
    top n _ := subset_closure ⟨.comap (0 : Mat _ (Fin n)) .bot, by simp [val]⟩
    inf h h' n f := inf (h n f) (h' n f)
    comap h n f := by rw [Lin.Sub.comap_comap]; exact h _ _
    map {ι κ _ _ g X} h n f := by
      obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (ι ⊕ Fin n)
      let a : Mat (Fin m) ι := .pull (e ∘ .inl)
      let b : Mat (Fin m) (Fin n) := .pull (e ∘ .inr)
      have k (h : Mat (Fin m) κ) : ker h ∈ Set.range ω.val := ⟨.comap ((Mat.pull (Finite.equivFin κ).symm).comp h) .bot,
        (Lin.Sub.comap_comap ..).symm.trans (congrArg _ (reindex_bot _))⟩
      rw [← closure_closure]
      convert map_mem_closure (Lin.Sub.continuous_map b) (inf (h m a) (subset_closure (k (g.comp a - f.comp b))))
        (Set.forall_mem_range.2 fun S => map_kept opt S b)
      ext y; simp [a, b, sub_eq_zero]
      exact ⟨fun ⟨x, h⟩ => ⟨Sum.elim x y ∘ e.symm, by simpa using h⟩, by rintro ⟨x, h, rfl⟩; exact ⟨_, h⟩⟩ }

theorem exists_kept : ∃ B : IndexedApproximation Γ, Exact B.L ∧ B.Final ∧ ∑' k, B.fine k = ∑' k, ω.fine k := by
  have cl : (Kept opt).Closed := fun ι _ => by
    simp only [Kept, Set.ofPred_forall]; exact isClosed_iInter fun _ => isClosed_iInter fun f => isClosed_closure.preimage (continuous_comap f)
  have v {n} (s : Term Γ n) : Kept opt (ω.val s) := fun _ f => subset_closure ⟨.comap f s, rfl⟩
  have p g {ι : Type} [Finite ι] {X : ω.L.Sub ι} (h : Kept opt X) : Kept opt (perm g X) := fun n f =>
    (perm g).map_comap f X ▸ map_mem_closure (perm g).continuous (h n f) (Set.forall_mem_range.2 fun s => ⟨.perm g s, rfl⟩)
  have g a : Kept opt (ω.graph a) := by
    convert (Kept opt).comap (f := .pull ![(.inl () : Unit ⊕ Unit), .inr ()]) (v (.graph a)); ext; simp [val, ω.rep.isGraph a _]
  have k {n} {X : ω.L.Sub (Fin n)} (h : Kept opt X) := h n 1
  generalize Kept opt = C at cl v p g k
  let _ : Sited C.lin := ⟨fun g => restrictEmb C (perm g) (p g), fun _ => C.incl_eq_iff.1 (perm_one _), fun g h _ => C.incl_eq_iff.1 (perm_mul g h _),
    fun X => (Sited.exists_fixed (C.incl X)).imp fun _ h => ⟨h.1, fun g f => C.incl_eq_iff.1 (h.2 g f)⟩⟩
  let _ : Deg Γ.𝒟 C.lin := .comap C.emb
  have : Symmetric C.lin := ⟨fun g _ h => bd_perm (L := ω.L) g h, fun g D _ h => degreePerm (L := ω.L) g D h⟩
  have o {ι : Type} [Finite ι] {S} {X : C.lin.Sub ι} (h : On S (C.incl X)) : On S X :=
    h.imp fun _ h => ⟨h.1, h.2.1, fun g f => C.incl_eq_iff.1 (h.2.2 g f)⟩
  let B : IndexedApproximation Γ :=
    { L := C.lin
      graph a := C.toLin _ (g a)
      rep := ω.rep
      bd_graph := ω.bd_graph
      on_graph h := o (ω.on_graph h)
      far X _ _ h := (ω.far (C.incl X) h).imp fun _ h => ⟨h.1, fun g d => (sends_emb C.emb).1 (h.2 g d)⟩
      swaps s t X := (sends_emb C.emb).1 (ω.swaps s t (C.incl X))
      good := ⟨ω.good.mor, ω.good.summable⟩
      X r := C.toLin _ (v r.term)
      bd_X := ω.bd_X
      on_X r := o (ω.on_X r) }
  have e {n} (s : Term Γ n) : C.incl (B.val s) = ω.val s := by
    induction s with
    | inf _ _ a b => exact congr($a ⊓ $b)
    | comap f _ a => exact congr(Lin.Sub.comap f $a)
    | perm g _ a => exact congr(perm g $a)
    | _ => rfl
  have s : ∀ i, score i B = score i ω := by rintro (_ | r); rfl; simp only [score, degreeRankFunctional, ← e]; rfl
  refine ⟨B, @Exact.mk _ _ _ _ (C.complete_lin cl) (Exact.err (L := ω.L)) fun c => (Exact.closed c).preimage C.emb.continuous,
    ⟨by simpa only [Optimal, lexNearMaxFilter, s] using opt, fun n => Metric.denseRange_iff.2 fun X ε p => ?_⟩, rfl⟩
  simpa only [← e, Lin.Sub.comap_one, Class.dist_incl] using Metric.mem_closure_range_iff.1 (k (C.incl_mem X)) ε p

end

namespace Final
variable (h : ω.Final)
include h

theorem dense_reindex (e : Fin n ≃ ι) : DenseRange fun s => (ω.val s).reindex e :=
  (reindexIso e).surjective.denseRange.comp (h.dense n) (continuous_reindex e)

theorem dense_class (C : Class ω.L) (v : ∀ {n} (s : Term Γ n), C (ω.val s)) : Dense {X : ω.L.Sub ι | C X} :=
  Dense.mono (Set.range_subset_iff.2 fun s => C.reindex (v s)) (h.dense_reindex (Finite.equivFin ι).symm)

theorem cov_eq_zero [Exact ω.L] (X : ω.L.Sub ι) (Z : ω.L.Sub α) : cov X Z = 0 := by
  have a r : cov (ω.X r) Z = 0 :=
    (h.dense_class _ (harmless_val h.opt)).induction (P := (cov (ω.X r) · = 0)) (fun _ m => m r) (isClosed_eq (continuous_cov _) continuous_const) Z
  have b {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) (X : ω.L.Sub ι) : cov Z X ≤ cov Z (X.reindex e) := by
    simpa [← reindex_eq_map, show Lin.Sub.comap (.pull e.symm) (⊥ : ω.L.Sub κ) = ⊥ from reindex_bot e.symm] using cov_fibre Z (.pull e.symm) X ⊥
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  rw [cov_comm]
  refine (h.dense_reindex e.symm).induction_on X (isClosed_eq (continuous_cov _) continuous_const) fun s => ?_
  refine (le_antisymm (by simpa using b e ((ω.val s).reindex e.symm)) (b _ (ω.val s))).trans ?_
  have k := map_val_mem_closure (n := n) h.opt s 1; rw [Lin.Sub.map_one] at k
  refine closure_minimal (t := {X | cov Z X = 0}) ?_ (isClosed_eq (continuous_cov _) continuous_const) k
  rintro _ ⟨s, ⟨r, e⟩, rfl⟩
  have e := congrArg (fun p : Σ n, Term Γ n => cov Z (ω.val p.2)) e
  dsimp only at e
  rw [show ω.val r.term = ω.X r from rfl, cov_comm Z (ω.X r), a] at e; exact e

end Final
end IndexedApproximation
end GaussianFoundations.TestsBoundedBy
