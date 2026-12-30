-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.GeneratedClasses
import GaussianModel.Foundations.Classes.DirectSums

noncomputable section
namespace GaussianFoundations.Class
open Lin.Sub
variable {L : Lin} {ι : Type} [Finite ι] {P Q C : Class L} {X : L.Sub ι} {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)] {A : ∀ g, L.Sub (σ g)}

@[simp] theorem reindex_iff (P : Class L) {κ : Type} [Finite κ] {e : ι ≃ κ} : P (X.reindex e) ↔ P X :=
  ⟨fun h => by simpa using P.reindex (e := e.symm) h, P.reindex⟩

/-- `Σ n, {X : L.Sub (Fin n) // P X}`, as used in `Class.gen_members`, `Class.IsCountable.members`. -/
abbrev Members (P : Class L) : Type := Σ n, {X : L.Sub (Fin n) // P X}

theorem gen_members (P : Class L) : (gen fun X : P.Members => X.2.1) = P :=
  (gen_le.2 fun X => X.2.2).antisymm fun ι _ X h =>
    (reindex_iff _).1 (gen_self (fun X : P.Members => X.2.1) ⟨_, X.reindex (Finite.equivFin ι), P.reindex h⟩)

/-- `∀ (ι : Type) [Finite ι], {X : L.Sub ι | P X}.Countable`, as used in `Class.isCountable_gen`, `Class.isCountable_bot`. -/
def IsCountable (P : Class L) : Prop := ∀ (ι : Type) [Finite ι], {X : L.Sub ι | P X}.Countable

theorem IsCountable.mono (c : Q.IsCountable) (l : P ≤ Q) : P.IsCountable := fun ι _ => (c ι).mono fun _ h => l h
theorem IsCountable.members (c : P.IsCountable) : Countable P.Members :=
  have : ∀ n, Countable {X : L.Sub (Fin n) // P X} := fun n => (c (Fin n)).to_subtype
  inferInstance

private def stage (A : ∀ g, L.Sub (σ g)) : ℕ → ∀ (ι : Type) [Finite ι], Set (L.Sub ι)
  | 0, ι, _ => insert ⊤ (⋃ g, .range fun f : Mat ι (σ g) => (A g).comap f)
  | n + 1, ι, _ => .image2 (· ⊓ ·) (stage A n ι) (stage A n ι) ∪ ⋃ m,
    .image2 Lin.Sub.map .univ (stage A n (Fin m)) ∪ .image2 Lin.Sub.comap .univ (stage A n (Fin m))

theorem isCountable_gen [Countable G] (A : ∀ g, L.Sub (σ g)) : (gen A).IsCountable := by
  have c n : ∀ (ι : Type) [Finite ι], (stage A n ι).Countable := by
    induction n with
    | zero => exact fun ι _ => (Set.countable_iUnion fun _ => Set.countable_range _).insert _
    | succ n h => exact fun ι _ => ((h ι).image2 (h ι) _).union <| Set.countable_iUnion fun _ =>
        (Set.countable_univ.image2 (h _) _).union (Set.countable_univ.image2 (h _) _)
  have m (ι : Type) [Finite ι] : Monotone (stage A · ι) := monotone_nat_of_le_succ fun n X h => .inl ⟨X, h, X, h, inf_idem X⟩
  refine fun ι _ => (Set.countable_iUnion (c · ι)).mono fun X h => Set.mem_iUnion.2 ?_
  rw [← reindex_refl X]
  refine gen_induction (p := fun {ι} _ X => ∀ (κ : Type) [Finite κ] (e : ι ≃ κ), ∃ n, X.reindex e ∈ stage A n κ) h
    (fun _ _ _ => ⟨0, .inl rfl⟩) (fun g _ _ e => ⟨0, .inr (Set.mem_iUnion_of_mem g ⟨_, rfl⟩)⟩) ?_ ?_ ?_ ι _
  · intro _ _ X Y _ _ a b κ _ e
    obtain ⟨i, a⟩ := a κ e
    obtain ⟨j, b⟩ := b κ e
    exact ⟨max i j + 1, .inl ⟨_, m κ (le_max_left ..) a, _, m κ (le_max_right ..) b, rfl⟩⟩
  · intro ι _ _ _ f X _ a κ _ e
    obtain ⟨i, a⟩ := a _ (Finite.equivFin ι)
    refine ⟨i + 1, .inr (Set.mem_iUnion_of_mem _ (.inl ⟨((Mat.pull e.symm).comp f).comp (.pull (Finite.equivFin ι)), trivial, _, a, ?_⟩))⟩
    simp only [reindex_eq_map, map_map]; congr 1; ext; simp
  · intro _ ι _ _ f X _ a κ _ e
    obtain ⟨i, a⟩ := a _ (Finite.equivFin ι)
    refine ⟨i + 1, .inr (Set.mem_iUnion_of_mem _ (.inr ⟨((Mat.pull (Finite.equivFin ι).symm).comp f).comp (.pull e), trivial, _, a, ?_⟩))⟩
    ext; simp

theorem isCountable_iSup [Countable G] {P : G → Class L} (c : ∀ g, (P g).IsCountable) : (⨆ g, P g).IsCountable := by
  have := fun g => (c g).members
  refine (isCountable_gen fun X : Σ g, (P g).Members => X.2.2.1).mono (iSup_le fun g => (gen_members _).ge.trans (gen_le.2 fun X => ?_))
  exact gen_self (fun X : Σ g, (P g).Members => X.2.2.1) ⟨g, X⟩

theorem isCountable_bot : (⊥ : Class L).IsCountable := (isCountable_gen fun _ : Unit => (⊤ : L.Sub Unit)).mono bot_le
theorem IsCountable.sup (c : P.IsCountable) (c' : Q.IsCountable) : (P ⊔ Q).IsCountable :=
  sup_eq_iSup P Q ▸ isCountable_iSup (Bool.forall_bool.2 ⟨c', c⟩)
theorem IsCountable.adjoin [Countable G] (c : C.IsCountable) (A : ∀ g, L.Sub (σ g)) : (C.adjoin A).IsCountable := c.sup (isCountable_gen A)

theorem adjoin_isCountable (h : C.adjoin A X) : ∃ D ≤ C, D.IsCountable ∧ D.adjoin A X :=
  adjoin_induction (p := fun X => ∃ D ≤ C, D.IsCountable ∧ D.adjoin A X) h
    (fun X h => ⟨gen fun _ : Unit => X, gen_le.2 fun _ => h, isCountable_gen _, le_adjoin _ _ (gen_self (fun _ => X) ())⟩)
    (fun g => ⟨⊥, bot_le, isCountable_bot, adjoin_self _ A g⟩)
    (fun _ _ _ _ ⟨D, l, c, h⟩ ⟨E, l', c', h'⟩ =>
      ⟨D ⊔ E, sup_le l l', c.sup c', Class.inf _ (adjoin_mono le_sup_left h) (adjoin_mono le_sup_right h')⟩)
    (fun _ _ _ ⟨D, l, c, h⟩ => ⟨D, l, c, Class.map _ h⟩) fun _ _ _ ⟨D, l, c, h⟩ => ⟨D, l, c, Class.comap _ h⟩

variable [Ranked L]

theorem span_isCountable (h : C.span A X) : ∃ D ≤ C, D.IsCountable ∧ D.span A X := by
  obtain ⟨Y, h, t⟩ := closure_iff_seq.1 h
  choose D l c h using fun n => adjoin_isCountable (h n)
  exact ⟨⨆ n, D n, iSup_le l, isCountable_iSup c, closure_iff_seq.2 ⟨Y, fun n => adjoin_mono (le_iSup D n) (h n), t⟩⟩

theorem IsCountable.le_span (c : P.IsCountable) (h : P ≤ C.span A) : ∃ D ≤ C, D.IsCountable ∧ P ≤ D.span A := by
  have := c.members
  choose D l c h using fun X : P.Members => span_isCountable (h X.2.2)
  exact ⟨⨆ n, D n, iSup_le l, isCountable_iSup c, P.gen_members.ge.trans (gen_le.2 fun X => span_mono (le_iSup D X) (h X))⟩

theorem IsCountable.isSeparable (c : P.IsCountable) (ι : Type) [Finite ι] : TopologicalSpace.IsSeparable {X : L.Sub ι | P.closure X} :=
  (c ι).isSeparable.closure

theorem span_dense [TopologicalSpace G] {H : Type*} {e : H → G} {A : G → L.Sub ι} (d : DenseRange e) (c : Continuous A) :
    (C.span fun h => A (e h)) = C.span A :=
  (span_comp_le (A := A) e).antisymm <| span_le_span fun g =>
    d.induction_on (p := fun g => C.span (fun h => A (e h)) (A g)) g ((closed_span _ _ ι).preimage c) (C.span_self fun h => A (e h))

end GaussianFoundations.Class
