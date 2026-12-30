-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.Conditioning

noncomputable section
namespace GaussianFoundations.Limit
open Lin.Sub Equiv
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι} {A : Set Site} {g : Perm Site} {u v : Site ↪ Site} {F G : Finset Site}

private theorem exists_along (L : Lin) [World L] (u : Site ↪ Site) : ∃ φ : Emb L L, ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {A} {g : Perm Site},
    On A X → (∀ s ∈ A, g s = u s) → φ X = perm g X := by
  have ex {ι : Type} [Finite ι] (X Y : L.Sub ι) : ∃ (A : Set Site) (g : Perm Site), On A X ∧ On A Y ∧ ∀ s ∈ A, g s = u s := by
    obtain ⟨A, a, x, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
    exact ⟨A, (Site.exists_extend a u.injective.injOn).imp fun _ e => ⟨x, y, e⟩⟩
  have key (ι : Type) [Finite ι] (X : L.Sub ι) : ∃ Y, ∀ {A} {g : Perm Site}, On A X → (∀ s ∈ A, g s = u s) → Y = perm g X := by
    obtain ⟨_, g, x, -, e⟩ := ex X X
    exact ⟨perm g X, fun y f => On.congr (On.inter x y) (by grind)⟩
  choose φ e using key
  refine ⟨⟨.mk' (φ _) (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => ?_⟩, e _ _⟩
  · obtain ⟨A, g, x, y, k⟩ := ex X Y; rw [e _ _ x k, e _ _ y k, e _ _ ((On A).inf x y) k, Hom.map_inf]
  all_goals obtain ⟨A, g, x, -, k⟩ := ex X X
  · rw [e _ _ x k, e _ _ ((On A).map x) k, Hom.map_map]
  · rw [e _ _ x k, e _ _ ((On A).comap x) k, Hom.map_comap]
  · exact (congrArg rk (e _ _ x k)).trans (Emb.rk_eq ..)

/-- `(exists_along L u).choose`, as used in `Limit.along_eq`, `Limit.on_along`. -/
def along (u : Site ↪ Site) : Emb L L := (exists_along L u).choose

theorem along_eq (x : On A X) (e : ∀ s ∈ A, g s = u s) : along u X = perm g X := (exists_along L u).choose_spec x e
theorem perm_eq_along (g : Perm Site) (X : L.Sub ι) : perm g X = along g.toEmbedding X := (along_eq (on_univ X) fun _ _ => rfl).symm

theorem along_self (x : On A X) (e : ∀ s ∈ A, s = u s) : along u X = X := (along_eq (g := 1) x e).trans (perm_one X)

theorem exists_perm_eq (u : Site ↪ Site) (X : L.Sub ι) : ∃ g, along u X = perm g X :=
  let ⟨_, a, x⟩ := exists_on X; (Site.exists_extend a u.injective.injOn).imp fun _ => along_eq x

theorem on_along {S} (x : On S X) (m : ∀ s ∈ S, u s ∈ A) : On A (along u X) := by
  obtain ⟨T, l, t, x⟩ := On.exists_countable x
  obtain ⟨g, e⟩ := Site.exists_extend t u.injective.injOn
  exact along_eq x e ▸ On.mono (On.image x g) (by grind)

theorem along_along {w : Site ↪ Site} (x : On A X) (e : ∀ s ∈ A, u (v s) = w s) : along u (along v X) = along w X := by
  obtain ⟨T, l, t, x⟩ := On.exists_countable x
  obtain ⟨g, p⟩ := Site.exists_extend t v.injective.injOn
  obtain ⟨h, q⟩ := Site.exists_extend (t.image g) u.injective.injOn
  rw [along_eq x p, along_eq (On.image x g) q, ← perm_mul, along_eq x (g := h * g) fun s m => by rw [Perm.mul_apply, q _ ⟨s, m, rfl⟩, p s m, e s (l m)]]

@[simp] theorem bundle_along : Bdl (along u X) ↔ Bdl X := by obtain ⟨g, e⟩ := exists_perm_eq u X; simp [e]
@[simp] theorem neutral_along : Neutral (along u X) ↔ Neutral X := by obtain ⟨g, e⟩ := exists_perm_eq u X; simp [e]
theorem ht_along (b : Bdl X) : ht (along u X) = ht X := by obtain ⟨g, e⟩ := exists_perm_eq u X; rw [e, ht_perm g b]
@[simp] theorem vol_along (D) : vol D (along u X) = vol D X := by obtain ⟨g, e⟩ := exists_perm_eq u X; rw [e, vol_perm]

/-- Construction for blocks used in `Limit.cell_mem_dom`, `Limit.block_index_cell`. -/
def cell : Site × Option Site ≃ Site := (Cardinal.eq.1 (by simp)).some

/-- `(cell.symm x).1`, as used in `Limit.block_index_cell`, `Limit.Constant.on_π`. -/
def owner (x : Site) : Site := (cell.symm x).1
/-- Construction for blocks used in `Limit.on_plain`. -/
@[simps] def plain : Site ↪ Site := ⟨fun s => cell (s, none), fun _ _ => by simp⟩
/-- Construction for blocks used in `Limit.Constant.hi_singleton`, `Limit.Constant.lo_singleton`. -/
@[simps] def block (s : Site) : Site ↪ Site := ⟨fun t => cell (s, some t), fun _ _ => by simp⟩

/-- `{x | (cell.symm x).2 = none ∨ owner x ∈ F}`, as used in `Limit.on_dom`, `Limit.cell_mem_dom`. -/
def dom (F : Finset Site) : Set Site := {x | (cell.symm x).2 = none ∨ owner x ∈ F}

@[simp] theorem block_index_cell (p) : owner (cell p) = p.1 := by simp [owner]
@[simp] theorem cell_mem_dom {p} : cell p ∈ dom F ↔ p.2 = none ∨ p.1 ∈ F := by simp [dom]
theorem on_dom (x : On (dom F) X) (l : F ⊆ G) : On (dom G) X := On.mono x fun _ => .imp_right (@l _)
theorem uncountable_dom (F) : ¬(dom F).Countable := fun h => Set.not_countable_univ ((h.preimage plain.injective).mono fun _ => by simp)

variable (L) in
/-- Structure for blocks with fields `neutral_bot`, `neutral_top`. See `Limit.Constant.on_hi`. -/
structure Constant extends Subquot L Unit where
  neutral_bot : Neutral bot
  neutral_top : Neutral top

namespace Constant
variable (E : Constant L)

/-- Construction for blocks used in `Limit.Constant.on_hi`, `Limit.Constant.hi_empty`. -/
def hi (F : Finset Site) : L.Sub Unit := F.inf fun s => along (block s) E.top
/-- Construction for blocks used in `Limit.Constant.on_lo`, `Limit.Constant.lo_le`. -/
def lo (F : Finset Site) : L.Sub Unit := F.sup fun s => along (block s) E.bot ⊓ E.hi F
/-- `rk (E.hi F) - rk (E.lo F)`, as used in `Limit.Constant.mass_pos`, `Limit.Constant.mass_empty`. -/
def mass (F : Finset Site) : ℝ := rk (E.hi F) - rk (E.lo F)

theorem on_hi (m : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) : On A (E.hi F) := (On A).finsetInf fun s h => on_along (on_univ _) fun t _ => m s h t
theorem on_lo (m : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) : On A (E.lo F) :=
  (On A).finsetSup fun s h => (On A).inf (on_along (on_univ _) fun t _ => m s h t) (E.on_hi m)
theorem neutral_hi (F) : Neutral (E.hi F) := Neutral.finsetInf fun _ _ => neutral_along.2 E.neutral_top
theorem neutral_lo (F) : Neutral (E.lo F) := Neutral.finsetSup fun _ _ => Neutral.inf (neutral_along.2 E.neutral_bot) (E.neutral_hi F)
theorem lo_le (F) : E.lo F ≤ E.hi F := Finset.sup_le fun _ _ => inf_le_right
@[simp] theorem hi_empty : E.hi ∅ = ⊤ := rfl
@[simp] theorem lo_empty : E.lo ∅ = ⊥ := rfl
@[simp] theorem mass_empty : E.mass ∅ = 1 := by simp [mass]
@[simp] theorem hi_singleton (s) : E.hi {s} = along (block s) E.top := by simp [hi]
@[simp] theorem lo_singleton (s) : E.lo {s} = along (block s) E.bot := by simp [lo, E.lt.le]

theorem times (f : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) (g : ∀ s ∈ G, ∀ t, cell (s, some t) ∈ Aᶜ) :
    Times A (E.lo F) (E.hi F) (E.lo G) (E.hi G) (E.lo (F ∪ G)) (E.hi (F ∪ G)) := by
  have key {F G A} (f : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) (g : ∀ s ∈ G, ∀ t, cell (s, some t) ∈ (Aᶜ : Set Site)) :
      E.lo F ⊓ E.hi G = F.sup fun s => along (block s) E.bot ⊓ E.hi (F ∪ G) := by
    rw [lo, isProduct_inf.finsetSup fun s h => On.indep_compl ((On A).inf (on_along (on_univ _) fun t _ => f s h t) (E.on_hi f)) (E.on_hi g)]
    simp only [hi, Finset.inf_union, inf_assoc]
  refine ⟨E.on_lo f, E.on_hi f, E.on_lo g, E.on_hi g, E.neutral_lo _, E.neutral_hi _, E.neutral_lo _, E.neutral_hi _, E.lo_le _, E.lo_le _, ?_, Finset.inf_union⟩
  rw [key f g, inf_comm, key g (by simpa using f), Finset.union_comm G, sup_comm]; exact Finset.sup_union

theorem times_sdiff (l : F ⊆ G) : Times (dom F) (E.lo F) (E.hi F) (E.lo (G \ F)) (E.hi (G \ F)) (E.lo G) (E.hi G) := by
  simpa only [Finset.union_sdiff_of_subset l] using E.times (F := F) (G := G \ F) (A := dom F) (by simp) (by simp)

theorem mass_sdiff (l : F ⊆ G) : E.mass G = E.mass F * E.mass (G \ F) := (E.times_sdiff l).size

theorem mass_insert {s} (h : s ∉ F) : E.mass (insert s F) = E.mass F * E.size := by
  simpa [mass, Subquot.size] using (E.times (F := F) (G := {s}) (A := dom F) (by simp) (by simpa)).size

theorem mass_pos (F) : 0 < E.mass F := by
  induction F using Finset.induction with
  | empty => simp
  | insert s F h ih => exact E.mass_insert h ▸ mul_pos ih E.size_pos

/-- Construction for blocks in terms of `Lin`, `World`. -/
def stage (F : Finset Site) : Subquot L Unit := ⟨E.lo F, E.hi F, (E.lo_le F).lt_of_ne fun e => (E.mass_pos F).ne' (by simp [mass, e])⟩

variable {σ : Site → Site} (h : ∀ s t, u (cell (s, some t)) = cell (σ s, some t))
include h

private theorem along_block (s) (X : L.Sub ι) : along u (along (block s) X) = along (block (σ s)) X := along_along (on_univ X) fun t _ => h s t
theorem along_hi (F) : along u (E.hi F) = E.hi (F.image σ) := by simp [hi, along_block h, Function.comp_def]
theorem along_lo (F) : along u (E.lo F) = E.lo (F.image σ) := by simp [lo, along_block h, E.along_hi h, Function.comp_def]
theorem mass_image (F : Finset Site) : E.mass (F.image σ) = E.mass F := by simp [mass, ← E.along_hi h, ← E.along_lo h]

end Constant
end GaussianFoundations.Limit
