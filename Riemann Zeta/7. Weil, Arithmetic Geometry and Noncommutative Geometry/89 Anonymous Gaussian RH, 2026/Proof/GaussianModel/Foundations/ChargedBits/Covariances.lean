-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sites.Supports
import GaussianModel.Foundations.ChargedBits.NearlyNonpositiveDegrees

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv
variable {L : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

theorem exists_emb [Ranked L] {I : Type} {l : Filter I} [l.NeBot] (π : I → Emb L L)
    (h : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∃ Y, ∀ᶠ i in l, π i X = Y) :
    ∃ ψ : Emb L L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∀ᶠ i in l, π i X = ψ X := by
  choose F h using @h
  refine ⟨⟨.mk' F (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => ?_⟩, h⟩
  · obtain ⟨i, a, b, c⟩ := ((h X).and ((h Y).and (h (X ⊓ Y)))).exists; simp [← a, ← b, ← c]
  · obtain ⟨i, a, b⟩ := ((h X).and (h (X.map f))).exists; simp [← a, ← b]
  · obtain ⟨i, a, b⟩ := ((h X).and (h (X.comap f))).exists; simp [← a, ← b]
  · obtain ⟨i, a⟩ := (h X).exists; show rk (F X) = _; simp [← a]

/-- Construction for covariances used in `TestsBoundedBy.odd`, `TestsBoundedBy.even`. -/
def halves : Site ⊕ Site ≃ Site := (Cardinal.eq.1 (by simp)).some
/-- `.trans .inl halves.toEmbedding`, as used in `TestsBoundedBy.perm_even`, `TestsBoundedBy.spare_even`. -/
def even : Site ↪ Site := .trans .inl halves.toEmbedding
/-- `.trans .inr halves.toEmbedding`, as used in `TestsBoundedBy.perm_odd`, `TestsBoundedBy.spare_odd`. -/
def odd : Site ↪ Site := .trans .inr halves.toEmbedding

/-- Construction for covariances used in `TestsBoundedBy.spare_odd`, `TestsBoundedBy.spare_even`. -/
def spare : Perm Site →* Perm Site := .mk' (fun g => halves.permCongr (g.sumCongr 1)) fun g h => by ext; simp [Sum.map_map]

@[simp] theorem spare_even (g s) : spare g (even s) = even (g s) := by simp [spare, even]
@[simp] theorem spare_odd (g s) : spare g (odd s) = odd s := by simp [spare, odd]
@[simp] theorem even_ne_odd (s t) : even s ≠ odd t := by simp [even, odd]
@[simp] theorem odd_ne_even (s t) : odd s ≠ even t := (even_ne_odd t s).symm

theorem even_or_odd (s : Site) : (∃ t, even t = s) ∨ ∃ t, odd t = s := Sum.exists.1 (halves.surjective s)

theorem spare_swap (s t) : spare (swap s t) = swap (even s) (even t) := by
  ext u; obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := even_or_odd u
  · simp [even.injective.swap_apply]
  · rw [spare_odd, swap_apply_of_ne_of_ne (odd_ne_even _ _) (odd_ne_even _ _)]

variable [Sited L] {S : Set Site} {e e' : Site ↪ Site} {g h : Perm Site} {X : L.Sub ι} {Z : L.Sub α}

theorem exists_move (e : Site ↪ Site) : ∃ ψ : Emb L L,
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {S} {g : Perm Site}, On S X → (∀ s ∈ S, g s = e s) → ψ X = perm g X := by
  choose! k hk using fun (S : Set Site) (c : S.Countable) => Site.exists_extend c e.injective.injOn
  have : Site.large.NeBot := ⟨fun h => by simpa using Site.exists_large (p := fun _ => False) (h ▸ Filter.eventually_bot)⟩
  have key {ι : Type} [Finite ι] {X : L.Sub ι} {S} {g : Perm Site} (o : On S X) (h : ∀ s ∈ S, g s = e s) :
      ∀ᶠ T in Site.large, perm (k T) X = perm g X := by
    obtain ⟨A, l, c, o⟩ := On.exists_countable o
    exact ⟨A, c, fun T m c => On.congr o fun s hs => by rw [hk T c s (m hs), h s (l hs)]⟩
  obtain ⟨ψ, H⟩ := exists_emb (L := L) (l := Site.large) (fun T => perm (k T)) fun X => let ⟨S, c, o⟩ := exists_on X; ⟨_, key o (hk S c)⟩
  exact ⟨ψ, fun o h => let ⟨_, a, b⟩ := ((H _).and (key o h)).exists; a.symm.trans b⟩

/-- `(exists_move e).choose`, as used in `TestsBoundedBy.move_eq`, `TestsBoundedBy.perm_move`. -/
def move (e : Site ↪ Site) : Emb L L := (exists_move e).choose

theorem move_eq (o : On S X) (h : ∀ s ∈ S, g s = e s) : move e X = perm g X := (exists_move e).choose_spec o h

theorem exists_move_eq (e) (X : L.Sub ι) : ∃ g, move e X = perm g X :=
  let ⟨_, c, o⟩ := exists_on X; (Site.exists_extend c e.injective.injOn).imp fun _ => move_eq o

theorem perm_move (o : On S X) (H : ∀ s ∈ S, h (e s) = e' (g s)) : perm h (move e X) = move e' (perm g X) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨k, hk⟩ := Site.exists_extend c e.injective.injOn
  rw [move_eq o hk, move_eq (On.image o g) (g := h * k * g⁻¹) (Set.forall_mem_image.2 fun s m => by simp [hk s m, H s (l m)])]
  simp [perm_mul]

@[simp] theorem perm_even (g) (X : L.Sub ι) : perm (spare g) (move even X) = move even (perm g X) := perm_move (on_univ X) (by simp)
@[simp] theorem perm_odd (g) (X : L.Sub ι) : perm (spare g) (move odd X) = move odd X := by
  simpa using perm_move (h := spare g) (e := odd) (e' := odd) (g := 1) (on_univ X) (by simp)

theorem exists_apart (S : Set Site) (g h : Perm Site) : ∃ e, ∀ {ι : Type} [Finite ι] {X : L.Sub ι},
    (On S (perm g X) → move e (perm g X) = move even X) ∧ (On Sᶜ (perm h X) → move e (perm h X) = move odd X) := by
  classical
  refine ⟨⟨fun s => if s ∈ S then even (g⁻¹ s) else odd (h⁻¹ s), fun s t => ?_⟩, ⟨fun o => ?_, fun o => ?_⟩⟩
  · dsimp only; split_ifs <;> simp
  all_goals rw [← perm_one (move _ _ : L.Sub _), eq_comm]; conv_lhs => rw [← perm_one (move _ _ : L.Sub _)]
  all_goals conv_rhs => rw [perm_one]
  all_goals exact perm_move (on_perm.1 o) (by simp +contextual)

/-- `rk ((move even X).tens (move odd Z)) - rk X * rk Z`, as used in `TestsBoundedBy.cov_eq`, `TestsBoundedBy.cov_top`. -/
def cov (X : L.Sub ι) (Z : L.Sub α) : ℝ := rk ((move even X).tens (move odd Z)) - rk X * rk Z

theorem cov_eq_perm (o : On S (perm g X)) (o' : On Sᶜ (perm h Z)) : cov X Z = rk ((perm g X).tens (perm h Z)) - rk X * rk Z := by
  obtain ⟨e, H⟩ := exists_apart (L := L) S g h
  rw [← (move e).rk_eq (tens _ _), cov, ← H.1 o, ← H.2 o']; simp only [tens, Hom.map_inf, Lax.map_left, Lax.map_right]

theorem cov_eq (o : On S X) (o' : On Sᶜ Z) : cov X Z = rk (X.tens Z) - rk X * rk Z := by
  simpa using cov_eq_perm (g := 1) (h := 1) (X := X) (Z := Z) (S := S) (by simpa) (by simpa)

@[simp] theorem cov_perm (g) (X : L.Sub ι) (Z : L.Sub α) : cov X (perm g Z) = cov X Z := by
  obtain ⟨S, c, o⟩ := exists_on (perm 1 X)
  obtain ⟨h, o'⟩ := exists_on_compl c (perm g Z)
  rw [cov_eq_perm o o', cov_eq_perm o (perm_mul h g Z ▸ o'), perm_mul, Emb.rk_eq]

theorem cov_comm (X : L.Sub ι) (Z : L.Sub α) : cov X Z = cov Z X := by
  obtain ⟨S, c, o⟩ := exists_on (perm 1 X)
  obtain ⟨h, o'⟩ := exists_on_compl c Z
  rw [cov_eq_perm o o', cov_eq_perm o' ((compl_compl S).symm ▸ o), ← tens_comm, rk_reindex, mul_comm]

@[simp] theorem cov_top (X : L.Sub ι) : cov X (⊤ : L.Sub α) = 0 := by simp [cov, mul_comm]
@[simp] theorem cov_bot (X : L.Sub ι) : cov X (⊥ : L.Sub α) = 0 := by simp [cov]

theorem cov_fibre (X : L.Sub ι) (f : Mat α κ) (Z Z') : cov X Z + cov X Z' ≤ cov X (Z ⊓ comap f Z') + cov X (Z.map f ⊔ Z') := by
  have a := tilt_fibre (left_le_comap (move even X) f) ((move odd Z).right ι) ((move odd Z').right ι)
  simp only [← right_comap, ← right_map, ← right_inf, ← right_sup, inf_comm (right ι _) (left _ _)] at a
  simp only [cov, tens, Hom.map_inf, Hom.map_sup, Hom.map_map, Hom.map_comap]
  linear_combination a + rk X * rank_fibre f Z Z'

theorem continuous_cov (X : L.Sub ι) : Continuous fun Z : L.Sub α => cov X Z := by unfold cov; fun_prop

end GaussianFoundations.TestsBoundedBy
