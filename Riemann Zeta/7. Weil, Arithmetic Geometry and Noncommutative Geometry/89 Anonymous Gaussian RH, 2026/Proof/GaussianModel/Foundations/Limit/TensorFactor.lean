-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.DirectLimitSites

noncomputable section
namespace GaussianFoundations.Limit
open Filter Lin.Sub Equiv

/-- Conditions for tensor factor with fields including `induces`, `ht_le`, `exists_near`, `off`. See `Limit.Constant.exists_factors`. -/
structure Factors {L : Lin} [Sited L] [Degrees L] (S : Set Site) (B T : L.Sub Unit) (d : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι) : Prop where
  induces : Induces (On .univ) B T d
  ht_le {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (d X) ∧ ht (d X) ≤ ht X / (rk T - rk B)
  exists_near {ι : Type} [Finite ι] {X Z : L.Sub ι} : B.pow ι ≤ X → X ≤ T.pow ι → Bdl Z →
    ∃ Y, Bdl Y ∧ dist Y X ≤ (rk T - rk B) * dist Z (d X) ∧ ht Y ≤ (rk T - rk B) * ht Z
  off {ι : Type} [Finite ι] {X : L.Sub ι} : On Sᶜ X → d X = X
  map_perm {ι : Type} [Finite ι] {g : Perm Site} (X : L.Sub ι) : (∀ s ∈ S, g s = s) → d (perm g X) = perm g (d X)

/-- Structure for tensor factor with fields including `first`, `next`, `move`, `first_mem`. See `Limit.nonempty_hotel`. -/
structure CountableBlockShift (S : Set Site) where
  /-- Field of `CountableBlockShift` with values in `Site`. -/
  first : Site
  /-- Field of `CountableBlockShift` with values in `Site → Site`. -/
  next : Site → Site
  /-- Field of `CountableBlockShift` with values in `Site ↪ Site`. -/
  move : Site ↪ Site
  first_mem : first ∈ S
  next_mem : ∀ s ∈ S, next s ∈ S
  range_next : Set.range next = {first}ᶜ
  move_some (s t) : move (cell (s, some t)) = cell (next s, some t)
  move_none : ∀ s ∈ S, move (cell (s, none)) = cell (first, some s)
  move_off : ∀ s ∉ S, ∀ o, move (cell (s, o)) = cell (s, o)

theorem nonempty_hotel {S : Set Site} (i : S.Infinite) : Nonempty (CountableBlockShift S) := by
  classical
  obtain ⟨e, i, m⟩ : ∃ u : ℕ → Site, u.Injective ∧ ∀ n, u n ∈ S :=
    ⟨fun n => i.natEmbedding _ n, Subtype.val_injective.comp (i.natEmbedding _).injective, fun n => (i.natEmbedding _ n).2⟩
  obtain ⟨σ, p, q⟩ : ∃ σ : Site → Site, (∀ n, σ (e n) = e (n + 1)) ∧ ∀ s, (¬∃ n, e n = s) → σ s = s :=
    ⟨e.extend (fun n => e (n + 1)) id, i.extend_apply _ _, fun _ => Function.extend_apply' _ _ _⟩
  have ne s : σ s ≠ e 0 := by by_cases h : ∃ n, e n = s <;> grind
  have inj : σ.Injective := fun s t _ => by by_cases h : ∃ n, e n = s <;> by_cases k : ∃ n, e n = t <;> grind
  let u : Site × Option Site → Site × Option Site := fun | (s, some t) => (σ s, some t) | (s, none) => if s ∈ S then (e 0, some s) else (s, none)
  have v : u.Injective := by rintro ⟨s, _ | _⟩ ⟨t, _ | _⟩ <;> dsimp only [u] <;> grind
  refine ⟨e 0, σ, ⟨cell ∘ u ∘ cell.symm, by simpa⟩, m 0, fun s _ => by by_cases h : ∃ n, e n = s <;> grind,
    (Set.range_subset_iff.2 ne).antisymm fun s n => ?_, by simp [u], by simp +contextual [u], fun s n o => ?_⟩
  · obtain ⟨_ | k, rfl⟩ | h := em (∃ n, e n = s)
    exacts [(n rfl).elim, ⟨_, p k⟩, ⟨_, q s h⟩]
  · cases o <;> simp [u, n, q s (by grind)]

variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι} {F G : Finset Site} {S A : Set Site}

theorem exists_along_eq {u : Site ↪ Site} (x : On (u '' A) X) : ∃ Y, On A Y ∧ along u Y = X := by
  obtain ⟨T, l, t, x⟩ := On.exists_countable x
  obtain ⟨T, m, rfl⟩ := Set.subset_image_iff.1 l
  obtain ⟨g, e⟩ := Site.exists_extend (Set.countable_of_injective_of_countable_image u.injective.injOn t) u.injective.injOn
  have y : On T (perm g⁻¹ X) := by rwa [← on_image_perm (g := g), perm_perm_inv, Set.image_congr e]
  exact ⟨_, On.mono y m, by simp [along_eq y e]⟩

theorem Constant.exists_factors (E : Constant L) (c : S.Countable) (H : CountableBlockShift S) (ob : On S E.bot) (ot : On S E.top) :
    ∃ d : ∀ {ι : Type} [Finite ι], E.Direct.Sub ι → E.Direct.Sub ι, Factors S (E.ext E.bot) (E.ext E.top) d := by
  let N (F : Finset Site) := F.image H.next ∪ {H.first}
  let B F := E.hi F ⊓ along plain E.bot ⊔ E.lo F ⊓ along plain E.top
  let T F := E.hi F ⊓ along plain E.top
  have ne (F : Finset Site) : H.first ∉ F.image H.next := by simpa using fun s _ => H.range_next.le ⟨s, rfl⟩
  have mN F : E.mass (N F) = E.mass F * E.size := by rw [← E.mass_image H.move_some F, ← E.mass_insert (ne F)]; simp [N]
  have mv {Q : L.Sub Unit} (o : On S Q) : along H.move (along plain Q) = along (block H.first) Q := along_along o H.move_none
  have t (F : Finset Site) := E.times (F := F.image H.next) (G := {H.first}) (A := dom (F.image H.next)) (fun _ m => by simp only [cell_mem_dom, m]; simp)
    (by simpa using ne F)
  have eB F : along H.move (B F) = E.lo (N F) := by rw [(t F).bot]; simp [B, mv, ob, ot, E.along_hi H.move_some, E.along_lo H.move_some]
  have eT F : along H.move (T F) = E.hi (N F) := by rw [(t F).top]; simp [T, mv, ot, E.along_hi H.move_some]
  have oN {ι : Type} [Finite ι] {F} {X : L.Sub ι} (x : On (dom F) X) : On (dom (N F)) (along H.move X) := on_along x <| cell.surjective.forall.2 <| by
    rintro ⟨s, _ | t⟩ m
    · by_cases s ∈ S <;> simp [H.move_none, H.move_off, N, *]
    · simpa [H.move_some, N] using .inr ⟨s, by simpa using m, rfl⟩
  have j F : Induces (On (dom F)) (B F) (T F) fun X => E.π (along H.move X) :=
    .comp _ (eB F ▸ eT F ▸ E.induces (N F)) ((On _).sup ((On _).inf (E.induces F).top (on_plain ..)) ((On _).inf (E.induces F).bot (on_plain ..)))
      ((On _).inf (E.induces F).top (on_plain ..)) oN
  have aQ (ι : Type) [Finite ι] F (Q : L.Sub Unit) : E.At F (ind (E.lo F) (E.hi F) ((along plain Q).pow ι)) ((E.ext Q).pow ι) := by
    rw [← Lax.map_pow, ← Lax.map_pow]; exact E.at_ind (on_plain ..)
  have cut {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) Z : X ⊓ ind (E.lo F) (E.hi F) Z = (E.lo F).pow ι ⊔ X ⊓ Z := by
    rw [ind, inf_comm, sup_inf_assoc_of_le _ h.ge, inf_assoc, inf_eq_right.2 h.le, inf_comm]
  have rank {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) :
      E.size * rk (E.π (along H.move X)) = rk (Y ⊓ (E.ext E.top).pow ι) - rk (Y ⊓ (E.ext E.bot).pow ι) := by
    have r := (j F).rk_eq h.mem; have p := (h.inf (aQ ι F E.top)).rk_eq; have q := (h.inf (aQ ι F E.bot)).rk_eq
    rw [← (along H.move).rk_eq (T F), ← (along H.move).rk_eq (B F), eT, eB, ← mass, mN] at r
    simp only [T, B, Lin.Sub.pow_inf, Lin.Sub.pow_sup, cut h] at r p q
    have l := pow_mono (κ := ι) ((along plain).mono E.lt.le); have := h.ge; have := h.le
    generalize (along plain E.bot).pow ι = b, (along plain E.top).pow ι = t at r p q l
    rw [show X ⊓ ((E.hi F).pow ι ⊓ t) = X ⊓ t by order, sup_comm, inf_comm X (_ ⊔ _), sup_inf_assoc_of_le _ (inf_le_left.trans h.ge),
      show (E.hi F).pow ι ⊓ b ⊓ X = X ⊓ b by order] at r
    have e := rk_sup_add_inf ((E.lo F).pow ι ⊓ t) (X ⊓ b); have e' := rk_sup_add_inf ((E.lo F).pow ι) (X ⊓ t)
    rw [show (E.lo F).pow ι ⊓ t ⊓ (X ⊓ b) = (E.lo F).pow ι ⊓ (X ⊓ b) by order] at e; rw [← inf_assoc, inf_eq_left.2 h.ge] at e'
    exact mul_left_cancel₀ (E.mass_pos F).ne' (by linarith [rk_sup_add_inf ((E.lo F).pow ι) (X ⊓ b)])
  have up {ι : Type} [Finite ι] {F G} {X X' : L.Sub ι} {Y} (h : E.At F X Y) (k : E.At G X' Y) (l : F ⊆ G) :
      E.π (along H.move X) = E.π (along H.move X') := by
    refine eq_of_le_of_rk_le ?_ (mul_left_cancel₀ E.size_pos.ne' ((rank k).trans (rank h).symm)).le
    refine ((j G).inf_top (on_dom h.mem l)).ge.trans ((j G).mono ((On _).inf (on_dom h.mem l) ((On _).pow (j G).top)) k.mem ?_)
    exact ((h.up l).eq_iff k).2 rfl ▸ le_sup_of_le_right (inf_le_inf_left _ (pow_mono inf_le_left))
  have ex (ι : Type) [Finite ι] (Y : E.Direct.Sub ι) : ∃ Z, ∀ {F X}, E.At F X Y → Z = E.π (along H.move X) := by
    obtain ⟨G, U, k⟩ := E.exists_at Y
    exact ⟨E.π (along H.move U), fun {F X} h => have u := h.up (G := F ∪ G) (by simp); (up k u (by simp)).trans (up h u (by simp)).symm⟩
  choose d ex using ex
  have e {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) := ex _ _ h
  have aD {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) : E.At (N F) (along H.move (ind (B F) (T F) X)) (d ι Y) := by
    simpa only [e h, ind, Hom.map_sup, Hom.map_inf, Lax.map_pow, eB, eT] using E.at_ind (oN h.mem)
  have split {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) (l : Y ≤ (E.ext E.top).pow ι) : X ⊓ (T F).pow ι ⊔ (E.lo F).pow ι = X := by
    rw [Lin.Sub.pow_inf, ← inf_assoc, inf_eq_left.2 h.le, sup_comm, ← cut h, inf_eq_left.2 ((h.le_iff (aQ ..)).2 l)]
  have size : rk (E.ext E.top) - rk (E.ext E.bot) = E.size := by simp [Subquot.size]
  refine ⟨d _, ⟨on_univ _, on_univ _, by simpa [lt_iff_le_not_ge] using E.lt, fun {_ _ _ _ f Y Y'} _ _ l => ?_, fun {_ _ Y} _ => ?_,
    fun {ι κ _ _} f Y _ l => ?_⟩, fun {_ _ Y} b => ?_, fun {ι _ Y Z} l l' z => ?_, fun {_ _ Y} o => ?_, fun {_ _ g} Y f => ?_⟩ <;> beta_reduce
  · obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'
    rw [e h, e k]; exact (j F).le_comap h.mem k.mem (inf_eq_left.1 (((h.fibre f k).eq_iff h).2 (inf_eq_left.2 l)))
  · obtain ⟨F, X, h⟩ := E.exists_at Y; rw [size, e h, rank h]
  · obtain ⟨F, X, h⟩ := E.exists_at Y
    have x := (On _).inf h.mem ((On _).pow (j F).top)
    have z : E.π (along H.move ((E.lo F).pow κ)) = ⊥ := by simpa [E.size_pos.ne'] using rank (E.at_bot (ι := κ) F)
    rw [e h, e (h.map f), ← (j F).inf_top h.mem, ← (j F).map f x inf_le_right]
    conv_lhs => rw [← split h l, Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_le_iff.2 (pow_le_comap _ f))]
    rw [(j F).sup ((On _).map x) (E.at_bot F).mem (map_le_iff.2 (inf_le_right.trans (pow_le_comap _ f))), z, sup_bot_eq]
  · obtain ⟨F, X, h⟩ := E.exists_at Y
    have k := E.at_ind (oN h.mem); have x := h.bundle_iff_bundle.1 b; have y := (bundle_along (u := H.move)).2 x
    rw [e h, k.bundle_iff_bundle, k.ht_eq (E.finiteHeight_ind y), h.ht_eq x, size, div_div, ← mN, ← ht_along (u := H.move) x]
    exact ⟨E.finiteHeight_ind y, div_le_div_of_nonneg_right (E.ht_ind_le y) (E.mass_pos _).le⟩
  · have tN : Tendsto N atTop atTop := tendsto_atTop_finset_of_monotone (fun _ _ _ => by dsimp [N]; gcongr) fun s => by
      obtain rfl | n := eq_or_ne s H.first
      · exact ⟨∅, by simp [N]⟩
      obtain ⟨s, rfl⟩ := H.range_next.ge n; exact ⟨{s}, by simp [N]⟩
    obtain ⟨F, ⟨X, h⟩, U, k⟩ := ((E.eventually_at Y).and (tN.eventually (E.eventually_at Z))).exists
    obtain ⟨g, f, o⟩ := exists_perm_on (A := H.move '' dom F) (fun c => uncountable_dom F (Set.countable_of_injective_of_countable_image H.move.injective.injOn c))
      (on_along ((j F).mem h.mem) fun _ => Set.mem_image_of_mem _) U
    obtain ⟨V, v, q⟩ := exists_along_eq o
    have b : Bdl V := by rwa [← bundle_along, q, subbundle_perm_iff, ← k.bundle_iff_bundle]
    have r : ind (E.lo F) (E.hi F) (ind (B F) (T F) X) = X := by
      have p := ((aQ ι F _).le_iff h).2 l; have s := split h l'; have := h.le
      simp only [ind, B, T, Lin.Sub.pow_inf, Lin.Sub.pow_sup] at p s ⊢; order
    refine ⟨_, (E.at_ind v).bundle_iff_bundle.2 (E.finiteHeight_ind b), le_of_mul_le_mul_left ?_ (E.mass_pos F), ?_⟩
    · rw [size, ← mul_assoc, ← mN, ← k.dist_eq (aD h), ← (E.at_ind v).dist_eq h, ← (perm g).dist_eq U, f, ← q, Emb.dist_eq]
      conv_lhs => rw [← r]
      exact dist_ind_le ..
    · rw [(E.at_ind v).ht_eq (E.finiteHeight_ind b), k.ht_eq (k.bundle_iff_bundle.1 z), size, mN, mul_comm, div_mul_eq_mul_div, mul_div_mul_right _ _ E.size_pos.ne',
        ← ht_perm g (k.bundle_iff_bundle.1 z), ← q, ht_along b]
      exact div_le_div_of_nonneg_right (E.ht_ind_le b) (E.mass_pos F).le
  · obtain ⟨A, l, a, o⟩ := On.exists_countable o
    obtain ⟨U, -, i, u⟩ := exists_infinite (c.union a)
    obtain ⟨F, X, h⟩ := exists_over o l (i.mono (by clear * - u; grind))
    rw [e h.toAt, along_self h.sites (cell.surjective.forall.2 fun p m => (H.move_off p.1 (by simpa using m) _).symm), h.eq]
  · obtain ⟨F, X, h⟩ := E.exists_at Y
    rw [e h, e (h.perm g), E.perm_π g (oN h.mem), along_along (w := (lift g).trans H.move) (on_univ X) fun _ _ => rfl,
      along_along (w := (lift g).trans H.move) (on_univ X) (cell.surjective.forall.2 fun ⟨s, o⟩ _ => ?_)]
    by_cases m : s ∈ S
    · cases o <;> simp [H.move_none s m, H.move_some, f s m, f _ H.first_mem, f _ (H.next_mem s m)]
    · simp [H.move_off s m, H.move_off (g s) fun n => m (g.injective (f _ n) ▸ n)]

end GaussianFoundations.Limit
