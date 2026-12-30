-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Completion.MapsOfConstants
import GaussianModel.Foundations.Limit.SubquotientEmbeddings
import GaussianModel.Foundations.RiemannRoch.Tower

noncomputable section
namespace GaussianFoundations.Cat.Completion
open CategoryTheory Limits MonoidalCategory Function Statement Bridge Lin.Sub
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  (K : Completion C L) {ι : Type} [Finite ι] {l : List (Letter C)} {E : L.Sub Unit} {S : Set Site}

theorem exists_extension {α β : Type} [MetricSpace α] [MetricSpace β] [CompleteSpace β] {ρ : α → β → Prop} (d : Dense {x | ∃ y, ρ x y}) (c : ℝ)
    (h : ∀ {x y x' y'}, ρ x y → ρ x' y' → dist y y' ≤ c * dist x x') : ∃ f : α → β, Continuous f ∧ ∀ {x y}, ρ x y → f x = y := by
  choose f r using fun x : {x | ∃ y, ρ x y} => x.2
  have u := (LipschitzWith.of_dist_le' (f := f) fun x y => h (r x) (r y)).uniformContinuous
  exact ⟨_, (d.uniformContinuous_extend u).continuous, fun {x y} k => (d.extend_of_ind u ⟨x, y, k⟩).trans (by simpa using h (r ⟨x, y, k⟩) k)⟩

theorem exists_shift (i : S.Infinite) : ∃ σ : Site → Site, σ.Injective ∧ (∀ s ∉ S, σ s = s) ∧ ∃ s, ∀ t, σ t ≠ s := by
  obtain ⟨e, i, m⟩ : ∃ u : ℕ → Site, u.Injective ∧ ∀ n, u n ∈ S :=
    ⟨fun n => i.natEmbedding _ n, Subtype.val_injective.comp (i.natEmbedding _).injective, fun n => (i.natEmbedding _ n).2⟩
  obtain ⟨σ, p, q⟩ : ∃ σ : Site → Site, (∀ n, σ (e n) = e (n + 1)) ∧ ∀ s, (¬∃ n, e n = s) → σ s = s :=
    ⟨e.extend (fun n => e (n + 1)) id, i.extend_apply _ _, fun _ => Function.extend_apply' _ _ _⟩
  exact ⟨σ, fun s t _ => by by_cases h : ∃ n, e n = s <;> by_cases k : ∃ n, e n = t <;> grind, by grind, e 0, fun s => by by_cases h : ∃ n, e n = s <;> grind⟩

theorem exists_quotient (h : K.Has l E) (n : Neutral E) (p : 0 < 1 - rk E) (s : Site) :
    ∃ (N : C) (V : _) (u : N ⊗ word (factor C) l ⟶ word (factor C) [(s, V)]), IsConstant N ∧ rank N = (1 - rk E)⁻¹ ∧ Epi u ∧
      ∀ (ι : Type) [Finite ι], K.Carries u [] (E.pow ι) ⊥ := by
  obtain ⟨d, Y, sat, rfl⟩ := K.exists_sat h
  obtain ⟨Y, rfl⟩ := auxiliaryTransform.surjective Y
  obtain ⟨N, c, r⟩ := Statement.Rules.exists_constant (C := C) (inv_pos.2 p).le
  have q := isQuot_ofSubobject_cokernel Y
  have w := (K.φ l d).spec
  have z : dgr (auxiliaryTransform Y) = 0 := by simpa [n.2] using K.ht_eq l d sat
  refine ⟨N, ⟨N ⊗ cokernel Y.arrow, constant_tensor c (constant_iff.2 ⟨q.bundle_iff.2 sat, by simp [q.size degree, z, w.degree],
    q.near_iff.2 fun Z _ _ => by simpa [z] using dgr_nonpos_of_isConstant w.const Z⟩), ?_⟩, N ◁ cokernel.π _ ≫ (ρ_ _).inv, c, r, epi_comp .., fun ι _ =>
    ⟨d, by simp, (auxiliaryTransform Y).pow ι, Lax.map_pow .., .trans (congrArg _ ?_) (Lax.map_bot _)⟩⟩
  · rw [Statement.Rules.rank_tensor _ c.1, r, q.size rank]; simpa [w.rank] using inv_mul_cancel₀ p.ne'
  obtain ⟨A, f, -, e⟩ := exists_im ((auxiliaryTransform Y).pow ι)
  have this i : f i ≫ cokernel.π Y.arrow = 0 := elementMap_ext fun a => by
    obtain ⟨b, k⟩ := mem_pow.1 (e ▸ ev_mem f a) i
    rw [elementMap_comp₂, ← show el Y.arrow b = el (f i) a from congrFun k (), ← elementMap_comp₂]; simp
  change push (N ◁ cokernel.π Y.arrow ≫ (ρ_ _).inv) (up N ((auxiliaryTransform Y).pow ι)) = ⊥
  simp only [← e, up_im, push_im, ← whiskerLeft_comp_assoc, this]; simp

/-- `K.uses {a | a.1 ∈ S → a ∈ t}`, as used in `Cat.Completion.exists_factor`, `Cat.Completion.exists_thin`. -/
def thin (S : Set Site) (t : List (Letter C)) : Class L := K.uses {a | a.1 ∈ S → a ∈ t}

theorem exists_factor (h : K.Has l E) (n : Neutral E) (lt : E < ⊤) (i : S.Infinite) (count : S.Countable) (sub : ∀ a ∈ l, a.1 ∈ S) :
    ∃ f : RiemannRochFamily.PreFactor S E ⊤, ∀ t, ∃ t', ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, K.thin S t X → K.thin S t' (f.down X) := by
  classical
  have p : 0 < 1 - rk E := by simpa using rk_strictMono lt
  obtain ⟨σ, inj, fix, s, new⟩ := exists_shift (i.sdiff (l.finite_toSet.image Prod.fst))
  have off t (m : t ∉ S) : σ t = t := fix t (m ·.1)
  have stay t : σ t ∈ S ↔ t ∈ S := by clear * - off inj; grind
  have first : s ∈ S := by_contra fun m => new s (off s m)
  let g : Renaming C := ⟨fun a => σ a.1, inj.prodMap injective_id⟩
  have fixed a (m : a ∈ l) : g a = a := Prod.ext (fix _ (·.2 ⟨a, m, rfl⟩)) rfl
  obtain ⟨N, V, u, c, r, _, kill⟩ := K.exists_quotient h n p s
  have fin {ι : Type} [Finite ι] {m} {X : L.Sub ι} (x : K.Has m X) : ∃ m' ⊆ m.map g, ∃ Y, K.Carries u m' (K.rename g X) Y := by
    have x := K.has_rename g x
    have d := x.1.filter (· ∉ l)
    obtain ⟨k, Z, e⟩ := K.has_mono x (d.append h.1 fun a => by simp +contextual) fun a => by rw [List.mem_append, List.mem_filter]; grind
    exact ⟨_, List.filter_sublist.subset, _, k, d.append (by simp) (by simp [g, new]), Z, e, rfl⟩
  have ex (ι : Type) [Finite ι] := exists_extension (ρ := fun X Y : L.Sub ι => ∃ m, K.Carries u m (K.rename g X) Y)
    (K.dense_has.mono (by rintro _ ⟨_, x⟩; obtain ⟨m, -, Y, k⟩ := fin x; exact ⟨Y, m, k⟩)) (rank N) fun ⟨_, x⟩ ⟨_, y⟩ => by
      obtain ⟨_, x, y⟩ := x.common y
      simpa [dist_eq_excess_add_excess, mul_add] using add_le_add (x.exc_le_rank_mul_exc_of_carries c y) (y.exc_le_rank_mul_exc_of_carries c x)
  choose d cont eq using ex
  have car {ι : Type} [Finite ι] (m k) (X : SumSubobject _ ι) : ∃ m', K.Carries u m' (K.rename g (K.φ m k X)) (d ι (K.φ m k X)) :=
    let ⟨m, _, Y, x⟩ := fin ⟨k, X, rfl⟩; ⟨m, eq _ ⟨m, x⟩ ▸ x⟩
  have two {ι : Type} [Finite ι] (X Y : L.Sub ι) : d ι (X ⊔ Y) = d ι X ⊔ d ι Y ∧ exc (d ι X) (d ι Y) ≤ rank N * exc X Y := by
    have := cont ι
    induction X using K.induction (ι := ι) with | closed => exact (isClosed_eq (by fun_prop) (by fun_prop)).and (isClosed_le (by fun_prop) (by fun_prop)) | word m k X => ?_
    induction Y using K.induction (ι := ι) with | closed => exact (isClosed_eq (by fun_prop) (by fun_prop)).and (isClosed_le (by fun_prop) (by fun_prop)) | word m' k' Y => ?_
    obtain ⟨m, x, y⟩ := (car m k X).choose_spec.common (car m' k' Y).choose_spec
    exact ⟨eq _ ⟨m, by rw [Hom.map_sup]; exact x.sup y⟩, by simpa only [Emb.excess_hom_eq] using x.exc_le_rank_mul_exc_of_carries c y⟩
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X) : d κ (X.map f) = (d ι X).map f := by
    have := cont ι; have := cont κ
    induction X using K.induction (ι := ι) with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | word m k X => exact eq _ ((car m k X).imp fun _ x => by rw [Hom.map_map]; exact x.map f)
  have self {ι : Type} [Finite ι] {X : L.Sub ι} (o : On Sᶜ X) : d ι X = X := by
    obtain ⟨F, -, away, x⟩ := K.exists_support o count
    refine Class.closure_induction (p := fun X => d ι X = X) x (isClosed_eq (cont ι) continuous_id) fun X ⟨m, x, f⟩ => eq _ ⟨m, ?_⟩
    have o a (k : a ∈ m) : a.1 ∉ S := fun s => away a (f a k) s s
    rw [K.has_fixed (g := g) x fun a k => Prod.ext (off _ (o a k)) rfl]
    exact K.carries_self u x (x.1.append h.1 fun a k j => o a k (sub a j)) (x.1.append (by simp) (by simpa using fun k => o (s, V) k first))
  have I : Limit.Induces ⊤ E ⊤ (d _) := by
    refine ⟨trivial, trivial, lt, fun {_ _ _ _ f X Y} _ _ l => ?_, fun {ι _ X} _ => ?_, fun f X _ _ => map f X⟩
    · rw [← map_le_iff, ← sup_eq_right] at l ⊢; rw [← map, ← (two ..).1, l]
    have z : d ι (E.pow ι) = ⊥ := eq _ ⟨[], by rw [Lax.map_pow, K.has_fixed h fixed]; exact kill ι⟩
    have a := (two X (E.pow ι)).2
    have b := (two ⊤ (X ⊔ E.pow ι)).2
    rw [r, le_inv_mul_iff₀ p] at a b
    simp [(two ..).1, z, self (On Sᶜ).top, exc] at a b ⊢
    linarith [rk_sup_add_inf X (E.pow ι), rk_pow (ι := ι) E]
  refine ⟨{
    down := ⟨d _, I.eq_top trivial le_top, I.eq_bot trivial bot_le, I.le_comap trivial trivial⟩
    down_induced X := by rw [sup_comm]; exact I.induced trivial
    down_sup _ := I.sup trivial trivial
    down_comap f _ := I.comap f trivial
    rk_down {ι} _ X := by rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (I.pow_le (ι := ι)), ← I.rk_eq trivial, mul_div_cancel_left₀ _ I.pos.ne']
    down_off := self
    ht_down {ι _ X} b := ?_
    down_perm {ι _ k} X e := ?_ }, fun t => ⟨(s, V) :: t.map g, fun {ι _ X} ⟨m, x, f⟩ => ?_⟩⟩
  · choose m Y y near low using fun n => K.dense b _ (RiemannRochFamily.tolerance_pos₂ n)
    refine bdl_and_height_le_of_tendsto (((cont ι).tendsto X).comp (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (near · |>.le) RiemannRochFamily.tendsto_tolerance_atTop)))
      (by simpa using (RiemannRochFamily.tendsto_tolerance_atTop.const_add (ht X)).div_const (1 - rk E)) (.of_forall fun n => ?_)
    obtain ⟨m, -, Z, z⟩ := fin (y n)
    grw [Function.comp_apply, eq _ ⟨m, z⟩, ← low n]
    simpa [K.ht_rename g (K.bdl_of_has (y n)), r, inv_mul_eq_div] using z.ht_le c
  · have := cont ι
    change d ι _ = perm k (d ι X)
    induction X using K.induction (ι := ι) with | closed => exact isClosed_eq (by fun_prop) (by fun_prop) | word m j X => ?_
    obtain ⟨m, x⟩ := car m j X
    have x := x.rename (g := .ofPerm k) (.trans (List.map_congr_left fun a m => by exact Prod.ext (e _ (sub a m)) rfl) l.map_id)
      (by simp [Renaming.ofPerm, e s first])
    have comm t : k (σ t) = σ (k t) := by have := k.injective; clear * - this e off stay; grind
    rw [rename_rename, K.rename_congr_on (g := .comp (.ofPerm k) g) (g' := g.comp (.ofPerm k)) (on_univ _) fun a _ => Prod.ext (comm _) rfl,
      ← rename_rename, rename_ofPerm, rename_ofPerm] at x
    exact eq _ ⟨_, x⟩
  · obtain ⟨m', le, Y, y⟩ := fin x
    refine ⟨m' ++ [(s, V)], let ⟨_, k, _, _, e⟩ := y; ⟨k, _, e.trans (eq _ ⟨m', y⟩).symm⟩, List.forall_mem_append.2 ⟨fun a k => ?_, by simp⟩⟩
    obtain ⟨a, b, rfl⟩ := List.mem_map.1 (le k)
    exact fun j => .tail _ (List.mem_map_of_mem (f a b ((stay _).1 j)))

end GaussianFoundations.Cat.Completion
