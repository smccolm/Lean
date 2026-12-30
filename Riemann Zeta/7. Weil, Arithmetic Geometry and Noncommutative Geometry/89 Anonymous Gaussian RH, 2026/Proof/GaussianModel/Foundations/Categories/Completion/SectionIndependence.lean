import GaussianModel.Foundations.Categories.Completion.TensorFactor
import GaussianModel.Foundations.RiemannRoch.Main

noncomputable section
namespace GaussianFoundations.Cat.Completion
open CategoryTheory Filter Topology Statement Lin.Sub RiemannRochFamily RiemannRochFamily.Tower
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C]
  {Ω : Tower} (K : ∀ n, Completion C (Ω.L n)) {ι : Type} [Finite ι]

theorem mem_sections {P : Class Ω.L'} (c : P.Closed) (h : ∀ {ι : Type} [Finite ι] (k) {Y : Ω.L'.Sub ι}, On Ω.Sᶜ Y → P (Ω.Γ k Y)) (k)
    (F : Ω.L'.Sheaf ι) : P (Ω.sections k F) := c.of_dist fun ε p => by
  obtain ⟨U, u, d⟩ := Metric.mem_closure_iff.1 (rising_pieces k F).spec.1 ε p
  obtain ⟨-, _, _, Y, f, r, b, l, lifts⟩ := u
  obtain ⟨m, a, le⟩ := (lifts.and (eventually_ge_atTop k)).exists
  replace a := map_le_iff.1 (a le)
  have b := le_sections (Class.comap _ (Class.map _ (strict_sec r.1))) r b l (lifts_of_le r.1 le (map_le_iff.2 le_rfl))
  refine ⟨_, P.comap (f := (Mat.widen le).left ι) (P.map (f := f.right _) (h m r.1)), lt_of_le_of_lt ?_ d⟩
  rw [dist_comm, dist_of_le b, dist_comm, ← Tower.sections, dist_of_le (a.trans b)]; gcongr

theorem exists_thin_sec (sat : ∀ n, (K n).Saturated) (fin : ∀ n i, ∃ l, (K n).Has l ((Ω.P n).K i)) : ∃ t : ℕ → List (Letter C),
    ∀ {ι : Type} [Finite ι] (k) {Y : Ω.L'.Sub ι}, On Ω.Sᶜ Y → ∃ X, Ω.ψ k X = Ω.Γ k Y ∧ ∀ n, (Neutral ⊓ (K n).thin Ω.S (t n)) (X n) ∧
      (K n).thin Ω.S (t n) (Ω.bases k ι n) := by
  have δ n : ∃ δ > (0 : ℝ), Ω.M n ^ n * ((Ω.P n).price / Ω.u n * δ) < 1 ∧ δ / (1 - rk (Ω.P n).E) < stageTolerance n := Eventually.exists_gt <|
    .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)) (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using tolerance_pos₂ n))
  choose δ pos negl small using δ
  choose l₀ R has near using fun n => (K n).exists_near (Ω.P n).R (pos n)
  choose l fin using fin
  let t n := l₀ n ++ (List.range ((Ω.P n).count (-1))).flatMap (l n)
  have cuts n {d : Finset ℕ} (sub : d ⊆ Ω.seg (-1) n) : (K n).uses {a | a ∈ t n} (d.inf (Ω.P n).K) := Class.finsetInf _ fun i m =>
    ⟨_, fin n i, fun a k => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, by simpa [seg] using sub m, k⟩)⟩
  refine ⟨t, fun {ι} _ k Y o => ?_⟩
  have bases n : (K n).uses {a | a ∈ t n} (Ω.bases k ι n) := Class.pi _ fun j => Class.pow _ <| cuts n <|
    Finset.union_subset (Ω.seg_anti (le_trans (by simp) (by positivity : (0 : ℝ) ≤ _)) n) ((Ω.arc_subset n).trans (Ω.seg_anti (by simp) n))
  obtain ⟨X, c, h, e⟩ := exists_sec Ω.all k o
  obtain ⟨G, r, v⟩ := has_all.1 h
  choose m X' has' neutral near' using fun n => sat n (c.neutral n) _ (pos n)
  choose T off count on using fun n => On.exists_countable (r.off n)
  choose g fix away using fun n => Renaming.exists_away ({a | a ∈ t n} ∪ Prod.fst ⁻¹' T n)
    (by rw [Set.image_union]; exact ((t n).finite_toSet.countable.image _).union ((count n).mono (Set.image_preimage_subset ..))) Ω.countable
  have fixed n {κ : Type} [Finite κ] {Z : (Ω.L n).Sub κ} (h : (K n).uses {a | a ∈ t n} Z) : (K n).rename (g n) Z = Z :=
    (K n).rename_fixed (subset_closure h) fun a m => fix n a (.inl m)
  have v' : Ω.Val (fun n => (K n).rename (g n) (X' n)) G := by
    have z : Ω.IsNegligibleSequence fun n => (2 * Nat.card ι + 1) * ((Ω.P n).price / Ω.u n * δ n) :=
      (IsNegligibleSequence.of_slow tendsto_index (.of_forall fun n => (negl n).le)).of_mul 1 <| (Ω.tendsto_M.eventually_ge_atTop (2 * Nat.card ι + 1)).mono fun n l =>
        mul_le_mul_of_nonneg_right (by rwa [pow_one]) (mul_pos (Ω.rate_pos n) (pos n)).le
    refine ⟨by simpa using neutral, v.off, (v.negl.add z).of_le fun n => ?_⟩
    have d := dist_triangle_left ((K n).rename (g n) (Ω.P n).R) (Ω.P n).R ((K n).rename (g n) (R n))
    rw [Emb.dist_eq, fixed n ⟨_, has n, fun _ => List.mem_append_left _⟩] at d
    rw [err, err, mul_left_comm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Ω.rate_pos n).le
    grw [excess_triangle₄ _ ((K n).rename (g n) ((Ω.P n).R.pow ι ⊔ G n)), Emb.excess_hom_eq, excess_triangle₄ (X' n) (X n), Hom.map_sup, excess_sup_sup, Lax.map_pow, excess_pow,
      (K n).rename_on (on n) fun a m => fix n a (.inr m), excess_self₃, excess_le_dist₂ (X' n), excess_le_dist₂ _ (Ω.P n).R, d, near n, near' n]
    linarith
  refine ⟨_, eq_of_le_of_rk_le (has_all.2 ⟨G, r, v'⟩).le_sec ?_, fun n => ⟨⟨v'.neutral n, _, (K n).has_rename _ (has' n),
    List.forall_mem_map.2 fun a _ s => ?_⟩, (K n).uses_mono (by exact fun _ m _ => m) (bases n)⟩⟩
  · refine le_of_tendsto_of_tendsto' (e ▸ (to_ψ c.neutral).tendsto_rk) (by simpa using (to_ψ (k := k) v'.neutral).tendsto_rk.add tendsto_tolerance) fun n => ?_
    have p : 0 < 1 - rk (Ω.P n).E := by simpa using rk_strictMono ((Ω.P n).E_lt_top (tolerance_le₂ n))
    have := ((K n).rename (g n)).excess_hom_eq ((X' n).comap (.sumFst (Fin k)) ⊓ Ω.bases k ι n) ((Ω.P n).E.pow _)
    rw [Hom.map_inf, Hom.map_comap, Lax.map_pow, fixed n (bases n), fixed n (Z := (Ω.P n).E) (cuts n (Ω.arc_subset (w := 0) n))] at this
    simp only [down, PreFactor.rk_down, pow_top, inf_top_eq, this, rk_top, Nat.card_unique, Nat.cast_one]
    grw [← small n, ← add_div]; gcongr
    grw [excess_triangle₄ ((X n).comap _ ⊓ _) ((X' n).comap (.sumFst (Fin k)) ⊓ Ω.bases k ι n), excess_inf_right_le, excess_comap_le₄, excess_le_dist₂ (X n), dist_comm, near' n, add_comm]
  · have m := not_not.1 (mt (away n a) (not_not.2 s))
    rw [fix n a m] at s ⊢
    exact m.resolve_right fun m => off n m s

theorem exists_thin (sat : ∀ n, (K n).Saturated) (fin : ∀ n i, ∃ l, (K n).Has l ((Ω.P n).K i))
    (down : ∀ n t, ∃ t', ∀ {ι : Type} [Finite ι] {X : (Ω.L n).Sub ι}, (K n).thin Ω.S t X → (K n).thin Ω.S t' ((Ω.factor n).down X)) :
    ∃ t : ℕ → List (Letter C), ∀ {ι : Type} [Finite ι] (k) (F : Ω.L'.Sheaf ι), Ω.Λ.cls (fun n => Neutral ⊓ (K n).thin Ω.S (t n)) (Ω.sections k F) := by
  obtain ⟨t, h⟩ := exists_thin_sec K sat fin
  choose t' down using fun n => down n (t n)
  refine ⟨t', mem_sections (Ω.Λ.closed_cls _) fun k Y o => ?_⟩
  obtain ⟨X, e, x⟩ := h k o
  exact ⟨_, e ▸ to_ψ fun n => (x n).1.1, fun n => ⟨neutral_down (fun n => Neutral.inf (Neutral.comap (x n).1.1) (Ω.neutral_bases n)) n,
    down n (Class.inf _ (Class.comap _ (x n).1.2) (x n).2)⟩⟩

end GaussianFoundations.Cat.Completion
