import GaussianModel.Foundations.ChargedBits.NamesAndMerits
import GaussianModel.Foundations.ChargedBits.OptimalDegree
import GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace GaussianFoundations.TestsBoundedBy.IndexedApproximation
open Lin.Sub Equiv Filter Topology
variable {Γ : Rules}

theorem exists_limit {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (B : I → IndexedApproximation Γ) (err : ∀ ε > 0, ∀ᶠ i in 𝒰, Err (B i).L ε)
    (low : ∀ j, ∃ c, ∀ᶠ i in 𝒰, c ≤ score j (B i)) : ∃ ω : IndexedApproximation Γ, Exact ω.L ∧ ∀ j c, (∀ᶠ i in 𝒰, c ≤ score j (B i)) → c ≤ score j ω := by
  let P := Families.supported fun i => (B i).L
  obtain ⟨K, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 P
  obtain ⟨_, ex, H⟩ := exists_best Λ Families.closed_supported err
  have pg a : P fun i => (B i).graph a := let ⟨I, h⟩ := Γ.exists_on a; ⟨I, I.countable_toSet, fun i => (B i).on_graph h⟩
  have pt {n} (t : Term Γ n) : P fun i => (B i).val t := ⟨_, t.countable, fun i => (B i).on_val t⟩
  have px (r : Name Γ) : P fun i => (B i).X r := pt r.term
  have sym {ι : Type} [Finite ι] g D {X : K.Sub ι} (h : Bd X) : Bd (perm g X) ∧ dg D X ≤ dg D (perm g X) := by
    obtain ⟨X, m, b, rfl, t⟩ := H.best h
    rw [← Λ.lim_perm g m]
    exact H.le (P.perm_mem g m) (fun i => bd_perm g (b i)) (t D) (.of_forall fun i => (degreePerm g D (b i)).ge)
  have : Symmetric K := ⟨fun g _ h => (sym g 0 h).1, fun g D _ h => le_antisymm (by simpa using (sym g⁻¹ D (sym g D h).1).2) (sym g D h).2⟩
  have sends {ι : Type} [Finite ι] {G} {X Y : ∀ i, (B i).L.Sub ι} (g : P G) (x : P X) (y : P Y) (h : ∀ i, Sends (G i) (X i) (Y i)) :
      Sends (Λ.lim G) (Λ.lim X) (Λ.lim Y) := by
    have := Λ.lim_mono (P.inf (P.left g) (P.comap x)) (P.comap y) (.of_forall h)
    rwa [Λ.lim_inf (P.left g) (P.comap x), Λ.lim_left g, Λ.lim_comap _ x, Λ.lim_comap _ y] at this
  have rep := IsRep.lim Λ (fun i => (B i).rep) pg
  let A : Approx Γ :=
    { L := K
      graph a := Λ.lim fun i => (B i).graph a
      rep
      bd_graph a := (rep.isGraph a).of_ends <| (Subring.closure_le (s := {a | ∃ D, Γ.mor a D}) (t := (ends Bd).comap rep.op)).2 (fun a ⟨D, h⟩ => ⟨_, rep.isGraph a,
        (H.le (pg a) (fun i => (B i).bd_graph a) tendsto_const_nhds (.of_forall fun i => (B i).good.mor h)).1⟩) (Γ.mem_closure a)
      on_graph h := Λ.on_lim (pg _) (.of_forall fun i => (B i).on_graph h)
      far X I a h := by
        obtain ⟨X, m, rfl⟩ := Λ.surjective X
        exact m.imp fun S o => ⟨o.1, fun g d => Λ.lim_perm g (pg a) ▸ sends (P.perm_mem g (pg a)) m m fun i => (B i).keeps h (o.2 i) d⟩
      swaps s t X := by
        obtain ⟨X, m, rfl⟩ := Λ.surjective X
        exact Λ.lim_perm _ m ▸ sends (pg _) m (P.perm_mem _ m) fun i => (B i).swaps s t _ }
  have fines c (h : ∀ᶠ i in 𝒰, c ≤ score .first (B i)) (s : Finset ℕ) : ∑ k ∈ s, A.fine k ≤ -c :=
    le_of_tendsto (f := fun i => ∑ k ∈ s, (B i).fine k)
      (tendsto_finsetSum _ fun k _ => ((Λ.lim_comap .inl (pg _) ▸ Λ.tendsto_rk (P.comap (pg _))).const_sub 1).const_mul _)
      (h.mono fun i l => ((B i).good.summable.sum_le_tsum s fun k _ => (B i).fine_nonneg k).trans (le_neg.1 l))
  have names (r : Name Γ) c (h : ∀ᶠ i in 𝒰, c ≤ (B i).degreeRankFunctional r ((B i).X r)) := H.le (D := r.D) (px r) (fun i => (B i).bd_X r)
    (((((tendsto_finsetSum .univ fun b _ => Λ.tendsto_rk (P.inf (pt (r.S b)) (P.comap (f := r.p b) (px r)))).const_mul (r.a : ℝ)).add
      ((Λ.tendsto_rk (px r)).const_mul r.w)).add (((Λ.tendsto_rk (px r)).pow 2).const_mul r.β)).const_sub c)
    (h.mono fun i l => by unfold degreeRankFunctional at l; linarith)
  let ω : IndexedApproximation Γ := ⟨A, ⟨fun h => (H.le (pg _) (fun i => (B i).bd_graph _) tendsto_const_nhds (.of_forall fun i => (B i).good.mor h)).2,
    summable_of_sum_le A.fine_nonneg (fines _ (low _).choose_spec)⟩, fun r => Λ.lim fun i => (B i).X r,
    fun r => (names r _ (low r.stage).choose_spec).1, fun r => Λ.on_lim (px r) (.of_forall fun i => (B i).on_X r)⟩
  have e {n} (t : Term Γ n) : Λ.lim (fun i => (B i).val t) = ω.val t := by
    induction t with
    | bot => exact Λ.lim_bot
    | graph a => exact Λ.lim_comap _ (pg a)
    | inf s t a b => exact (Λ.lim_inf (pt s) (pt t)).trans congr($a ⊓ $b)
    | comap f t a => exact (Λ.lim_comap f (pt t)).trans (congrArg _ a)
    | perm g t a => exact (Λ.lim_perm g (pt t)).trans (congrArg _ a)
    | name => rfl
  refine ⟨ω, ex, ?_⟩
  rintro (_ | r) c h
  · exact le_neg.1 (Real.tsum_le_of_sum_le A.fine_nonneg (fines c h))
  · have := (names r c h).2
    simp only [Λ.lim_inf (pt _) (P.comap (px r)), Λ.lim_comap _ (px r), e] at this
    exact (sub_le_iff_le_add.1 this).trans_eq (by simp only [← add_assoc]; rfl)

theorem exists_final (A : Approx Γ) (good : A.Good) (err : Err A.L 0) :
    ∃ ω : IndexedApproximation Γ, Exact ω.L ∧ Optimal sharp score ω ∧ ∑' k, ω.fine k ≤ ∑' k, A.fine k := by
  classical
  let a : IndexedApproximation Γ := ⟨A, good, fun _ => ⊥, by simp, by simp⟩
  have t : pure a ≤ sharp := le_iInf₂ fun _ p => le_principal_iff.2 (err.mono p.le)
  have := NeBot.mono inferInstance t
  obtain ⟨G, le, _, low, H⟩ := exists_optimal (sharp (Γ := Γ)) score
  have first := low .first (fun _ => a) _ (tendsto_const_pure.mono_right t) (by simp [Stage.not_lt_first]) fun _ => le_rfl
  let C := {p : Stage Γ × ℝ // ∀ᶠ y in G, p.2 ≤ score p.1 y}
  choose B b e using fun i : Finset C × ℕ =>
    (((eventually_all_finset i.1).2 fun p _ => p.2).and (le (eventually_err (Nat.one_div_pos_of_nat (n := i.2))))).exists
  let 𝒰 := Ultrafilter.of (atTop ×ˢ atTop : Filter (Finset C × ℕ))
  have snd : Tendsto Prod.snd 𝒰.toFilter atTop := tendsto_snd.mono_left (Ultrafilter.of_le _)
  have : Unbounded 𝒰.toFilter := ⟨_, snd⟩
  have ev {j c} (h : ∀ᶠ y in G, c ≤ score j y) : ∀ᶠ i in 𝒰, c ≤ score j (B i) :=
    ((tendsto_fst.mono_left (Ultrafilter.of_le _)).eventually_ge_atTop ({⟨(j, c), h⟩} : Finset C)).mono fun i m => b i ⟨(j, c), h⟩ (by simpa using m)
  obtain ⟨ω, ex, h⟩ := exists_limit 𝒰 B
    (fun ε p => ((tendsto_one_div_add_atTop_nhds_zero_nat.comp snd).eventually_le_const p).mono fun i => Err.mono (e i)) (by
      rintro (_ | r); exact ⟨_, ev (first _ (sub_one_lt _))⟩
      obtain ⟨u, t, e, k⟩ := exists_rename r (fun _ => ⊥) (by simp)
      exact ⟨_, ev (low r.stage u 0 t e (fun y => by simp [k, degreeRankFunctional, mul_nonneg, add_nonneg]) _ (sub_one_lt _))⟩)
  exact ⟨ω, ex, H ω fun j c m => h j c (ev m), neg_le_neg_iff.1 (le_of_forall_lt_imp_le_of_dense fun d l => h .first d (ev (first d l)))⟩

end GaussianFoundations.TestsBoundedBy.IndexedApproximation
