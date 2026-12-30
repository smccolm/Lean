-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.NearlyNonpositiveDegrees
import GaussianModel.Foundations.Ultralimits.Completeness

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Filter Topology
variable {𝒟 : Divisors} {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] [∀ i, Deg 𝒟 (L i)]
  {K : Lin} [Ranked K] {P : Families L} (Λ : UltraOn 𝒰 P K)

/-- Predicate for optimal degree used in `TestsBoundedBy.closed_reaches`. -/
def Reaches (Y : K.Sub ι) (c : ℝ) : Prop := ∃ X, P X ∧ (∀ i, Bd (X i)) ∧ Λ.lim X = Y ∧ ∀ d < c, ∀ᶠ i in 𝒰, d < dg (fun _ => 0) (X i)

theorem closed_reaches [Unbounded (𝒰 : Filter I)] (cl : P.Closed 𝒰) : IsClosed {p : K.Sub ι × ℝ | Reaches Λ p.1 p.2} := by
  refine IsSeqClosed.isClosed fun p q h t => ?_
  choose X m b e h using h
  obtain ⟨k, tk, H⟩ := exists_slow (l := 𝒰) (p := fun n i => (p n).2 - 1 / (n + 1) < dg (fun _ => 0) (X n i) ∧
      ∀ l ∈ Finset.Iic n, dist (X n i) (X l i) < dist (p n).1 (p l).1 + 1 / (n + 1)) fun n =>
    (h n _ (sub_lt_self _ (by positivity))).and ((eventually_all_finset _).2 fun l _ =>
      (Λ.tendsto_dist (m n) (m l)).eventually_lt_const (by rw [e, e]; exact lt_add_of_pos_right _ (by positivity)))
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have near l ε (lt : dist q.1 (p l).1 < ε) : ∀ᶠ i in 𝒰, dist (X (k i) i) (X l i) ≤ ε := by
    filter_upwards [H, tk.eventually_ge_atTop l,
      (((t.fst_nhds.dist (tendsto_const_nhds (x := (p l).1))).add z).comp tk).eventually_lt_const ((add_zero _).trans_lt lt)] with i a b c
    exact (((a _ le_rfl).2 l (by simpa)).trans c).le
  have M := cl X k m fun ε l => ((Metric.tendsto_nhds.1 t.fst_nhds ε l).exists).imp fun n d => near n ε (by rwa [dist_comm])
  refine ⟨_, M, fun i => b _ _, ?_, fun d l => ?_⟩
  · simpa using le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist t.fst_nhds) (tendsto_const_nhds.dist t.fst_nhds) fun l =>
      le_of_forall_gt_imp_ge_of_dense fun ε lt => le_of_tendsto (e l ▸ Λ.tendsto_dist M (m l)) (near l ε lt)
  · filter_upwards [H, ((t.snd_nhds.sub z).comp tk).eventually_const_lt (l.trans_eq (sub_zero _).symm)] with i a c
    exact c.trans (a _ le_rfl).1

/-- Conditions for optimal degree with fields `best`, `le`. See `TestsBoundedBy.exists_best`. -/
structure IsBest [Deg 𝒟 K] : Prop where
  best {ι : Type} [Finite ι] {Y : K.Sub ι} : Bd Y →
    ∃ X, P X ∧ (∀ i, Bd (X i)) ∧ Λ.lim X = Y ∧ ∀ D, Tendsto (fun i => dg D (X i)) 𝒰 (𝓝 (dg D Y))
  le {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} {D u c} : P X → (∀ i, Bd (X i)) → Tendsto u 𝒰 (𝓝 c) → (∀ᶠ i in 𝒰, u i ≤ dg D (X i)) →
    Bd (Λ.lim X) ∧ c ≤ dg D (Λ.lim X)

theorem exists_tendsto {u : I → ℝ} {a b : ℝ} (h : ∀ᶠ i in 𝒰, a ≤ u i ∧ u i ≤ b) : ∃ c, Tendsto u 𝒰 (𝓝 c) :=
  (isCompact_Icc.ultrafilter_le_nhds' (𝒰.map u) h).imp fun _ => And.right

theorem exists_best [Unbounded (𝒰 : Filter I)] (cl : P.Closed 𝒰) (err : ∀ ε > 0, ∀ᶠ i in 𝒰, Err (L i) ε) :
    ∃ _ : Deg 𝒟 K, Exact K ∧ IsBest Λ := by
  have neg {ι : Type} [Finite ι] {Y : K.Sub ι} {c} : Reaches Λ Y c → c ≤ 0 := fun ⟨X, _, b, _, h⟩ => not_lt.1 fun p => by
    obtain ⟨ε, q, l⟩ := exists_pos_mul_lt p (Nat.card ι)
    obtain ⟨i, x, y⟩ := ((h _ l).and (err ε q)).exists
    nlinarith [y (b i), rk_le_card (X i)]
  have key {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ d : (ι → 𝒟.group) → ℝ, (∃ c, Reaches Λ Y c) →
      (∀ c, Reaches Λ Y c → c ≤ d fun _ => 0) ∧ ∃ X, P X ∧ (∀ i, Bd (X i)) ∧ Λ.lim X = Y ∧ ∀ D, Tendsto (fun i => dg D (X i)) 𝒰 (𝓝 (d D)) := by
    by_cases ne : ∃ c, Reaches Λ Y c; swap; exact ⟨0, fun h => (ne h).elim⟩
    obtain ⟨c, ⟨X, m, b, e, h⟩, u⟩ : ∃ c, IsGreatest {c | Reaches Λ Y c} c :=
      ⟨_, ((closed_reaches Λ cl).preimage (Continuous.prodMk_right Y)).isGreatest_csSup ne ⟨0, fun _ => neg⟩⟩
    have t : Tendsto (fun i => dg (fun _ => 0) (X i)) 𝒰 (𝓝 c) := tendsto_order.2 ⟨h, fun d l => by_contra fun x =>
      l.not_ge (u ⟨X, m, b, e, fun _ l => (𝒰.eventually_not.2 x).mono fun _ y => l.trans_le (not_lt.1 y)⟩)⟩
    have v D : ∃ d, Tendsto (fun i => dg D (X i)) 𝒰 (𝓝 d) := by
      obtain ⟨v, s⟩ := exists_tendsto (𝒰 := 𝒰) (.of_forall fun i => abs_le.1 ((subDegree_lipschitz D (b i) Bd.bot).trans
        (mul_le_mul_of_nonneg_left ((dist_bot _).trans_le (rk_le_card _)) (spread_nonneg D))))
      exact ⟨_, by simpa using s.add t⟩
    choose d s using v
    exact ⟨d, fun _ => ⟨tendsto_nhds_unique t (s _) ▸ u, X, m, b, e, s⟩⟩
  choose d H using @key
  have le {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} {D u c} (m : P X) (b : ∀ i, Bd (X i)) (t : Tendsto u 𝒰 (𝓝 c))
      (l : ∀ᶠ i in 𝒰, u i ≤ dg D (X i)) : (∃ c, Reaches Λ (Λ.lim X) c) ∧ c ≤ d (Λ.lim X) D := by
    have r {Z : ∀ i, (L i).Sub ι} {v} (m' : P Z) (b' : ∀ i, Bd (Z i)) (s : Tendsto (fun i => dg D (Z i) - dg (fun _ => 0) (Z i)) 𝒰 (𝓝 v)) :
        Reaches Λ (Λ.lim X) (c - v - spread D * dist (Λ.lim X) (Λ.lim Z)) := ⟨X, m, b, rfl, fun _ lt => by
      filter_upwards [l, ((t.sub s).sub ((Λ.tendsto_dist m m').const_mul _)).eventually_const_lt lt] with i x y
      linarith [(abs_le.1 (subDegree_lipschitz D (b i) (b' i))).2]⟩
    have ne : ∃ c, Reaches Λ (Λ.lim X) c := ⟨_, r (v := 0) P.bot (by simp) (by simp)⟩
    obtain ⟨u, Z, m', b', e, s⟩ := H _ ne
    have := u _ (r m' b' ((s _).sub (s _)))
    rw [e, dist_self] at this; exact ⟨ne, by linarith⟩
  have fibre {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {D E X Z} (i : f.Integral D E) (x : ∃ c, Reaches Λ X c) (z : ∃ c, Reaches Λ Z c) :
      (∃ c, Reaches Λ (X ⊓ Z.comap f) c) ∧ (∃ c, Reaches Λ (X.map f ⊔ Z) c) ∧ d X D + d Z E ≤ d (X ⊓ Z.comap f) D + d (X.map f ⊔ Z) E := by
    obtain ⟨-, X, m, b, rfl, s⟩ := H _ x
    obtain ⟨-, Z, m', b', rfl, t⟩ := H _ z
    have p n := Bd.inf (b n) (Bd.comap (f := f) (b' n))
    have q n := Bd.sup (Bd.map (f := f) (b n)) (b' n)
    obtain ⟨c, u⟩ : ∃ c, Tendsto (fun n => dg D (X n ⊓ (Z n).comap f)) 𝒰 (𝓝 c) := by
      apply exists_tendsto (a := d (Λ.lim X) D + d (Λ.lim Z) E - 1 - (spread E + 1) * Nat.card κ) (b := (spread D + 1) * Nat.card ι)
      filter_upwards [err 1 one_pos, ((s D).add (t E)).eventually_const_lt (sub_one_lt _)] with n e l
      exact ⟨by linarith [e.subDegree_le_spread_mul_card E (q n), degree_fibre i (b n) (b' n)], e.subDegree_le_spread_mul_card D (p n)⟩
    have x := le (D := D) (P.inf m (P.comap m')) p u (by simp)
    have y := le (D := E) (P.sup (P.map m) m') q (((s D).add (t E)).sub u) (.of_forall fun n => by linarith [degree_fibre i (b n) (b' n)])
    rw [Λ.lim_inf m (P.comap m'), Λ.lim_comap _ m'] at x
    rw [Λ.lim_sup (P.map m) m', Λ.lim_map _ m] at y
    exact ⟨x.1, y.1, by linarith [x.2, y.2]⟩
  have top {ι : Type} [Finite ι] : Reaches Λ (⊤ : K.Sub ι) 0 := ⟨_, P.top, by simp +contextual⟩
  have bot {ι : Type} [Finite ι] : Reaches Λ (⊥ : K.Sub ι) 0 := ⟨_, P.bot, by simp +contextual⟩
  have iff {ι : Type} [Finite ι] {Y : K.Sub ι} {c} : (∃ c, Reaches Λ Y c) ∧ c ≤ d Y (fun _ => 0) ↔ Reaches Λ Y c :=
    ⟨fun ⟨h, l⟩ => let ⟨X, m, b, e, t⟩ := (H _ h).2; ⟨X, m, b, e, fun _ lt => (t _).eventually_const_lt (lt.trans_le l)⟩,
      fun h => ⟨⟨_, h⟩, (H _ ⟨_, h⟩).1 _ h⟩⟩
  refine ⟨⟨⟨fun Y => ∃ c, Reaches Λ Y c, ⟨_, top⟩, fun x z => by simpa using (fibre (.const 1 0) x z).1,
    fun x => by simpa using (fibre (.const _ 0) x ⟨_, bot⟩).2.1, fun z => by simpa using (fibre (.const _ 0) ⟨_, top⟩ z).1⟩,
    fun D Y => d Y D, fun D => ?_, (neg (iff.1 ⟨⟨_, top⟩, le_rfl⟩)).antisymm (iff.2 top).2, fun i x z => (fibre i x z).2.2,
    fun D E Y h => ?_, fun F D E U V Y u v z h => ?_⟩, @Exact.mk _ _ _ (_) (Λ.complete cl) (fun h => (neg (iff.1 ⟨h, le_rfl⟩)).trans (by simp)) fun c => ?_,
    @IsBest.mk _ _ _ _ _ _ _ _ _ Λ (_) (fun h => (H _ h).2) le⟩
  · obtain ⟨-, X, m, b, e, t⟩ := H _ ⟨_, bot (ι := ‹Type›)⟩
    have := le_of_tendsto_of_tendsto' ((t D).sub (t _)).abs ((Λ.tendsto_rk m).const_mul (spread D)) fun i => by
      simpa using subDegree_lipschitz D (b i) Bd.bot
    simpa [e, (neg (iff.1 ⟨⟨_, bot⟩, le_rfl⟩)).antisymm (iff.2 bot).2] using this
  · obtain ⟨-, X, m, b, rfl, t⟩ := H _ h
    exact tendsto_nhds_unique ((t _).congr fun i => degreeAdd D E (b i)) ((t _).add ((Λ.tendsto_rk m).mul_const _))
  · obtain ⟨-, X, m, b, rfl, t⟩ := H _ h
    exact tendsto_nhds_unique (((t _).add (t _)).congr fun i => degree_local F u v z (b i)) ((t _).add (t _))
  · convert (closed_reaches Λ cl).preimage (Continuous.prodMk_left c); exact Set.ext fun _ => iff

end GaussianFoundations.TestsBoundedBy
