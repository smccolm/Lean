-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Representatives

noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ] {r v : ℝ} (Ω : Tower)

/-- Construction for resolutions used in `RiemannRochFamily.Tower.ranks_le`, `RiemannRochFamily.Tower.ranks_nonempty`. -/
def ranks (Y : Ω.L'.Sub ι) : Set ℝ := {r | ∃ i X, Ω.Has (Ω.point i) X Y ∧ ∀ᶠ n in 𝓤ₙ, Ω.cod (X n) ≤ (Nat.card ι - r) * Ω.D n}

/-- `sSup (Ω.ranks Y)`, as used in `RiemannRochFamily.Tower.le_res`, `RiemannRochFamily.Tower.res_le`. -/
def res (Y : Ω.L'.Sub ι) : ℝ := sSup (Ω.ranks Y)

variable {Ω} {X G : Ω.Seq ι} {Y B : Ω.L'.Sub ι} {i : ℕ → ℕ} {d : ℕ → Finset ℕ}

theorem exists_swap {n} (i j) {G : (Ω.L n).Sub ι} (o : On Ω.Sᶜ G) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ (Ω.P n).base, g s = s) ∧ perm g G = G ∧ perm g ((Ω.P n).I i) = (Ω.P n).I j := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  obtain ⟨g, e, e'⟩ := (Ω.P n).alike i j
  have d i : Disjoint ((Ω.P n).base ∪ T) ((Ω.P n).point i) := ((Ω.P n).disjoint i).union_left (disjoint_compl_left.mono l (Ω.point_subset n i))
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ ((Ω.countable.mono (Ω.base_subset n)).union t) (Ω.countable.mono (Ω.point_subset n i)) 1 g (d i)
    (by simpa [e] using d j)
  exact ⟨k, fun s m => a s (.inl m), On.fixed o fun s m => a s (.inr m), (On.congr ((Ω.P n).on_I i) b).trans e'⟩

theorem ranks_le : r ∈ Ω.ranks Y → r ≤ rk Y := by
  rintro ⟨i, X, ⟨G, g, v⟩, l⟩
  refine le_of_forall_pos_le_add fun ε p => ?_
  suffices (Nat.card ι - rk Y) * (1 - 0) ≤ Nat.card ι - r + ε by linarith
  refine le_of_tendsto ((g.lim.tendsto_rk.const_sub _).mul (tendsto_tolerance.const_sub 1)) ?_
  filter_upwards [l, v.negl.le_D p] with n l e
  have := Ω.le_cod (v.neutral n) (On.indep_compl (Class.sup _ (Ω.on_R n) (Ω.on_I n (i n))) (g.off n)).symm
    ((mul_assoc ..).ge.trans ((Ω.P n).le_hull_I (i n)))
  exact le_of_mul_le_mul_left (by rw [point_J] at e; linarith) (Ω.D_pos n)

theorem le_res (h : Ω.Has (Ω.point i) X Y) (l : ∀ᶠ n in 𝓤ₙ, Ω.cod (X n) ≤ (Nat.card ι - r) * Ω.D n) : r ≤ Ω.res Y :=
  le_csSup ⟨_, fun _ => ranks_le⟩ ⟨i, X, h, l⟩

theorem Has.lt_cod (h : Ω.Has (Ω.point i) X Y) (l : Ω.res Y < r) : ∀ᶠ n in 𝓤ₙ, (Nat.card ι - r) * Ω.D n < Ω.cod (X n) := by
  simpa using Ultrafilter.eventually_not.2 (mt (le_res h) l.not_ge)

variable (Ω) in
theorem cod_K (n i) : Ω.cod ((Ω.P n).K i) ≤ Ω.D n * (1 + stageTolerance n / Ω.s n) := by
  rw [cod, div_le_iff₀' (Ω.u_pos n), ← mul_assoc]; simpa using (Ω.P n).rk_K i

variable (Ω) in
theorem cod_K_le (n i) : Ω.cod ((Ω.P n).K i) ≤ Ω.D n * (1 + stageTolerance n) := by
  have := Ω.D_pos n
  grw [cod_K, div_le_self (tolerance_pos₂ n).le (Ω.one_le_s n)]

theorem ranks_nonempty (o : On Ω.Sᶜ Y) : (Ω.ranks Y).Nonempty := by
  obtain ⟨G, g⟩ := exists_rep o
  refine ⟨-Nat.card ι, 0, _, g.has ((Ω.val_K 0).pow ι) fun _ => le_sup_right, .of_forall fun n => ?_⟩
  have := Ω.D_pos n
  grw [cod_pow, cod_K_le, tolerance_le₂]; linarith

theorem res_le (o : On Ω.Sᶜ Y) : Ω.res Y ≤ rk Y := csSup_le (ranks_nonempty o) fun _ => ranks_le

theorem exists_of_lt_res (o : On Ω.Sᶜ Y) (l : r < Ω.res Y) : ∃ (G : Ω.Seq ι) (K : ∀ n, ℕ → (Ω.L n).Sub ι), Ω.Rep G Y ∧
    (∀ i : ℕ → ℕ, Ω.Val (fun n => K n (i n)) fun n => G n ⊔ ((Ω.P n).I (i n)).pow ι) ∧ ∀ᶠ n in 𝓤ₙ, ∀ i, Ω.cod (K n i) ≤ (Nat.card ι - r) * Ω.D n := by
  obtain ⟨r', ⟨i, X, ⟨G, h, v⟩, e⟩, l⟩ := exists_lt_of_lt_csSup (ranks_nonempty o) l
  choose g a b c using fun n j => exists_swap (i n) j (h.off n)
  refine ⟨G, fun n j => perm (g n j) (X n), h, fun j => by simpa [b, c] using v.perm fun n => a n (j n), e.mono fun n e j => ?_⟩
  have := Ω.D_pos n
  grw [cod_perm, e, l]

theorem degree_le (t : Tendsto (fun n => (d n).card * Ω.D n) 𝓤ₙ (𝓝 v)) : ∀ᶠ n in 𝓤ₙ, (d n).card * Ω.D n ≤ 2 * Ω.s n := by
  filter_upwards [t.eventually_le_const (lt_add_one v), Ω.tendsto_s.eventually_ge_atTop ((v + 1) / 2)] with n _ _; linarith

theorem Has.gap_le {K : ∀ n, ℕ → (Ω.L n).Sub ι} {b : ℝ} (h : Ω.Has (Ω.along d) X Y) (k : ∀ i, Ω.Has (Ω.point i) (fun n => K n (i n)) B) (l : B ≤ Y)
    (e : ∀ᶠ n in 𝓤ₙ, ∀ i, Ω.cod (K n i) ≤ (Nat.card ι - b) * Ω.D n) (t : Tendsto (fun n => (d n).card * Ω.D n) 𝓤ₙ (𝓝 v))
    (p : v * (Ω.res Y - b) < r) : ∀ᶠ n in 𝓤ₙ, Ω.gap (X n) ((d n).inf (K n)) ≤ r := by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 p) v
  have : ∀ n, ∃ i, (d n).Nonempty → i ∈ d n ∧ ∀ j ∈ d n, Ω.gap (X n) (K n j) ≤ Ω.gap (X n) (K n i) := fun n => by
    by_cases e : (d n).Nonempty
    exacts [((d n).exists_max_image _ e).imp fun _ h _ => h, ⟨0, fun h => (e h).elim⟩]
  choose i w using this
  have worst : Ω.Has (Ω.point i) (fun n => if (d n).Nonempty then X n else ⊥) Y := by
    obtain ⟨G, g, v⟩ := h
    refine g.has ((v.inf (.of_le (X := fun n => if (d n).Nonempty then ⊤ else ⊥) (fun _ => by split <;> simp) (fun _ => by split <;> simp)
      fun _ => le_rfl)).anti (fun n => by split <;> simp [v.neutral]) fun _ => by split <;> simp) fun n => ?_
    split
    · grw [inf_le_left, along_J, Finset.inf_le (w n ‹_›).1, point_J]
    · simp
  filter_upwards [e, (sup_eq_left.2 l ▸ worst.sup (k i)).lt_cod (lt_add_of_pos_right _ p),
    (t.mul_const (Ω.res Y - b + ε)).eventually_le_const (u := r) (by linarith)] with n e a b
  obtain z | z := (d n).eq_empty_or_nonempty
  · simpa [z, gap, exc] using b
  rw [ite_eq_left z] at a
  grw [gap_finsetInf, Finset.sum_le_card_nsmul _ _ _ (w n z).2, ← b, nsmul_eq_mul, mul_assoc, gap_eq_sup]
  gcongr; linarith [e (i n)]

theorem Has.cut (h : Ω.Has (Ω.along d) X Y) (o : On Ω.Sᶜ B) (l : B ≤ Y) (t : Tendsto (fun n => (d n).card * Ω.D n) 𝓤ₙ (𝓝 v))
    (p : v * (Ω.res Y - Ω.res B) < r) : ∃ X', Ω.Has (Ω.along d) X' B ∧ ∀ᶠ n in 𝓤ₙ, Ω.gap (X n) (X' n) ≤ r := by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 p) v
  obtain ⟨G, K, g, k, e⟩ := exists_of_lt_res o (sub_lt_self _ p)
  exact ⟨_, g.has (Val.finsetInf (X := K) (G := fun n j => G n ⊔ ((Ω.P n).I j).pow ι) k (degree_le t))
    fun n => (sup_pow_finsetInf fun j => g.indep (Ω.point fun _ => j) n).ge, h.gap_le (fun i => ⟨G, g, k i⟩) l e t (by linarith)⟩

theorem Has.near_zero (h : Ω.Has (Ω.along d) X ⊥) (t : Tendsto (fun n => (d n).card * Ω.D n) 𝓤ₙ (𝓝 v)) :
    Ω.Near X fun n => ((d n).inf (Ω.P n).K).pow ι := tendsto_zero (fun _ => Ω.gap_nonneg ..) fun r p => by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p v
  have : 0 ≤ v := ge_of_tendsto' t fun n => mul_nonneg (by simp) (Ω.D_pos n).le
  simp only [pow_finsetInf]
  refine h.gap_le (b := -ε) (fun i => Rep.bot.has ((Ω.val_K i).pow ι) fun _ => le_sup_right) le_rfl ?_ t (by grw [res_le h.on_lim]; simpa)
  filter_upwards [(tendsto_tolerance.const_mul (Nat.card ι : ℝ)).eventually_le_const (u := ε) (by simpa)] with n e i
  grw [cod_pow, cod_K_le]; nlinarith [Ω.D_pos n]

theorem res_fibre (f : Mat ι κ) {Z : Ω.L'.Sub κ} (o : On Ω.Sᶜ Y) (o' : On Ω.Sᶜ Z) :
    Ω.res Y + Ω.res Z ≤ Ω.res (Y ⊓ Z.comap f) + Ω.res (Y.map f ⊔ Z) := le_of_forall_pos_le_add fun ε p => by
  have p : 0 < ε / 4 := by positivity
  obtain ⟨G, K, g, k, e⟩ := exists_of_lt_res o (sub_lt_self _ p)
  obtain ⟨G', K', g', k', e'⟩ := exists_of_lt_res o' (sub_lt_self _ p)
  have h : Ω.Has (Ω.point 0) (K · 0) Y := ⟨G, g, k 0⟩
  have h' : Ω.Has (Ω.point 0) (K' · 0) Z := ⟨G', g', k' 0⟩
  obtain ⟨n, ⟨e, e'⟩, a, b⟩ := ((e.and e').and (((h.inf (h'.comap f)).lt_cod (lt_add_of_pos_right _ p)).and
    (((h.map f).sup h').lt_cod (lt_add_of_pos_right _ p)))).exists
  have : Ω.cod (K n 0 ⊓ (K' n 0).comap f) + Ω.cod ((K n 0).map f ⊔ K' n 0) = Ω.cod (K n 0) + Ω.cod (K' n 0) := by
    unfold cod; linear_combination -rk_fibre f (K n 0) (K' n 0) / Ω.u n
  exact le_of_mul_le_mul_left (by linarith [e 0, e' 0]) (Ω.D_pos n)

theorem rk_le_res {a : ℕ → ℝ} (h : Ω.Has (Ω.point i) X Y) (t : Tendsto a 𝓤ₙ (𝓝 (Nat.card ι - rk Y))) (l : ∀ᶠ n in 𝓤ₙ, Ω.cod (X n) ≤ a n * Ω.D n) :
    rk Y ≤ Ω.res Y := le_of_forall_lt_imp_le_of_dense fun r p => le_res h <| by
  filter_upwards [l, t.eventually_le_const (sub_lt_sub_left p _)] with n l e
  exact l.trans (mul_le_mul_of_nonneg_right e (Ω.D_pos n).le)

variable (Ω) in
/-- Construction for resolutions used in `RiemannRochFamily.Tower.res_eq`, `RiemannRochFamily.Tower.resolved_perm`. -/
def Resolved : Class Ω.L' :=
  let Mem {ι : Type} [Finite ι] (Y : Ω.L'.Sub ι) := On Ω.Sᶜ Y ∧ rk Y ≤ Ω.res Y
  have top {ι : Type} [Finite ι] : Mem (⊤ : Ω.L'.Sub ι) := ⟨by simp, le_res (i := 0) has_top (by simp)⟩
  have bot {ι : Type} [Finite ι] : Mem (⊥ : Ω.L'.Sub ι) := ⟨by simp, rk_le_res (i := 0) (Rep.bot.has ((Ω.val_K 0).pow ι) fun _ => le_sup_right)
    (by simpa using (tendsto_tolerance.const_add 1).const_mul (Nat.card ι : ℝ)) (.of_forall fun n => by grw [cod_pow, cod_K_le]; linarith)⟩
  have fibre {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y Z} (h : Mem Y) (h' : Mem Z) : Mem (Y ⊓ Z.comap f) ∧ Mem (Y.map f ⊔ Z) := by
    have o := Class.inf _ h.1 (Class.comap (f := f) _ h'.1)
    have o' := Class.sup _ (Class.map (f := f) _ h.1) h'.1
    refine ⟨⟨o, ?_⟩, o', ?_⟩ <;> linarith [res_le o, res_le o', res_fibre f h.1 h'.1, rk_fibre f Y Z, h.2, h'.2]
  { Mem, top
    inf := fun h h' => by simpa using (fibre 1 h h').1
    map := fun {_ _ _ _ f _} h => by simpa using (fibre f h bot).2
    comap := fun {_ _ _ _ f _} h => by simpa using (fibre f top h).1 }

theorem res_eq (h : Ω.Resolved Y) : Ω.res Y = rk Y := (res_le h.1).antisymm h.2

theorem resolved_of_approx (m : ∀ ε > 0, ∃ Z, On Ω.Sᶜ Z ∧ dist Z Y < ε ∧ rk Y - ε < Ω.res Z) : Ω.Resolved Y := by
  obtain ⟨X, h, e⟩ := has_of_approx (Y := Y) (V := Ω.point 0) (fun n X => Ω.cod X / Ω.D n - (Nat.card ι - rk Y)) fun ε p => by
    obtain ⟨Z, o, d, l⟩ := m ε p
    obtain ⟨G, K, g, k, e⟩ := exists_of_lt_res o l
    exact ⟨(K · 0), Z, d, ⟨G, g, k 0⟩, e.mono fun n e => by linarith [(div_le_iff₀ (Ω.D_pos n)).2 (e 0)]⟩
  exact ⟨h.on_lim, le_of_forall_lt_imp_le_of_dense fun r p => le_res h <| (e _ (sub_pos.2 p)).mono fun n e =>
    (div_le_iff₀ (Ω.D_pos n)).1 (by linarith)⟩

theorem closed_resolved : Ω.Resolved.Closed := fun _ _ => isClosed_of_closure_subset fun Y m => resolved_of_approx fun ε p =>
  (Metric.mem_closure_iff.1 m ε p).imp fun Z ⟨z, d⟩ => ⟨z.1, by rwa [dist_comm], by linarith [z.2, le_of_abs_le (abs_rk_sub_le Y Z)]⟩

theorem resolved_perm {g : Equiv.Perm Site} (f : ∀ s ∈ Ω.S, g s = s) (h : Ω.Resolved Y) : Ω.Resolved (perm g Y) :=
  ⟨off_perm h.1 f, (Emb.rk_eq ..).le.trans <| h.2.trans <| csSup_le (ranks_nonempty h.1) fun _ ⟨_, _, v, e⟩ => le_res (v.perm f) (by simpa using e)⟩

theorem resolved_strict (s : Ω.Λ.Strict Y) (o : On Ω.Sᶜ Y) : Ω.Resolved Y := by
  obtain ⟨G, g, c⟩ := exists_neutral s o
  refine ⟨o, rk_le_res (i := 0) ⟨G, g, (Val.of_le c (fun n => Ω.off_base (g.off n)) fun _ => le_rfl).sup ((Ω.val_K 0).pow ι)⟩
    (by simpa using (g.lim.tendsto_rk.const_sub (Nat.card ι : ℝ)).mul (tendsto_tolerance.const_add 1)) (.of_forall fun n => ?_)⟩
  convert mul_le_mul_of_nonneg_left (Ω.cod_K_le n 0) (sub_nonneg.2 (rk_le_card (G n))) using 1
  · simp [cod, rk_sup_pow (On.indep_compl (Ω.on_K n 0) (g.off n)).symm]; ring
  · ring

theorem resolved_member {A : Ω.Seq Unit} {Y} {g : Equiv.Perm Site} {C : ℝ} (t : Ω.Λ.To A Y) (o : ∀ n, On Ω.Sᶜ (perm g (A n)))
    (l : ∀ n, ht (A n) / Ω.c n ≤ C) (h : ∀ᶠ n in 𝓤ₙ, (Ω.P n).Resolves (A n)) : Ω.Resolved (perm g Y) := by
  have : ∀ n, ∃ B X, Bdl B ∧ On Ω.Sᶜ B ∧ Neutral X ∧ ((Ω.P n).Resolves (A n) → dist B (perm g (A n)) ≤ stageTolerance n ∧ ht B ≤ ht (A n) ∧
      1 - rk X ≤ Ω.u n * Ω.D n * (1 - rk (A n) + stageTolerance n) ∧ Ω.M n ^ n * (Ω.P n).price * exc X ((Ω.P n).R ⊔ ((Ω.P n).I 0 ⊔ B)) ≤ Ω.u n) := fun n => by
    by_cases h : (Ω.P n).Resolves (A n)
    · obtain ⟨B, X, b, on, d, l, c, r, e⟩ := h g (On.mono (o n) (Set.compl_subset_compl.2 (Ω.subset n)))
      exact ⟨B, X, b, on _ (o n), c, fun _ => ⟨d, l, r, by rwa [← sup_assoc]⟩⟩
    · exact ⟨⊥, ⊥, by simp [h]⟩
  choose B X b o c e using this
  replace e := h.mono e
  simp only [eventually_and] at e
  have r : Ω.Rep B (perm g Y) := ⟨(Ω.Λ.to_perm g t).congr_dist (squeeze_zero' (by simp) e.1 tendsto_tolerance), b, o,
    squeeze_zero' (.of_forall fun n => div_nonneg (div_nonneg (ht_nonneg (b n)) (Ω.c_pos n).le) (Ω.s_pos n).le)
      (e.2.1.mono fun n e => by have := Ω.c_pos n; have := Ω.s_pos n; grw [e, l n]) (Ω.tendsto_s.const_div_atTop C)⟩
  have v : Ω.Val X fun n => (Ω.P n).I 0 ⊔ B n := ⟨c, fun n => Class.sup _ (Ω.off_I n 0) (Ω.off_base (o n)), Ω.negl_err_of_eventually_le e.2.2.2⟩
  refine ⟨r.on_lim, rk_le_res (i := 0) (r.has v (by simp)) (by simpa using (t.tendsto_rk.const_sub 1).add tendsto_tolerance) (e.2.2.1.mono fun n e => ?_)⟩
  rw [cod, div_le_iff₀ (Ω.u_pos n), Nat.card_unique]; push_cast; linarith

end GaussianFoundations.RiemannRochFamily.Tower
