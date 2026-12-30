-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Values

noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ] {ε : ℝ} (Ω : Tower)

/-- Conditions for representatives with fields `lim`, `bdl`, `off`, `small`. See `RiemannRochFamily.Tower.Rep.top`. -/
structure Rep (G : Ω.Seq ι) (Y : Ω.L'.Sub ι) : Prop where
  lim : Ω.Λ.To G Y
  bdl (n) : Bdl (G n)
  off (n) : On Ω.Sᶜ (G n)
  small : Tendsto (fun n => ht (G n) / Ω.c n / Ω.s n) 𝓤ₙ (𝓝 0)

/-- Structure for representatives with fields `J`, `on_S`, `off`. See `RiemannRochFamily.Tower.has_K₀`. -/
structure Locus where
  /-- Field of `Locus` used by `RiemannRochFamily.Tower.Rep.has`, `RiemannRochFamily.Tower.Rep.indep`. -/
  J : Ω.Seq Unit
  on_S (n) : On Ω.S (J n)
  off (n) : On (Ω.P n).baseᶜ (J n)

/-- Construction for representatives used in `RiemannRochFamily.Tower.has_all`, `RiemannRochFamily.Tower.Γ`. -/
@[simps] def all : Ω.Locus := ⟨fun _ => ⊥, by simp, by simp⟩

/-- Construction for representatives used in `RiemannRochFamily.Tower.Has.cut`, `RiemannRochFamily.Tower.Has.gap_le`. -/
@[simps] def along (d : ℕ → Finset ℕ) : Ω.Locus :=
  ⟨fun n => (d n).inf (Ω.P n).I, fun n => Class.finsetInf _ fun i _ => Ω.on_I n i, fun n => Class.finsetInf _ fun i _ => Ω.off_I n i⟩

/-- Construction for representatives used in `RiemannRochFamily.Tower.le_res`, `RiemannRochFamily.Tower.rk_le_res`. -/
@[simps] def point (i : ℕ → ℕ) : Ω.Locus := ⟨fun n => (Ω.P n).I (i n), fun n => Ω.on_I n _, fun n => Ω.off_I n _⟩

/-- Predicate for representatives used in `RiemannRochFamily.Tower.has_K₀`, `RiemannRochFamily.Tower.Rep.has`. -/
def Has (V : Ω.Locus) (X : Ω.Seq ι) (Y : Ω.L'.Sub ι) : Prop := ∃ G, Ω.Rep G Y ∧ Ω.Val X fun n => G n ⊔ (V.J n).pow ι

variable {Ω} {X X' G G' : Ω.Seq ι} {Y Y' : Ω.L'.Sub ι} {V V' V'' : Ω.Locus} {g : Equiv.Perm Site}

theorem exists_move (h : Ω.Λ.To G Y) (o : On Ω.Sᶜ Y) :
    ∃ g : ℕ → Equiv.Perm Site, Ω.Λ.To (fun n => perm (g n) (G n)) Y ∧ ∀ n, On Ω.Sᶜ (perm (g n) (G n)) := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  refine Ω.Λ.exists_move h o l fun f => Set.not_countable_univ (((Ω.countable.union t).union f.countable).mono fun _ _ => ?_)
  grind

theorem exists_rep (o : On Ω.Sᶜ Y) : ∃ G, Ω.Rep G Y := by
  obtain ⟨G, t, b, s⟩ := Ω.Λ.exists_small Y Ω.tendsto_s
  obtain ⟨g, t, o⟩ := exists_move t o
  exact ⟨_, t, by simpa using b, o, by simpa only [ht_perm _ (b _)] using s⟩

theorem exists_best (b : Bdl Y) (o : On Ω.Sᶜ Y) : ∃ G, Ω.Λ.Best G Y ∧ Ω.Rep G Y := by
  obtain ⟨G, h⟩ := Ω.Λ.exists_best b
  obtain ⟨g, t, o⟩ := exists_move h.lim o
  have h : Ω.Λ.Best _ Y := ⟨t, by simpa using h.bdl, by simpa only [ht_perm _ (h.bdl _)] using h.tendsto_ht⟩
  exact ⟨_, h, t, h.bdl, o, h.tendsto_ht.div_atTop Ω.tendsto_s⟩

theorem exists_neutral (s : Ω.Λ.Strict Y) (o : On Ω.Sᶜ Y) : ∃ G, Ω.Rep G Y ∧ ∀ n, Neutral (G n) := by
  obtain ⟨G, t, c⟩ := s
  obtain ⟨g, t, o⟩ := exists_move t o
  have c n := (neutral_perm (g n)).2 (c n)
  exact ⟨_, ⟨t, fun n => (c n).1, o, by simp [(c _).2]⟩, c⟩

theorem off_perm {L : Lin} [World L] {X : L.Sub ι} (o : On Ω.Sᶜ X) (e : ∀ s ∈ Ω.S, g s = s) : On Ω.Sᶜ (perm g X) := by
  simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix e] using On.image o g

namespace Rep

theorem on_lim (h : Ω.Rep G Y) : On Ω.Sᶜ Y := Ω.Λ.on_of_to h.lim h.off
theorem top : Ω.Rep (ι := ι) (fun _ => ⊤) ⊤ := ⟨Ω.Λ.to_top, by simp, by simp, by simp⟩
theorem bot : Ω.Rep (ι := ι) (fun _ => ⊥) ⊥ := ⟨Ω.Λ.to_bot, by simp, by simp, by simp⟩

theorem of_add (h : Ω.Rep G Y) (h' : Ω.Rep G' Y') {H : Ω.Seq κ} {Z} (t : Ω.Λ.To H Z) (b : ∀ n, Bdl (H n)) (o : ∀ n, On Ω.Sᶜ (H n))
    (l : ∀ n, ht (H n) ≤ ht (G n) + ht (G' n)) : Ω.Rep H Z :=
  ⟨t, b, o, squeeze_zero (fun n => div_nonneg (div_nonneg (ht_nonneg (b n)) (Ω.c_pos n).le) (Ω.s_pos n).le)
    (fun n => by have := Ω.c_pos n; have := Ω.s_pos n; grw [l n, add_div, add_div]) (by simpa using h.small.add h'.small)⟩

theorem of_le (h : Ω.Rep G Y) {H : Ω.Seq κ} {Z} (t : Ω.Λ.To H Z) (b : ∀ n, Bdl (H n)) (o : ∀ n, On Ω.Sᶜ (H n))
    (l : ∀ n, ht (H n) ≤ ht (G n)) : Ω.Rep H Z := h.of_add bot t b o (by simpa using l)

theorem sup (h : Ω.Rep G Y) (h' : Ω.Rep G' Y') : Ω.Rep (fun n => G n ⊔ G' n) (Y ⊔ Y') :=
  h.of_add h' (h.lim.sup h'.lim) (fun n => Bdl.sup (h.bdl n) (h'.bdl n)) (fun n => Class.sup _ (h.off n) (h'.off n))
    fun n => ht_sup_le (h.bdl n) (h'.bdl n)

theorem inf (h : Ω.Rep G Y) (h' : Ω.Rep G' Y') : Ω.Rep (fun n => G n ⊓ G' n) (Y ⊓ Y') :=
  h.of_add h' (h.lim.inf h'.lim) (fun n => Bdl.inf (h.bdl n) (h'.bdl n)) (fun n => Class.inf _ (h.off n) (h'.off n))
    fun n => ht_inf_le (h.bdl n) (h'.bdl n)

theorem map (h : Ω.Rep G Y) (f : Mat ι κ) : Ω.Rep (fun n => (G n).map f) (Y.map f) :=
  h.of_le (h.lim.map f) (fun n => Bdl.map (h.bdl n)) (fun n => Class.map _ (h.off n)) fun n => ht_map_le f (h.bdl n)

theorem comap (h : Ω.Rep G Y) (f : Mat κ ι) : Ω.Rep (fun n => (G n).comap f) (Y.comap f) :=
  h.of_le (h.lim.comap f) (fun n => Bdl.comap (h.bdl n)) (fun n => Class.comap _ (h.off n)) fun n => ht_comap_le f (h.bdl n)

protected theorem perm (h : Ω.Rep G Y) (e : ∀ s ∈ Ω.S, g s = s) : Ω.Rep (fun n => perm g (G n)) (perm g Y) :=
  h.of_le (Ω.Λ.to_perm g h.lim) (by simpa using h.bdl) (fun n => off_perm (h.off n) e) fun n => (ht_perm g (h.bdl n)).le

theorem indep (h : Ω.Rep G Y) (V : Ω.Locus) (n) : Indep (G n) (V.J n) := (On.indep_compl (V.on_S n) (h.off n)).symm

theorem has (h : Ω.Rep G Y) (v : Ω.Val X G') (l : ∀ n, G' n ≤ G n ⊔ (V.J n).pow ι) : Ω.Has V X Y :=
  ⟨G, h, v.mono (fun n => Class.sup _ (Ω.off_base (h.off n)) (Class.pow _ (V.off n))) l⟩

end Rep

theorem has_all : Ω.Has Ω.all X Y ↔ ∃ G, Ω.Rep G Y ∧ Ω.Val X G := by simp [Has]

theorem has_K₀ (o : On Ω.Sᶜ Y) : Ω.Has V (fun n => (Ω.P n).K₀.pow ι) Y := (exists_rep o).elim fun _ r => r.has (Ω.val_K₀.pow ι) (by simp)
theorem has_top : Ω.Has (ι := ι) V (fun _ => ⊤) ⊤ := Rep.top.has (G' := fun _ => ⊤) (.of_le (by simp) (by simp) (by simp)) (by simp)

namespace Has

theorem neutral : Ω.Has V X Y → ∀ n, Neutral (X n) := fun ⟨_, _, v⟩ => v.neutral
theorem on_lim : Ω.Has V X Y → On Ω.Sᶜ Y := fun ⟨_, r, _⟩ => r.on_lim

theorem anti (h : Ω.Has V X Y) (c : ∀ n, Neutral (X' n)) (l : ∀ n, X' n ≤ X n) : Ω.Has V X' Y := h.imp fun _ h => ⟨h.1, h.2.anti c l⟩

theorem locus (l : ∀ n, V.J n ≤ V'.J n) : Ω.Has V X Y → Ω.Has V' X Y := fun ⟨_, r, v⟩ => r.has v fun n => by grw [l n]

theorem sup : Ω.Has V X Y → Ω.Has V X' Y' → Ω.Has V (fun n => X n ⊔ X' n) (Y ⊔ Y') := fun ⟨_, r, v⟩ ⟨_, r', v'⟩ =>
  (r.sup r').has (v.sup v') fun n => by order

theorem inf : Ω.Has V X Y → Ω.Has V X' Y' → Ω.Has V (fun n => X n ⊓ X' n) (Y ⊓ Y') := fun ⟨_, r, v⟩ ⟨_, r', v'⟩ =>
  (r.inf r').has (v.inf v') fun n => (inf_sup_pow (r.indep V n) (r'.indep V n)).ge

theorem map (f : Mat ι κ) : Ω.Has V X Y → Ω.Has V (fun n => (X n).map f) (Y.map f) := fun ⟨_, r, v⟩ =>
  (r.map f).has (v.map f) fun n => by grw [Lin.Sub.map_sup, map_le_iff.2 (pow_le_comap _ f)]

theorem comap (f : Mat κ ι) : Ω.Has V X Y → Ω.Has V (fun n => (X n).comap f) (Y.comap f) := fun ⟨_, r, v⟩ =>
  (r.comap f).has (v.comap f) fun n => (comap_sup_pow (r.indep V n) f).le

theorem mono (h : Ω.Has V X Y) (o : On Ω.Sᶜ Y') (l : Y ≤ Y') : Ω.Has V X Y' :=
  (sup_eq_right.2 l ▸ h.sup (has_K₀ o)).anti h.neutral fun _ => le_sup_left

theorem union (l : ∀ n, V.J n ⊓ V'.J n ≤ V''.J n) : Ω.Has V X Y → Ω.Has V' X' Y → Ω.Has V'' (fun n => X n ⊓ X' n) Y := by
  rintro ⟨G, r, v⟩ ⟨G', r', v'⟩
  have r := sup_idem Y ▸ r.sup r'
  refine r.has (v.inf v') fun n => ?_
  grw [← l n, sup_pow_inf (r.indep V n) (r.indep V' n)]; order

protected theorem perm (e : ∀ s ∈ Ω.S, g s = s) : Ω.Has V X Y → Ω.Has V (fun n => perm g (X n)) (perm g Y) := fun ⟨_, r, v⟩ =>
  (r.perm e).has (v.perm (g := fun _ => g) fun n s m => e s (Ω.base_subset n m)) fun n => by simp [On.fixed (V.on_S n) e]

end Has

theorem has_of_approx (f : ∀ n, (Ω.L n).Sub ι → ℝ) (h : ∀ ε > 0, ∃ X Y', dist Y' Y < ε ∧ Ω.Has V X Y' ∧ ∀ᶠ n in 𝓤ₙ, f n (X n) ≤ ε) :
    ∃ X, Ω.Has V X Y ∧ ∀ ε > 0, ∀ᶠ n in 𝓤ₙ, f n (X n) ≤ ε := by
  obtain ⟨H, lim⟩ := Ω.Λ.exists_to Y
  obtain ⟨x, k, q, t, e⟩ := diag (T := fun n => (Ω.L n).Sub ι × (Ω.L n).Sub ι) (q := fun _ x => Neutral x.1 ∧ Bdl x.2 ∧ On Ω.Sᶜ x.2)
    (p := fun k n x => dist x.2 (H n) ≤ stageTolerance k ∧ ht x.2 / Ω.c n / Ω.s n ≤ stageTolerance k ∧ Ω.M n ^ k * Ω.err x.1 (x.2 ⊔ (V.J n).pow ι) ≤ 1 ∧ f n x.1 ≤ stageTolerance k)
    (fun _ => ⟨(⊥, ⊥), by simp⟩) fun k => by
    obtain ⟨X, Y', d, ⟨G, r, v⟩, l⟩ := h _ (tolerance_pos₂ k)
    filter_upwards [(r.lim.tendsto_dist lim).eventually_le_const d, r.small.eventually_le_const (tolerance_pos₂ k), v.negl k, l] with n a b c d
    exact ⟨(X n, G n), ⟨v.neutral n, r.bdl n, r.off n⟩, a, b, c, d⟩
  simp only [eventually_and, forall_and] at e q
  have z := tendsto_tolerance_atTop.comp t
  exact ⟨fun n => (x n).1, ⟨fun n => (x n).2, ⟨lim.congr_dist (squeeze_zero' (by simp) e.1 z), q.2.1, q.2.2,
    squeeze_zero' (.of_forall fun n => div_nonneg (div_nonneg (ht_nonneg (q.2.1 n)) (Ω.c_pos n).le) (Ω.s_pos n).le) e.2.1 z⟩,
    q.1, fun n => Class.sup _ (Ω.off_base (q.2.2 n)) (Class.pow _ (V.off n)), .of_slow t e.2.2.1⟩,
    fun ε p => (e.2.2.2.and (z.eventually_le_const p)).mono fun _ h => h.1.trans h.2⟩

end GaussianFoundations.RiemannRochFamily.Tower
