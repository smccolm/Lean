-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.OptimalRepresentatives
import GaussianModel.Foundations.Sites.PermutationStableClasses
import GaussianModel.Foundations.Slopes.Degree

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Equiv
variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin} {S T A F : Set Site}
  {X X' : ∀ n, (L n).Sub ι} {Y Y' : L'.Sub ι} [∀ n, Sited (L n)]

namespace Limit

theorem exists_into (hT : T.Countable) (hA : A.Countable) (hF : (F \ T).Infinite) :
    ∃ g : Perm Site, (∀ s ∈ T, g s = s) ∧ g '' A ⊆ A ∩ T ∪ F := by
  classical
  obtain ⟨k, hk⟩ := Set.countable_iff_exists_injOn.1 hA
  obtain ⟨u, i, m⟩ : ∃ u : ℕ → Site, u.Injective ∧ ∀ n, u n ∈ F ∧ u n ∉ T :=
    ⟨fun n => hF.natEmbedding _ n, Subtype.val_injective.comp (hF.natEmbedding _).injective, fun n => (hF.natEmbedding _ n).2⟩
  obtain ⟨g, h⟩ := Site.exists_extend (hT.union hA) (f := fun s => if s ∈ T then s else u (k s)) fun s hs t ht e => by
    have := @hk s; have := m (k s); have := m (k t); grind
  exact ⟨g, by grind, by rintro _ ⟨s, a, rfl⟩; have := m (k s); grind⟩

theorem exists_infinite (hT : T.Countable) : ∃ F : Set Site, F.Countable ∧ F.Infinite ∧ Disjoint F T :=
  let ⟨u, i, h⟩ := Site.exists_new ℕ hT
  ⟨_, Set.countable_range u, Set.infinite_range_of_injective i, by simpa [Set.disjoint_left] using h⟩

theorem exists_gather (hT : T.Countable) (h : ∀ n, On S (X n)) : ∃ (g : I → Perm Site) (F : Set Site),
    (∀ n, ∀ s ∈ T, g n s = s) ∧ F.Countable ∧ F ∩ T ⊆ S ∧ ∀ n, On F (perm (g n) (X n)) := by
  obtain ⟨F, f, i, d⟩ := exists_infinite hT
  choose A s a o using fun n => On.exists_countable (h n)
  choose g e m using fun n => exists_into hT (a n) (F := F) (by rwa [d.sdiff_eq_left])
  exact ⟨g, S ∩ T ∪ F, e, (hT.mono Set.inter_subset_right).union f, by grind,
    fun n => On.mono (On.image (o n) _) ((m n).trans (by gcongr; exact s n))⟩

end Limit

variable [∀ n, Degrees (L n)] [Sited L'] [Degrees L'] (Λ : EquivariantLimit 𝒰 L c L')

protected theorem Tame.perm [∀ n, Invariant (L n)] (h : Tame 𝒰 c X) (g : I → Perm Site) : Tame 𝒰 c fun n => perm (g n) (X n) :=
  fun ε e => (h ε e).imp fun _ h => h.mono fun n ⟨Z, b, h⟩ => ⟨perm (g n) Z, by simpa [ht_perm, b] using h⟩

namespace EquivariantLimit

theorem eventually_perm (Y : L'.Sub ι) :
    ∀ᶠ T in Site.large, ∀ {X} {g : I → Perm Site}, Λ.To X Y → (∀ n, ∀ s ∈ T, g n s = s) → Λ.To (fun n => perm (g n) (X n)) Y := by
  obtain ⟨Z, S, t, s, o⟩ := Λ.exists_to_on Y
  filter_upwards [Site.eventually_subset s] with T l X g h f
  exact t.congr_dist ((h.dist_zero t).congr fun n => by rw [← (perm (g n)).dist_eq, On.fixed (o n) fun s m => f n s (l m)])

theorem on_of_to (h : Λ.To X Y) (o : ∀ n, On S (X n)) : On S Y := by
  obtain ⟨T, t, e, y⟩ := Site.exists_large ((Λ.eventually_perm Y).and (eventually_on Y))
  obtain ⟨g, F, f, k, l, o⟩ := Limit.exists_gather t o
  exact On.mono (On.inter ((on_iff k).2 fun p q => (Λ.to_perm p (e h f)).unique (by simpa only [On.fixed (o _) q] using e h f)) y) l

theorem exists_move (h : Λ.To X Y) (o : On S Y) (l : S ⊆ F) (i : (F \ S).Infinite) :
    ∃ g : I → Perm Site, Λ.To (fun n => perm (g n) (X n)) Y ∧ ∀ n, On F (perm (g n) (X n)) := by
  obtain ⟨S', m, s, o⟩ := On.exists_countable o
  obtain ⟨T, t, e⟩ := Site.exists_large (Λ.eventually_perm Y)
  obtain ⟨g, A, f, a, -, x⟩ := Limit.exists_gather t fun n => on_univ (X n)
  obtain ⟨k, q, r⟩ := Limit.exists_into s a (i.mono (Set.sdiff_subset_sdiff_right m))
  refine ⟨fun n => k * g n, by simpa only [perm_mul, On.fixed o q] using Λ.to_perm k (e h f), fun n => ?_⟩
  rw [perm_mul]; exact On.mono (On.image (x n) k) (r.trans (by grind))

/-- Construction for strict constants used in `EquivariantLimit.strict_le`, `EquivariantLimit.strict_iff`. -/
def Strict : Class L' := Λ.cls fun _ => Neutral

theorem strict_iff : Λ.Strict Y ↔ ∃ X, Λ.To X Y ∧ ∀ n, Neutral (X n) := .rfl
theorem strict_le : Λ.Strict ≤ Neutral := fun _ _ _ ⟨_, t, h⟩ => t.neutral h
theorem closed_strict [Λ.Diagonal] : Λ.Strict.Closed := Λ.closed_cls _

variable [∀ n, Invariant (L n)]

theorem strict_perm (g) : Λ.Strict Y → Λ.Strict (perm g Y) := fun ⟨_, t, h⟩ => ⟨_, Λ.to_perm g t, by simpa using h⟩

theorem exists_lim_perm (h : Tame 𝒰 c X) (t : T.Countable) :
    ∃ (g : I → Perm Site) (Y : L'.Sub ι), (∀ n, ∀ s ∈ T, g n s = s) ∧ Λ.To (fun n => perm (g n) (X n)) Y :=
  let ⟨g, _, f, a, _, x⟩ := Limit.exists_gather t fun n => on_univ (X n)
  ⟨g, (Λ.exists_lim_of_on a x (h.perm g)).imp fun _ => .intro f⟩

theorem exists_neutral_on (h : Λ.Strict Y) (o : On S Y) (l : S ⊆ F) (i : (F \ S).Infinite) :
    ∃ X, Λ.To X Y ∧ ∀ n, Neutral (X n) ∧ On F (X n) := by
  obtain ⟨X, t, h⟩ := h
  obtain ⟨g, t, o⟩ := Λ.exists_move t o l i
  exact ⟨_, t, by simp [h, o]⟩

theorem exists_best_on [Λ.Diagonal] (h : Bdl Y) (o : On S Y) (l : S ⊆ F) (i : (F \ S).Infinite) : ∃ X, Λ.Best X Y ∧ ∀ n, On F (X n) := by
  obtain ⟨X, t, b, h⟩ := Λ.exists_best h
  obtain ⟨g, t, o⟩ := Λ.exists_move t o l i
  exact ⟨_, ⟨t, by simp [b], by simpa [ht_perm, b] using h⟩, o⟩

theorem exists_recovering [Λ.Diagonal] (h' : Bdl Y') (h : Bdl Y) (le : Y' ≤ Y) (o' : On S Y') (o : On S Y) (l : S ⊆ F) (i : (F \ S).Infinite) :
    ∃ X' X, Λ.Best X' Y' ∧ Λ.Best X Y ∧ (∀ n, X' n ≤ X n) ∧ (∀ n, On F (X' n)) ∧ ∀ n, On F (X n) :=
  let ⟨X', b', o'⟩ := Λ.exists_best_on h' o' l i
  let ⟨_, b, o⟩ := Λ.exists_best_on h o l i
  ⟨X', _, b', b.sup b' le, fun _ => le_sup_right, o', fun n => (On F).sup (o n) (o' n)⟩

theorem strict_packing (h : ∀ n, ∃ Φ : (L n).Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ) : ∃ Φ : L'.Sub (ι ⊕ Unit), IsPacking Φ ∧ Λ.Strict Φ := by
  choose X p b using h
  obtain ⟨g, Φ, -, t⟩ := Λ.exists_lim_perm (X := X) (.of_ht_le (C := 0) (.of_forall fun n => ⟨(b n).1, by simp [(b n).2]⟩)) Set.countable_empty
  replace p n := (p n).perm (g n)
  refine ⟨Φ, ⟨?_, (t.map _).unique (by simpa only [(p _).target] using Λ.to_top),
    (t.inf (Λ.to_bot.comap _)).unique (Λ.to_bot.congr (.of_forall fun n => (p n).functional.symm)),
    (t.inf (Λ.to_bot.comap _)).unique (Λ.to_bot.congr (.of_forall fun n => (p n).injective.symm))⟩, _, t, by simpa using b⟩
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨⊤, by ext x; rw [Subsingleton.elim x 0]; simp only [zero_mem]⟩
  refine ⟨_, (t.map _).unique ((((t.map .fst).comap (.pull fun _ => ())).pow ι).congr (.of_forall fun n => ?_))⟩
  obtain ⟨Q, e⟩ := (p n).source
  have : Nonempty ι := ⟨i⟩
  rw [e]; ext; simp

include Λ in
theorem invariant : Invariant L' := by
  have key {ι : Type} [Finite ι] g {Y : L'.Sub ι} (h : Bdl Y) : Bdl (perm g Y) ∧ ht (perm g Y) ≤ ht Y := by
    obtain ⟨X, t⟩ := Λ.exists_to Y
    exact (Λ.ht_le_iff (Λ.to_perm g t)).2 fun ε e =>
      ((Λ.ht_le_iff t).1 ⟨h, le_rfl⟩ ε e).mono fun n ⟨Z, b, h⟩ => ⟨perm g Z, by simpa [ht_perm, b] using h⟩
  refine ⟨fun g _ h => (key g h).1, fun g _ h => (key g h).2.antisymm (by simpa using (key g⁻¹ (key g h).1).2), fun g D Y => ?_⟩
  obtain ⟨X, t⟩ := Λ.exists_to Y
  exact tendsto_nhds_unique ((Λ.to_perm g t).tendsto_vol D) (by simpa only [vol_perm] using t.tendsto_vol D)

theorem eventually_slopesNear {D a m m'} (h' : Λ.Best X' Y') (h : Λ.To X Y) (s : SlopesNear D Y' Y a m) (l : m < m') :
    ∀ᶠ n in 𝒰, SlopesNear (fun i => Λ.term n (D i)) (X' n) (X n) (c n * a) (c n * m') := by
  unfold SlopesNear; by_contra! e
  obtain ⟨Z, e⟩ := Filter.skolem.1 e
  have k : ∀ᶠ n in 𝒰, Bdl (Z n) ∧ ht (Z n) / c n ≤ vol (fun i => Λ.term n (D i)) (Z n) / c n - a * rk (Z n) +
      (a * rk (X' n) - deg (fun i => Λ.term n (D i)) (X' n) / c n - m') := e.mono fun n ⟨b, _, _, e⟩ => ⟨b, by
    have := Λ.pos n; rw [deg] at e; field_simp; linarith⟩
  have t := ((h'.lim.tendsto_rk.const_mul a).sub (h'.tendsto_deg D)).sub_const m'
  obtain ⟨V, p, v⟩ := exists_abs_le D
  have tame : Tame 𝒰 c Z := by
    obtain ⟨C, hC⟩ := ((((Λ.tendsto_divisorDegree V).sub_const a).abs.mul_const (Nat.card ι : ℝ)).add t).isBoundedUnder_le
    refine .of_ht_le (C := C) ?_
    filter_upwards [k, eventually_map.1 hC] with n k hC
    have := div_le_div_of_nonneg_right (le_of_abs_le (abs_vol_sub_vol_le (D := 0) (D' := fun i => Λ.term n (D i))
      (fun i => by simpa using Λ.div_le_iff.1 (v i) n) (Z n))) (Λ.pos n).le
    rw [vol_zero'] at this
    have m := mul_le_mul (le_abs_self (ddeg (Λ.term n V) / c n - a)) (rk_le_card (Z n)) (rk_nonneg _) (abs_nonneg _)
    exact ⟨k.1, by linear_combination k.2 + hC + this + m⟩
  obtain ⟨T, hT, y', y⟩ := Site.exists_large ((Λ.eventually_perm Y').and (Λ.eventually_perm Y))
  obtain ⟨g, W, f, w⟩ := Λ.exists_lim_perm tame hT
  have b := w.ht_le_of_tendsto (k.mono fun n k => by simpa [ht_perm, vol_perm, k.1] using k.2) (((w.tendsto_vol D).sub (w.tendsto_rk.const_mul a)).add t)
  have := s W b.1 ((y' h'.lim f).le' w (e.mono fun n e => by simp [e.2.1])) (w.le' (y h f) (e.mono fun n e => by simp [e.2.2.1]))
  rw [deg] at this; linarith [b.2]

end EquivariantLimit

theorem Limit.Best.slopesNear {L : I → Lin} {L' : Lin} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L']
    {Λ : Limit 𝒰 L c L'} [Λ.Diagonal] {X' X} {Y' Y : L'.Sub ι} {D a m} {b : I → ℝ} (h' : Λ.Best X' Y') (h : Λ.Best X Y) (l : ∀ n, X' n ≤ X n)
    (t : Tendsto b 𝒰 (𝓝 m)) (s : ∀ᶠ n in 𝒰, SlopesNear (fun i => Λ.term n (D i)) (X' n) (X n) (c n * a) (c n * b n)) :
    SlopesNear D Y' Y a m := fun W w l' l'' => by
  obtain ⟨Z, z⟩ := Λ.exists_best w
  replace z := (z.inf h l'').sup h' l'
  refine le_of_tendsto_of_tendsto ((z.tendsto_deg D).sub (h'.tendsto_deg D)) (((z.lim.tendsto_rk.sub h'.lim.tendsto_rk).const_mul a).add t)
    (s.mono fun n s => ?_)
  have := Λ.pos n
  dsimp only; field_simp; linarith [s _ (z.bdl n) le_sup_right (sup_le inf_le_right (l n))]

theorem EquivariantLimit.ample_strict {L : I → Lin} {L' : Lin} [∀ n, World (L n)] [World L'] (Λ : EquivariantLimit 𝒰 L c L') [Λ.Diagonal] : Λ.Strict.Ample :=
  ⟨⟨Λ.closed_strict, (Λ.strict_perm ·)⟩, fun ι _ _ => Λ.strict_packing fun _ => World.exists_packing ι⟩

end GaussianFoundations
