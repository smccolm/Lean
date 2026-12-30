-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.DirectLimitSwaps
import GaussianModel.Foundations.Limit.TensorFactor

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Limit

instance : HasLimits where
  out 𝒰 L _ _ l pos :=
    have := Unbounded.of_le_atTop l
    let ⟨K, w, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit 𝒰 L pos
    ⟨K, w, ⟨Λ, l⟩⟩

namespace Limit
variable {L K L' K' : Lin} [Tensor L] [Degrees L] [Tensor K] [Degrees K] [World L'] [World K'] {ι : Type} [Finite ι] {S : Set Site}

variable (L L') in
/-- Structure for limit with fields `emb`, `keeps`, `to_emb`. See `Limit.exists_power`. -/
structure Power extends EquivariantLimit (hyperfilter ℕ) (fun _ => L) (fun _ => 1) L' where
  /-- Field of `Power` used by `Limit.Power.natural`, `Limit.Power.factors`. -/
  emb : Ext L L'
  keeps : emb.Keeps
  to_emb {ι : Type} [Finite ι] (X : L.Sub ι) : To (fun _ => X) (emb X)

instance {L : ℕ → Lin} {c L'} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L'] (Λ : Limit (hyperfilter ℕ) L c L') : Λ.Diagonal :=
  ⟨inferInstance⟩

variable (L) in
theorem exists_power [Invariant L] [PreModel₂ L] : ∃ (L' : Lin) (_ : World L'), Nonempty (Power L L') :=
  let ⟨K, w, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit (hyperfilter ℕ) (fun _ => L) fun _ => one_pos
  let ⟨φ, k, _, t⟩ := Λ.exists_ext
  ⟨K, w, ⟨Λ, φ, k, t⟩⟩

namespace Power
variable (Λ : Power L L')

theorem exists_termwise (Γ : Power K K') {f : L.Sub ι → K.Sub ι} {r : ℝ} (p : 0 < r) (d : ∀ X Y, dist (f X) (f Y) ≤ dist X Y / r)
    (b : ∀ X, Bdl X → Bdl (f X) ∧ ht (f X) ≤ ht X / r) (Y : L'.Sub ι) : ∃ Z, ∀ {X}, Λ.To X Y → Γ.To (fun n => f (X n)) Z := by
  obtain ⟨X, t⟩ := Λ.exists_to Y
  obtain ⟨S, s, o⟩ := exists_on_family fun n => f (X n)
  refine (Γ.exists_lim_of_on s o fun ε e => ?_).imp fun Z z _ h =>
    z.congr_dist (squeeze_zero (by simp) (fun _ => d ..) (by simpa using (h.dist_zero t).div_const r))
  obtain ⟨C, h⟩ := t.tame _ (mul_pos e p)
  exact ⟨C / r, h.mono fun n ⟨Z, z, l, h⟩ => ⟨_, (b Z z).1, (d ..).trans ((div_le_iff₀ p).2 l), by rw [div_one] at h ⊢; exact (b Z z).2.trans (by gcongr)⟩⟩

theorem natural : Λ.emb.Natural := fun K _ ψ c => by
  obtain ⟨K', w, ⟨Γ⟩⟩ := exists_power K
  choose θ t using fun ι [Finite ι] => Λ.exists_termwise (ι := ι) Γ (f := (ψ ·)) one_pos (by simp) fun X b => by simp [c.neutral, ht_nonneg b]
  choose R r using fun ι [Finite ι] => Λ.exists_to (ι := ι)
  have s {ι : Type} [Finite ι] (Y : L'.Sub ι) := t _ Y (r _ Y)
  exact ⟨K', w, Γ.emb, ⟨.mk' (θ _) (fun X Y => (t _ _ ((r _ X).inf (r _ Y))).unique (by simpa using (s X).inf (s Y)))
    (fun f X => (t _ _ ((r _ X).map f)).unique (by simpa using (s X).map f)) fun f X => (t _ _ ((r _ X).comap f)).unique (by simpa using (s X).comap f),
    fun X => tendsto_nhds_unique (s X).tendsto_rk (by simpa using (r _ X).tendsto_rk)⟩, Γ.keeps, fun h => Γ.hasSwaps_neutral fun _ => h,
    ⟨fun g X => (t _ _ (Λ.to_perm g (r _ X))).unique (by simp only [c.map_perm]; exact Γ.to_perm g (s X)), fun X => (s X).neutral fun _ => c.neutral _⟩,
    fun X => (t _ _ (Λ.to_emb X)).unique (Γ.to_emb _)⟩

theorem factors {B T : L.Sub Unit} {d : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι} (c : S.Countable) (h : Factors S B T d) :
    ∃ d : ∀ {ι : Type} [Finite ι], L'.Sub ι → L'.Sub ι, Factors S (Λ.emb B) (Λ.emb T) d := by
  have i := h.induces
  choose θ t using fun ι [Finite ι] => Λ.exists_termwise (ι := ι) Λ i.pos (fun X Y => i.dist_le (on_univ X) (on_univ Y)) fun _ => h.ht_le
  choose R r using fun ι [Finite ι] => Λ.exists_to (ι := ι)
  have s {ι : Type} [Finite ι] (Y : L'.Sub ι) := t _ Y (r _ Y)
  have q (Q : L.Sub Unit) {ι : Type} [Finite ι] := (Λ.to_emb Q).pow ι
  refine ⟨θ _, ⟨on_univ _, on_univ _, by simpa [lt_iff_le_not_ge] using i.lt, fun {_ _ _ _ f X Y} _ _ l => ?_, fun {_ _ X} _ => ?_, fun f X _ l => ?_⟩,
    fun b => ?_, fun {ι _ X Z} l l' b => ?_, fun {_ _ X} o => ?_, fun {_ _ g} X f => ?_⟩
  · have x := (r _ X).inf ((r _ Y).comap f); rw [inf_eq_left.2 l] at x
    exact (t _ _ x).le ((s Y).comap f) fun n => i.le_comap (on_univ _) (on_univ _) inf_le_right
  · exact tendsto_nhds_unique ((s X).tendsto_rk.const_mul _) (by
      simpa only [Emb.rk_eq, i.rk_eq (on_univ _)] using ((r _ X).inf (q T)).tendsto_rk.sub ((r _ X).inf (q B)).tendsto_rk)
  · have x := (r _ X).inf (q T); rw [inf_eq_left.2 l] at x
    exact (t _ _ (x.map f)).unique (by simpa only [i.map f (on_univ _) inf_le_right] using (t _ _ x).map f)
  · obtain ⟨X, x⟩ := Λ.exists_best b
    exact (t _ _ x.lim).ht_le_of_tendsto (.of_forall fun n => by simpa using h.ht_le (x.bdl n)) (x.tendsto_ht.div_const _)
  · have x := (q B).sup ((r _ X).inf (q T)); rw [inf_eq_left.2 l', sup_eq_right.2 l] at x
    obtain ⟨U, u⟩ := Λ.exists_best b
    choose Y b p e using fun n => h.exists_near (le_ind (X := R _ X n)) (ind_le i.lt.le) (u.bdl n)
    have k := u.tendsto_ht.const_mul (rk T - rk B)
    obtain ⟨A, a, o⟩ := exists_on_family Y
    obtain ⟨V, v⟩ := Λ.exists_lim_of_on a o (.of_ht_le ((k.eventually_le_const (lt_add_one _)).mono fun n k => ⟨b n, le_trans (by simpa using e n) k⟩))
    have := v.ht_le_of_tendsto (.of_forall fun n => ⟨b n, by simpa using e n⟩) k
    simp only [Emb.rk_eq]
    exact ⟨V, this.1, le_of_tendsto_of_tendsto' (v.tendsto_dist x) ((u.lim.tendsto_dist (t _ _ x)).const_mul _) p, this.2⟩
  · obtain ⟨A, l, a, o⟩ := On.exists_countable o
    obtain ⟨U, -, i, u⟩ := exists_infinite (c.union a)
    obtain ⟨g, x, o⟩ := Λ.exists_move (r _ X) o l (i.mono (by clear * - u; grind))
    exact (t _ _ x).unique (by simpa only [h.off (o _)] using x)
  · exact (t _ _ (Λ.to_perm g (r _ X))).unique (by simpa only [h.map_perm _ f] using Λ.to_perm g (s X))

end Power

/-- Construction for limit in terms of `Lin`, `Tensor`. -/
def Factors.factor {B T : L.Sub Unit} {d : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι} (h : Factors S B T d) : Factor S B T where
  down := ⟨d, h.induces.eq_top (by simp) le_top, h.induces.eq_bot (by simp) bot_le, h.induces.le_comap (by simp) (by simp)⟩
  down_induced X := by rw [sup_comm]; exact h.induces.induced (on_univ X)
  down_inf _ := h.induces.inf (by simp) (by simp)
  down_sup _ := h.induces.sup (by simp) (by simp)
  down_map f _ := h.induces.map f (by simp)
  down_comap f _ := h.induces.comap f (by simp)
  rk_down {ι} _ X := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (h.induces.pow_le (ι := ι)), ← h.induces.rk_eq (on_univ X), mul_div_cancel_left₀ _ h.induces.pos.ne']
  ht_down := h.ht_le
  le_ht_down l l' b := by
    obtain ⟨Y, y, e, k⟩ := h.exists_near l l' b
    rw [dist_self, mul_zero, dist_le_zero] at e
    subst e; exact ⟨y, (div_le_iff₀' h.induces.pos).2 k⟩
  down_off := h.off
  down_perm := h.map_perm

end Limit

variable {L : Lin} [World L]

theorem Limit.Constant.natural_ext (E : Constant L) : E.ext.Natural := fun K _ ψ c => by
  obtain ⟨K₁, _, ⟨Λ⟩⟩ := exists_power K
  obtain ⟨θ, e⟩ : ∃ θ : Emb L K₁, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), θ X = Λ.emb (ψ X) := ⟨Λ.emb.toEmb.comp ψ, fun _ => rfl⟩
  have n {ι : Type} [Finite ι] (X : L.Sub ι) : Neutral (θ X) := e X ▸ Λ.emb.neutral_iff.2 (c.neutral X)
  have p {ι : Type} [Finite ι] g (X : L.Sub ι) : perm g (θ X) = θ (perm g X) := by simp only [e, c.map_perm, Ext.map_perm]
  have o {ι : Type} [Finite ι] {S} {X : L.Sub ι} : On S X → On S (θ X) := by simp only [On, p, Emb.eq_iff]; exact id
  have a {ι : Type} [Finite ι] u (X : L.Sub ι) : θ (along u X) = along u (θ X) := by
    obtain ⟨S, s, x⟩ := exists_on X
    obtain ⟨g, f⟩ := Site.exists_extend s u.injective.injOn
    rw [along_eq x f, along_eq (o x) f, p]
  let C : Constant K₁ := ⟨⟨θ E.bot, θ E.top, by simpa [lt_iff_le_not_ge] using E.lt⟩, n _, n _⟩
  obtain ⟨ρ, r⟩ := E.exists_emb (ρ := fun X => C.π (θ X)) fun F =>
    .comp θ (by convert C.induces F <;> simp [Constant.lo, Constant.hi, a, C]) (E.induces F).bot (E.induces F).top o
  obtain ⟨K', w, ⟨Γ⟩⟩ := exists_power C.Direct
  refine ⟨K', w, Γ.emb.comp (C.ext.comp Λ.emb), Γ.emb.toEmb.comp ρ, Γ.keeps.comp (C.keeps_ext.comp Λ.keeps),
    fun h => Γ.hasSwaps_neutral fun _ => (C.exactSwaps ((Λ.exactSwaps fun _ => h).mono Λ.strict_le)).hasSwaps, ⟨fun g Y => ?_, fun Y => ?_⟩,
    fun X => congrArg (Γ.emb ·) ((r (on_plain ∅ X)).trans (by rw [a, e]; rfl))⟩
  all_goals obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
  · simp only [Emb.comp_apply, ← Ext.map_perm, E.perm_π g x, r x, r (on_lift g x), C.perm_π g (o x), a]
  · exact Γ.emb.neutral_iff.2 (r x ▸ (C.at_ind (o x)).neutral (mem_ind (C.neutral_lo F) (C.neutral_hi F) (n X)))

theorem exists_factor_on {E' E : L.Sub Unit} {S : Set Site} (l : E' < E) (n' : Neutral E') (n : Neutral E) (s : S.Countable) (i : S.Infinite)
    (o' : On S E') (o : On S E) : ∃ (L' : Lin) (_ : World L') (φ : Ext L L'),
      ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧ φ.Conservative ∧ Nonempty (Factor S (φ E') (φ E)) := by
  obtain ⟨K, _, ⟨Λ⟩⟩ := exists_power L
  let C : Constant K := ⟨⟨Λ.emb E', Λ.emb E, by simpa [lt_iff_le_not_ge] using l⟩, by simpa, by simpa⟩
  obtain ⟨_, h⟩ := C.exists_factors s (nonempty_hotel i).some (Λ.emb.on_iff.2 o') (Λ.emb.on_iff.2 o)
  obtain ⟨L', w, ⟨Γ⟩⟩ := exists_power C.Direct
  obtain ⟨_, h⟩ := Γ.factors s h
  exact ⟨L', w, Γ.emb.comp (C.ext.comp Λ.emb),
    fun h => Γ.hasSwaps_neutral fun _ => (C.exactSwaps ((Λ.exactSwaps fun _ => h).mono Λ.strict_le)).hasSwaps,
    (Γ.keeps.comp (C.keeps_ext.comp Λ.keeps)).conservative (Γ.natural.comp (C.natural_ext.comp Λ.natural)), ⟨h.factor⟩⟩

theorem exists_factor {E' E : L.Sub Unit} (l : E' < E) (n' : Neutral E') (n : Neutral E) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (S : Set Site), ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧
      φ.Conservative ∧ S.Countable ∧ On S (φ E') ∧ On S (φ E) ∧ Nonempty (Factor S (φ E') (φ E)) := by
  obtain ⟨A, a, i, -⟩ := exists_infinite Set.countable_empty
  obtain ⟨S, s, m, o', o⟩ := Site.exists_large ((Site.eventually_subset a).and ((eventually_on E').and (eventually_on E)))
  obtain ⟨K, w, φ, p, c, f⟩ := exists_factor_on l n' n s (i.mono m) o' o
  exact ⟨K, w, φ, S, p, c, s, by simpa, by simpa, f⟩

instance : HasFactors := ⟨fun l n' n => let ⟨K, w, φ, S, _, h⟩ := exists_factor l n' n; ⟨K, w, φ, S, h⟩⟩
instance : HasCompletions := ⟨fun L _ _ _ _ => let ⟨K, w, ⟨Λ⟩⟩ := exists_power L; ⟨K, w, ⟨Λ.emb⟩⟩⟩

end GaussianFoundations
