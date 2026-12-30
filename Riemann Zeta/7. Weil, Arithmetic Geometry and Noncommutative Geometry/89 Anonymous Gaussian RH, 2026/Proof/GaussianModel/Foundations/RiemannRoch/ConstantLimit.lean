-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.LagrangeInterpolation
import GaussianModel.Foundations.RiemannRoch.Basic

noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
open Sheaf (box)
variable {ι κ : Type} [Finite ι] [Finite κ] {w : ℝ} {j k : ℕ} (Ω : Tower)

/-- Construction for constant limit used in `RiemannRochFamily.Tower.neutral_down`, `RiemannRochFamily.Tower.tendsto_down`. -/
def down (X : Ω.Seq ι) : Ω.Seq ι := fun n => (Ω.factor n).down (X n)

/-- Construction for constant limit used in `RiemannRochFamily.Tower.neutral_bases`, `RiemannRochFamily.Tower.to_θ`. -/
def bases (k : ℕ) (ι : Type) [Finite ι] : Ω.Seq (Fin k × ι) := fun n => pi fun j : Fin k => (Ω.basis j n).pow ι

/-- Construction for constant limit used in `RiemannRochFamily.Tower.to_θ`, `RiemannRochFamily.Tower.θ_comap`. -/
def θ (U : Ω.Seq (Fin k × ι)) : Ω.L'.Sub (Fin k × ι) := Ω.Λ.lim (Ω.down fun n => U n ⊓ Ω.bases k ι n)

/-- Construction for constant limit used in `RiemannRochFamily.Tower.to_ψ`, `RiemannRochFamily.Tower.ψ_inf`. -/
def ψ (k : ℕ) (X : Ω.Seq ι) : Ω.L'.Sub (Fin k × ι) := Ω.θ fun n => (X n).comap (.sumFst (Fin k))

/-- Conditions for constant limit with fields `neutral`, `ge`. See `RiemannRochFamily.Tower.ψ_inf`. -/
structure Const (X : Ω.Seq ι) : Prop where
  neutral (n) : Neutral (X n)
  ge (n) : (Ω.P n).K₀.pow ι ≤ X n

theorem const_cuts (d) (ι : Type) [Finite ι] : Ω.Const fun n => (Ω.cuts d n).pow ι :=
  ⟨fun n => Neutral.pow (Ω.neutral_cuts d n), fun n => pow_mono (Ω.K₀_le_cuts d n)⟩

theorem neutral_bases (n) : Neutral (Ω.bases k ι n) := Neutral.pi fun _ => Neutral.pow (Ω.neutral_cuts ..)

variable {Ω} {X Y : Ω.Seq ι} {U V : Ω.Seq (Fin k × ι)} {g : Equiv.Perm Site}

theorem Const.comap (h : Ω.Const X) (f : Mat κ ι) : Ω.Const fun n => (X n).comap f :=
  ⟨fun n => Neutral.comap (h.neutral n), fun n => (pow_le_comap _ f).trans (Lin.Sub.comap_mono f (h.ge n))⟩
theorem Const.inf (h : Ω.Const X) (h' : Ω.Const Y) : Ω.Const fun n => X n ⊓ Y n :=
  ⟨fun n => Neutral.inf (h.neutral n) (h'.neutral n), fun n => le_inf (h.ge n) (h'.ge n)⟩

theorem neutral_down (h : ∀ n, Neutral (X n)) (n) : Neutral (Ω.down X n) :=
  neutral_iff_le.2 (by simpa [(h n).2, down] using (Ω.factor n).ht_down (h n).1)

theorem tendsto_down {x y} (h : Ω.Λ.To (Ω.down X) x) (h' : Ω.Λ.To (Ω.down Y) y) :
    Tendsto (fun n => Ω.gap (X n) (Y n ⊔ (Ω.P n).E.pow ι)) 𝓤ₙ (𝓝 (exc x y)) := by
  refine Tendsto.congr' ((Ω.cod_E.eventually_ne one_ne_zero).mono fun n e => ?_) (mul_one (exc x y) ▸ (h.tendsto_excess₂ h').mul Ω.cod_E)
  have := (div_ne_zero_iff.1 e).1
  dsimp only
  rw [exc, down, down, ← (Ω.factor n).down_sup _ (by simp)]
  simp only [PreFactor.rk_down, pow_top, inf_top_eq, rk_top, cod, gap, exc, sup_assoc]
  field_simp; ring

theorem le_of_near {x y} (h : Ω.Λ.To (Ω.down X) x) (h' : Ω.Λ.To (Ω.down Y) y) (l : Ω.Near X fun n => Y n ⊔ (Ω.P n).E.pow ι) : x ≤ y :=
  excess_eq_zero₂.1 (tendsto_nhds_unique (tendsto_down h h') l)

theorem to_θ (h : ∀ n, Neutral (U n)) : Ω.Λ.To (Ω.down fun n => U n ⊓ Ω.bases k ι n) (Ω.θ U) :=
  have c := neutral_down fun n => Neutral.inf (h n) (Ω.neutral_bases n)
  Ω.Λ.to_lim (.of_ht_le (C := 0) (.of_forall fun n => ⟨(c n).1, by simp [(c n).2]⟩))

theorem Const.near (h : Ω.Const U) : Ω.Near (fun n => (U n ⊓ Ω.bases k ι n ⊔ (Ω.P n).E.pow _) ⊓ Ω.bases k ι n) fun n => U n ⊓ Ω.bases k ι n := by
  refine ((Near.refl fun n => U n ⊓ Ω.bases k ι n).sup (.pi fun j : Fin k => (Ω.near_inf_E j).pow ι)).mono (fun n => ?_)
    fun n => sup_le le_rfl (le_inf ((pow_right _).le.trans (h.ge n)) (Lin.Sub.pi_mono fun _ => pow_mono (Ω.K₀_le_cuts ..)))
  rw [sup_inf_assoc_of_le _ inf_le_right]
  exact sup_le_sup_left (fun x => by simp +contextual [bases]) _

theorem θ_comap (h : Ω.Const U) (f : Mat (Fin j × κ) (Fin k × ι)) (l : ∀ n, Ω.bases j κ n ≤ (Ω.bases k ι n).comap f) :
    (Ω.θ fun n => (U n).comap f) = (Ω.θ U).comap f := by
  let V n := (U n ⊓ Ω.bases k ι n ⊔ (Ω.P n).E.pow _).comap f
  have t : Ω.Λ.To (Ω.down V) ((Ω.θ U).comap f) := ((to_θ h.neutral).comap f).congr <| .of_forall fun n => by
    rw [down, down, (Ω.factor n).down_comap f le_sup_right, ← (Ω.factor n).down_induced, pow_top, inf_top_eq]
  have t' := to_θ (h.comap f).neutral
  refine le_antisymm (le_of_near t' t (.of_le fun n => le_sup_of_le_left ?_)) (le_of_near t t' ?_)
  · grw [l n, ← Lin.Sub.comap_inf]; exact Lin.Sub.comap_mono f le_sup_left
  refine (((Near.refl V).inf (.pi fun i : Fin j => (Ω.near_sup_E i).pow κ)).mono (by simp) fun n => ?_).trans
    (Near.sup (X := fun n => V n ⊓ Ω.bases j κ n) ?_ (.refl _))
  · have : (Ω.P n).E.pow _ ≤ V n := (pow_le_comap _ f).trans (Lin.Sub.comap_mono f le_sup_right)
    simp only [pow_sup, pi_sup]; rw [inf_sup_assoc_of_le _ this, ← pow_right]; rfl
  · exact ((h.near.comap f).inf (.refl (Ω.bases j κ))).mono (fun n x m => ⟨⟨m.1, l n m.2⟩, m.2⟩) fun n x m => ⟨m.1.1, m.2⟩

theorem to_ψ (h : ∀ n, Neutral (X n)) : Ω.Λ.To (Ω.down fun n => (X n).comap (.sumFst (Fin k)) ⊓ Ω.bases k ι n) (Ω.ψ k X) :=
  to_θ fun n => Neutral.comap (h n)

theorem strict_ψ (h : ∀ n, Neutral (X n)) : Ω.Λ.Strict (Ω.ψ k X) :=
  ⟨_, to_ψ h, neutral_down fun n => Neutral.inf (Neutral.comap (h n)) (Ω.neutral_bases n)⟩

theorem ψ_comap (h : Ω.Const X) (f : Mat κ ι) : (Ω.ψ k fun n => (X n).comap f) = (Ω.ψ k X).comap (f.right (Fin k)) := by
  rw [ψ, ψ, ← θ_comap (h.comap _) (f.right (Fin k)) fun n => (Lin.Sub.pi_mono fun _ => pow_le_comap _ f).trans (Lin.Sub.pi_comap ..).le]
  simp only [Lin.Sub.comap_comap]
  congr! 3; ext x i
  simpa [Finset.sum_fn] using congrFun (map_sum f.app (fun a i => x (a, i)) .univ) i

theorem ψ_widen (h : Ω.Const X) (l : j ≤ k) : (Ω.ψ k X).comap ((Mat.widen l).left ι) = Ω.ψ j X := by
  rw [ψ, ψ, ← θ_comap (h.comap _)]
  · simp only [Lin.Sub.comap_comap]
    congr! 3; ext x i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    simp [Fin.sum_univ_add]
  · intro n x m
    simp only [bases, Lin.Sub.mem_comap, Lin.Sub.mem_pi, Lin.Sub.mem_pow, Mat.left_app, Mat.widen_app] at m ⊢
    intro a i; split
    exacts [m ⟨a, _⟩ i, zero_mem _]

theorem ψ_perm (h : ∀ n, Neutral (X n)) (e : ∀ s ∈ Ω.S, g s = s) : (Ω.ψ k fun n => perm g (X n)) = perm g (Ω.ψ k X) :=
  (to_ψ (by simpa using h)).unique <| (Ω.Λ.to_perm g (to_ψ h)).congr <| .of_forall fun n => by
    simp [down, ← (Ω.factor n).down_perm _ e, bases, basis, On.fixed (Ω.on_cuts _ n) e]

theorem right_le_ψ {x} (r : Ω.Rep X x) (h : ∀ n, Neutral (X n)) : x.right (Fin k) ≤ Ω.ψ k X := by
  refine le_of_near (X := fun n => (X n).right (Fin k)) ((r.lim.right _).congr (.of_forall fun n =>
    ((Ω.factor n).down_off (Class.right _ (r.off n))).symm)) (to_ψ h) ?_
  refine (Near.pi fun j : Fin k => (Near.refl X).inf ((Ω.near_sup_E j).pow ι)).mono (by simp [Lin.Sub.right]) fun n => ?_
  have i d := (On.indep_compl (Ω.on_cuts d n) (r.off n)).symm
  simp only [basis, E_eq, inf_pow_sup (i _) (i _), pi_sup, pi_inf]
  exact sup_le_sup (inf_le_inf_right _ (map_le_iff.1 (by simp [map_sumFst_pi]))) (inf_le_right.trans (pow_right _).le)

theorem tendsto_ψ (h : ∀ n, Neutral (X n)) (h' : Ω.Const Y) :
    Tendsto (fun n => Ω.gap (X n ⊓ ((Finset.range k).sup (Ω.basis · n)).pow ι) (Y n)) 𝓤ₙ (𝓝 (exc (Ω.ψ k X) (Ω.ψ k Y))) := by
  have t := (tendsto_down (to_ψ (k := k) h) (to_ψ h'.neutral)).congr fun n => congrArg (· / Ω.u n) (excess_inf_of_le₃ inf_le_right).symm
  refine (Near.tendsto t (.refl _) (.refl _) (h'.comap _).near (.of_le fun _ => le_inf le_sup_left inf_le_right)).congr fun n => ?_
  rw [gap, excess_inf_of_le₃ inf_le_right, excess_comap_eq, inf_comm, map_inf_comap, bases, map_sumFst_pi, inf_comm, gap, pow_finsetSup,
    ← Finset.image_fin_univ, Finset.sup_image]; rfl

theorem ψ_le_of_near (h : ∀ n, Neutral (X n)) (h' : Ω.Const Y) (l : Ω.Near X Y) : Ω.ψ k X ≤ Ω.ψ k Y :=
  excess_eq_zero₂.1 (tendsto_nhds_unique (tendsto_ψ h h') (l.mono (fun _ => inf_le_left) fun _ => le_rfl))

theorem Const.tendsto (h : Ω.Const X) (h' : Ω.Const Y) (k : ℕ) :
    Tendsto (fun n => Ω.gap (X n ⊓ (Ω.SegmentCutSequence k n).pow ι) (Y n)) 𝓤ₙ (𝓝 (exc (Ω.ψ k X) (Ω.ψ k Y))) := by
  refine Near.tendsto (X := fun n => X n ⊓ ((Finset.range k).sup (Ω.basis · n) ⊔ (Ω.P n).K₀).pow ι) ((tendsto_ψ h.neutral h').congr fun n => ?_)
    (.of_le fun n => ?_) ((Near.refl X).inf ((Ω.near_span k).pow ι)) (.refl _) (.refl _)
  · rw [pow_sup, ← inf_sup_assoc_of_le _ (h.ge n), gap, gap, exc, exc, sup_assoc, sup_of_le_right (h'.ge n)]
  · exact inf_le_inf_left _ (pow_mono (sup_le (Finset.sup_le fun j m => (Ω.basis_le j n).trans
      (Ω.Tn_le_Tn_of_le (by exact_mod_cast Finset.mem_range.1 m) n)) (Ω.K₀_le_cuts ..)))

theorem ψ_inf (h : Ω.Const X) (h' : Ω.Const Y) : (Ω.ψ k fun n => X n ⊓ Y n) = Ω.ψ k X ⊓ Ω.ψ k Y := by
  have c := h.inf h'
  have l := ψ_le_of_near (k := k) c.neutral h (.of_le fun _ => inf_le_left)
  have e := tendsto_nhds_unique (h.tendsto h' k) ((h.tendsto c k).congr fun n => by rw [gap, inf_comm _ (Y n), excess_inf_of_le₃ inf_le_left, gap])
  rw [excess_of_ge₂ l, excess_eq_rank_sub_rank_inf₂] at e
  exact eq_of_le_of_rk_le (le_inf l (ψ_le_of_near c.neutral h' (.of_le fun _ => inf_le_right))) (by linarith)

theorem const_top : Ω.Const (ι := ι) fun _ => ⊤ := ⟨by simp, by simp⟩
theorem ψ_top : (Ω.ψ (ι := ι) k fun _ => ⊤) = ⊤ := by simpa using right_le_ψ (k := k) (Rep.top (Ω := Ω) (ι := ι)) (by simp)

variable (Ω)

/-- Construction for constant limit used in `RiemannRochFamily.Tower.on_T`, `RiemannRochFamily.Tower.rk_T`. -/
def T (k : ℕ) (w : ℝ) : Ω.L'.Sub (Fin k) := (Ω.ψ k fun n => (Ω.SegmentCutSequence w n).pow Unit).reindex (.prodPUnit _)

theorem psi_segmentCutSequence_pow : (Ω.ψ k fun n => (Ω.SegmentCutSequence w n).pow ι) = (Ω.T k w).left ι := by
  have c := Ω.const_cuts (Ω.seg w) Unit
  have key (s : Finset ι) : Ω.Const (fun n => s.inf fun i => ((Ω.SegmentCutSequence w n).pow Unit).comap (.pull fun _ => i)) ∧
      (Ω.ψ k fun n => s.inf fun i => ((Ω.SegmentCutSequence w n).pow Unit).comap (.pull fun _ => i)) = s.inf fun i => (Ω.T k w).comap (.pull (·, i)) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨const_top, ψ_top⟩
    | cons i s _ h =>
      simp only [Finset.inf_cons]
      refine ⟨(c.comap _).inf h.1, ?_⟩
      rw [ψ_inf (c.comap _) h.1, h.2, ψ_comap c]; congr 1; ext; simp [T]
  simp only [pow_unit] at key
  exact (key _).2

theorem strict_T (k w) : Ω.Λ.Strict (Ω.T k w) := Class.reindex _ (strict_ψ (Ω.const_cuts ..).neutral)

theorem on_T (k w) : On Ω.S (Ω.T k w) := Class.reindex _ <| (on_iff Ω.countable).2 fun g e => by
  rw [← ψ_perm (Ω.const_cuts ..).neutral e]; simp [On.fixed (Ω.on_cuts _ _) e]

theorem T_mono (k) : Monotone (Ω.T k) := fun _ _ l =>
  reindex_mono (ψ_le_of_near (Ω.const_cuts ..).neutral (Ω.const_cuts ..) (.of_le fun n => pow_mono (Ω.Tn_le_Tn_of_le l n)))

theorem rk_T (p : 0 ≤ w) (l : w ≤ k) : rk (Ω.T k w) = w := by
  have := tendsto_nhds_unique (const_top.tendsto (Ω.const_cuts (Ω.seg w) Unit) k)
    (((Ω.wide_seg k).cod.sub (Ω.wide_seg w).cod).congr fun n => by simp [gap_eq_inf, Ω.Tn_le_Tn_of_le l n])
  rw [ψ_top, psi_segmentCutSequence_pow] at this
  simpa [exc, p] using this

theorem T_eq_bot (l : w ≤ 0) : Ω.T k w = ⊥ := bot_unique ((Ω.T_mono k l).trans (rk_eq_zero.1 (Ω.rk_T le_rfl (by simp))).le)
@[simp] theorem T_self : Ω.T k k = ⊤ := rk_eq_card.1 (by simp [Ω.rk_T])

theorem map_T (h : j ≤ k) (l : w ≤ j) : (Ω.T j w).map (.widen h) = Ω.T k w := by
  obtain p | p := le_total w 0
  · simp [Ω.T_eq_bot p]
  rw [← left_inj (κ := Unit), left_map]
  refine eq_of_le_of_rk_le (map_le_iff.2 ?_) (by simp [Ω.rk_T p l, Ω.rk_T p (l.trans (Nat.cast_le.2 h))])
  rw [← psi_segmentCutSequence_pow, ← psi_segmentCutSequence_pow, ψ_widen (Ω.const_cuts ..)]

end GaussianFoundations.RiemannRochFamily.Tower
