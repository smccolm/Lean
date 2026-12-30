-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.InfinitelyManySites.DefinableSubspaces
import GaussianModel.Foundations.Cube.InfinitelyManySites.AdmissibleCoefficients
import GaussianModel.Foundations.Cube.InfinitelyManySites.CubeAxes
import GaussianModel.Foundations.Cube.InfinitelyManySites.OperatorLimits
import GaussianModel.Foundations.ChargedBits.InitialAction

noncomputable section
namespace GaussianFoundations.Cube.InfiniteSiteLimit
open NumberField IsDedekindDomain Filter Topology Lin.Sub Equiv

variable {K : Type} [Field K] [NumberField K] (s : Type) [Fintype s] [DecidableEq s]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (C D : ℝ)

/-- Structure for finite stage with fields including `F`, `pre`, `degree`, `neutral`. See `Cube.InfiniteSiteLimit.nonempty_stage`. -/
structure Stage where
  /-- Field of `Stage` used by `Cube.InfiniteSiteLimit.light`, `Cube.InfiniteSiteLimit.tails_le`. -/
  F : Fibre s (coeffs s S) (places S) C D
  /-- Field of `Stage` with values in `PreDegrees (finsuppDivisors K) F.L`. -/
  pre : PreDegrees (finsuppDivisors K) F.L
  degree (E : Spot K →₀ ℝ) : E.support.eraseNone ⊆ S → pre.degree (divisor E) = (finsuppDivisors K).degree (divisor E)
  neutral (ξ t) : F.q ξ t ∈ closure {X | pre.Def X ∧ pre.ht X ≤ 0}
  graph (r : Op (Adm s S) s) : ∃ G, IsGraph (Module.toAddMonoidEnd _ F.L.M r) G ∧ pre.Def G ∧
    ∀ g a E, r = .single g a → SizeLe a.1 E → pre.ht G ≤ pre.vol (Sum.elim (fun _ => 0) fun _ => divisor E) G

variable {s S C D}

theorem nonempty_stage (F : Fibre s (coeffs s S) (places S) C D) (hD : 0 < D) : Nonempty (Stage s S C D) := by
  obtain ⟨p, deg, const, graph⟩ := F.lengths.exists_pre F.top_mem (𝒟 := finsuppDivisors K)
    (fun q => (part S q).comp (finsuppDivisors K).group.subtype) (by
      rintro (_ | _) E E'; exacts [mul_min_of_nonneg _ _ (by positivity), rfl])
  refine ⟨F, p, fun E h => (deg _).trans ((sum_part S h).trans (degree_divisor E).symm),
    F.q_mem hD ?_ fun j => (const j).imp_right le_of_eq, fun r => (graph r).imp fun G h => ⟨h.1, h.2.1, ?_⟩⟩
  · refine ⟨⟨by simp, by simpa [p.ht_top, Lin.Sub.ker] using (p.ht_le (p.Def.top (ι := Unit)) (1 : Mat Unit Unit)).1⟩, ⟨by simp, p.ht_top.le⟩,
      fun h h' => ⟨p.Def.inf h.1 h'.1, ?_⟩, fun h h' => ⟨p.Def.sup h.1 h'.1, ?_⟩⟩
    all_goals have d := p.Def.prod h.1 h'.1; have l := (p.ht_prod h.1 h'.1).trans_le (add_nonpos h.2 h'.2)
    · rw [inf_eq_ker]; exact (p.ht_le (by in_class) _).2.trans ((p.ht_le d _).1.trans l)
    · rw [Lin.Sub.sup_eq_map]; exact (p.ht_le d _).2.trans l
  rintro g a E rfl l
  exact h.2.2 _ fun q => Subring.subset_closure ⟨a, g, _, small S l q, rfl⟩

theorem exists_res {α β : Type} [Finite β] {r : α → β} (hr : r.Surjective) (γ : Perm α)
    (h : ∀ x y, r x = r y → r (γ x) = r (γ y)) : ∃ g : Perm β, ∀ x, g (r x) = r (γ x) := by
  choose e he using hr
  exact ⟨.ofBijective (fun b => r (γ (e b))) (Finite.surjective_iff_bijective.1 fun b =>
    ⟨r (γ.symm (e b)), by simp [h _ _ (he _), he]⟩), fun x => h _ _ (he _)⟩

variable (T : Finset Site)

/-- Construction for finite stage used in `Cube.InfiniteSiteLimit.restrictGate_apply`, `Cube.InfiniteSiteLimit.isGate_restrictGate`. -/
def restrictGate (γ : Perm (Site → Bool)) : Perm (T → Bool) :=
  Classical.epsilon fun g => ∀ x : Site → Bool, g (fun t => x t) = fun t : T => γ x t

/-- `if h : σ x ∈ T then ⟨_, h⟩ else x`, as used in `Cube.InfiniteSiteLimit.resPerm_apply`. -/
def resPerm (σ : Perm Site) (x : T) : T := if h : σ x ∈ T then ⟨_, h⟩ else x

theorem res_surjective : Function.Surjective fun (x : Site → Bool) (t : T) => x t :=
  Subtype.val_injective.surjective_comp_right

variable {T} {I : Finset Site}

theorem restrictGate_apply {γ} (h : IsGate ↑I γ) (l : I ⊆ T) : ∀ x : Site → Bool, restrictGate T γ (fun t => x t) = fun t : T => γ x t :=
  Classical.epsilon_spec <| exists_res (res_surjective T) γ fun x y e => funext fun t => by
    by_cases m : t.1 ∈ I
    · exact h.reads x y (fun b m => congrFun e ⟨b, l m⟩) _ m
    · simpa [h.writes _ _ m] using congrFun e t

theorem isGate_restrictGate {γ} (h : IsGate ↑I γ) (l : I ⊆ T) : IsGate {t : T | t.1 ∈ I} (restrictGate T γ) := by
  constructor <;> simp only [(res_surjective T).forall, restrictGate_apply h l]
  exacts [fun x b => h.writes x b, fun x y e b => h.reads x y (fun b m => e ⟨b, l m⟩ m) b]

theorem resPerm_apply {σ : Perm Site} (h : ∀ s ∉ I, σ s = s) (l : I ⊆ T) (x : T) : resPerm T σ x = σ x := by
  rw [resPerm, dite_eq_left]; by_contra m
  exact m ((σ.injective (h _ fun k => m (l k))).symm ▸ x.2)

theorem eq_zero_of_neg {L : Lin} [Ranked L] [Degrees L] {a : AddMonoid.End L.M} {E} (h : IsMorphism a E)
    (l : ddeg E < 0) : a = 0 := by
  obtain ⟨G, e, b, d⟩ := h
  have := d.trans (Degrees.exact (f := .snd) (E := fun _ => 0 + E) (by simp +contextual [Mat.Integral]) b)
  have n := Degrees.ht_nonneg (X := G ⊓ ker .snd) (by in_class)
  have k : G ⊓ ker .snd = (G.comap .inl).prod ⊥ := by ext; simp +contextual [e _, funext_iff, Unique.forall_iff]
  rw [k] at this n
  simp only [Degrees.vol_prod, Degrees.vol_add, Degrees.vol_zero, Degrees.vol_bot] at this
  have z : G.map .snd = ⊥ := rk_eq_zero.1 <| le_antisymm
    (by nlinarith [show (Degrees.divisors L).degree E < 0 from l, Degrees.ht_nonneg (X := G.map .snd) (by in_class)]) (rk_nonneg _)
  refine DFunLike.ext _ _ fun x => ?_
  simpa using congrFun (mem_bot.1 (z.le (mem_map.2 ⟨Sum.elim (fun _ => x) fun _ => a x, by simp [e _], rfl⟩))) ()

end GaussianFoundations.Cube.InfiniteSiteLimit
