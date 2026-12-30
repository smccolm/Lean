import GaussianModel.Foundations.CodesAndCurves.CellsAndCentres
import GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Set Lin.Sub
variable {Z : Flow} {L : Lin} [World L] {b : Bounds Z} {A : Z → L.Sub Unit} {P : Class L} {I α : Type}

instance : CountableInterFilter (cocountable : Filter I) :=
  ⟨fun S c h => mem_cocountable.2 (by simpa [compl_sInter] using c.biUnion fun s m => mem_cocountable.1 (h s m))⟩

instance [Uncountable I] : (cocountable : Filter I).NeBot :=
  ⟨fun h => not_countable_univ (α := I) (by simpa using mem_cocountable.1 (empty_mem_iff_bot.2 h))⟩

theorem exists_congruent_family {p : I → Probe b A} (h : Separate fun i => (p i).part univ) {s : I → Z} (hs : ∀ i, (p i).Centre (s i))
    {ε : ℝ} (e : 0 < ε) : ∃ V : I → L.Div, Separate V ∧ ∀ i, PosDiv (V i) ∧ ∀ z, distAt (Z.exp z • V i) (A z) ((p i).Y (z * s i)) ≤ ε := by
  choose t ht U H using fun i => (p i).exists_congruent (hs i) e
  exact ⟨_, (h.mono (fun i => (p i).nonneg (U i)) fun i => (p i).mono (subset_univ _)).smul fun i => (ht i).le, H⟩

theorem Rich.exists_congruences (h : Rich b P A) {ε : ℝ} (e : 0 < ε) : ∃ c > 0, ∀ n, ∃ (V : Fin n → L.Div) (Y : Fin n → Z → L.Sub Unit),
    Pairwise (fun i j => V i ⊓ V j = 0) ∧ ∀ i, 0 ≤ V i ∧ c ≤ ddeg (V i) ∧ b.Fits 0 (Y i) ∧
      ∀ z, P (Y i z) ∧ distAt (Z.exp z • V i) (A z) (Y i z) ≤ ε := by
  obtain ⟨p, hP, sep⟩ := h.probes
  choose s _ hs using fun i => (p i).exists_centre b.isCompact
  obtain ⟨V, hV, H⟩ := exists_congruent_family sep hs e
  obtain ⟨k, hk⟩ : ∃ k : ℕ, {i | 1 / (k + 1 : ℝ) < ddeg (V i)}.Infinite := by
    by_contra! n
    exact not_countable_univ ((countable_iUnion fun k => (n k).countable).mono fun i _ => mem_iUnion.2 (exists_nat_one_div_lt (H i).1.pos))
  refine ⟨1 / (k + 1), by positivity, fun n => ?_⟩
  let f (j : Fin n) := hk.natEmbedding _ j
  have inj : Function.Injective fun j => (f j).1 := Subtype.val_injective.comp ((hk.natEmbedding _).injective.comp Fin.val_injective)
  obtain ⟨V', d, hV'⟩ := (hV.comp inj).exists_disjoint (ι := Unit)
  exact ⟨V', fun j z => (p (f j)).Y (z * s (f j)), d, fun j => ⟨(hV' j).1, (hV' j).2.1 ▸ (f j).2.le, (p _).fits.translate₀ _,
    fun z => ⟨hP .., ((hV' j).2.2 _ (Z.exp_pos z).le ..).trans_le ((H _).2 z)⟩⟩⟩

theorem Rich.congruences (h : Rich b P A) : Congruences b.sites A := fun _ e => (h.exists_congruences e).imp fun _ H => ⟨H.1, fun n =>
  have ⟨V, Y, d, H⟩ := H.2 n
  ⟨V, Y, d, fun i => have ⟨p, l, f, H⟩ := H i; ⟨p, l, fun z => ⟨f.neutral z, f.on z, (f.rk_eq z).trans (h.rk_eq z).symm, (H z).2⟩⟩⟩⟩

theorem exists_le_exp [Finite α] (z : α → Z) : ∃ t > 0, ∀ a, t ≤ Z.exp (z a) :=
  (eventually_all.2 fun a => eventually_le_nhds (Z.exp_pos (z a))).exists_gt

theorem eventually_generic [Finite α] {C : ℝ} (hA : b.Fits C A) {p : I → Probe b A} (h : Separate fun i => (p i).part univ) {s : I → Z}
    (hs : ∀ i, (p i).Centre (s i)) (g : α → Equiv.Perm Site) {K : L.Sub (α × Unit)} (hK : Neutral K) :
    ∀ᶠ i in cocountable, ∀ z : α → Z,
      dist (Lin.Sub.pi fun a => perm (g a) (A (z a))) K = dist (Lin.Sub.pi fun a => perm (g a) ((p i).Y (z a * s i))) K := by
  have := Fintype.ofFinite α
  let B (z : α → Z) := Lin.Sub.pi fun a => perm (g a) (A (z a))
  let Y i (z : α → Z) := Lin.Sub.pi fun a => perm (g a) ((p i).Y (z a * s i))
  have near z {ε : ℝ} (e : 0 < ε) : ∀ᶠ i in cocountable, |dist (B z) K - dist (Y i z) K| ≤ Fintype.card α * ε := by
    obtain ⟨V, hV, H⟩ := exists_congruent_family h hs e
    obtain ⟨t, ht, l⟩ := exists_le_exp z
    have hB : Bdl (B z) := Bdl.pi fun a => by simpa using hA.bdl _
    filter_upwards [mem_cocountable.2 ((hV.smul fun _ => ht.le).summable hB hK.1).countable_support] with i (hi : _ = _)
    have hY : Neutral (Y i z) := Neutral.pi fun a => by simpa using (p i).fits.neutral _
    have d := (H i).1.smul ht
    have h1 : lenDist (t • V i) (B z) (Y i z) ≤ ddeg (t • V i) * (Fintype.card α * ε) := by
      refine mul_le_mul_of_nonneg_left ?_ d.pos.le
      rw [distAt_pi_perm d]
      exact (Finset.sum_le_sum fun a _ => (distAt_smul_mono _ _ (H i).1.1 ht (l a)).trans ((H i).2 _)).trans (by simp)
    refine le_of_mul_le_mul_left ?_ d.pos
    linarith [abs_dist_sub_le_loss d.nonneg (B z) (Y i z) K, loss_le d.nonneg hY.1 hK.1, hY.2, hK.2]
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (α → Z)
  filter_upwards [eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun n => near (u m) (Nat.one_div_pos_of_nat (n := n))]
    with i hi
  have := hA.continuous
  have := (p i).fits.continuous
  refine fun z => hu.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun m => eq_of_abs_sub_nonpos ?_
  exact (ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Fintype.card α : ℝ)) (hi m)).trans_eq (mul_zero _)

end GaussianFoundations.Probe
