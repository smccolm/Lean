import GaussianModel.Foundations.Fibres.SortedChains

noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Filter Topology Finset Equiv
variable {L F : Lin} [World L] [Sheaves L] [Tensor F] {ι α : Type} [Finite ι] {C : Constants L} {A : α → L.Sub Unit} {σ : Sections C A}
  {B : L.Sub Unit} {k : ℕ} {S : Set Site} {P : Class L} {ε : ℝ}

theorem rank_mul_corank_sub_height_le_excess (x : PPoint C.toClass P F) {N : F.Sub (Fin k)} (h : Off σ B) (o : On Sᶜ B) (n : On S N) :
    rk B * corank N - ht B ≤ exc (x (sec σ k B)) N := by
  have r {B} (h : Off σ B) : k * rk B - ht B ≤ rk (x (sec σ k B)) ∧ rk (x (sec σ k B)) ≤ k * rk B := by
    rw [x.rk_const (const_sec ..)]
    simpa [sec, show Bdl B from h.2.1] using And.intro (σ.le_rk_Γ (k := k) (Off.dom h)) (σ.rk_Γ_le (k := k) (Off.dom h))
  suffices rk (x (sec σ k B) ⊓ N) ≤ rk B * rk N by rw [excess_eq_rank_sub_rank_inf₂, corank, Nat.card_fin]; linarith [(r h).1]
  obtain ⟨S', l, c', n⟩ := On.exists_countable n
  obtain ⟨T, l', c, o⟩ := On.exists_countable (On.inter o h.2.2)
  obtain ⟨g, cp, -⟩ := exists_copies ℕ (σ.countable.union c') c c (by grind)
  have fix i s (m : s ∈ σ.sites) := cp.fix i s (.inl m)
  have h' i := Off.copy h (fix i)
  have same i : rk (x (sec σ k (perm (g i) B)) ⊓ N) = rk (x (sec σ k B) ⊓ N) := by
    rw [← (perm (g i)).rk_eq (x (sec σ k B) ⊓ N), Hom.map_inf, sec_perm σ (fix i), x.map_perm _ (x.le (const_sec ..)),
      On.fixed n fun s m => cp.fix i s (.inr m)]
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => (rk B + ε) * rk N + ε * k)
    ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left inf_le_left) (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨j, hj, j0⟩ := ((eventually_sum_min_binTail hε).and (eventually_gt_atTop 0)).exists
  refine le_of_mul_le_mul_left (le_trans ?_ (hj _ _ _ (rk_nonneg _) (rk_le_one _) (rk_nonneg _) k.cast_nonneg)) (Nat.cast_pos.2 j0)
  have := sum_rk_sorted (fun i => x (sec σ k (perm (g i) B)) ⊓ N) j
  simp only [same, sum_const, card_range, nsmul_eq_mul] at this
  refine this.ge.trans (sum_le_sum fun a _ => le_min (rk_mono (sorted_le (fun _ _ => inf_le_right) a.succ_pos)) ?_)
  grw [sorted_mono fun _ _ => inf_le_left, ← x.map_sorted (fun _ => const_sec ..), ← cp.rk_sorted o,
    x.const.mono (Class.sorted _ fun _ _ => const_sec ..) (const_sec ..) (sorted_sec_le h' ..) |>.trans_eq' x.const_apply]
  exact (r (Class.sorted _ fun i _ => h' i)).2

theorem sharp (h : Off σ B) (hε : 0 < ε) : ∃ T : Set Site, T.Countable ∧ Disjoint σ.sites T ∧ ∀ᶠ k in atTop,
    ∀ {F : Lin} [Tensor F] {P : Class L} (x : PPoint C.toClass P F) (N : F.Sub (Fin k)), On Tᶜ N →
      (rk B - 2 * ε) * corank N - 2 * ε ≤ exc (x (sec σ k B)) N := by
  obtain big | small := le_total (rk B) ε
  · exact ⟨∅, by simp, by simp, .of_forall fun k F _ P x N _ => by nlinarith [corank_nonneg N, exc_nonneg (x (sec σ k B)) N]⟩
  obtain ⟨T, l, c, o⟩ := On.exists_countable h.2.2
  obtain ⟨g, cp, -⟩ := exists_copies ℕ σ.countable c c (by grind)
  obtain ⟨m, r, lo, hi, hr, hh⟩ := exists_level (ht B) (ht_nonneg h.2.1) hε small (rk_le_one B)
  have h' i := Off.copy h (cp.fix i)
  refine ⟨T ∪ ⋃ i, g i '' T, c.union (Set.countable_iUnion fun _ => c.image _),
    cp.disjoint.union_right (Set.disjoint_iUnion_right.2 cp.shared), ?_⟩
  filter_upwards [(tendsto_sorted_sec h' (cp.indep o o) (m + 1) r).eventually_le_const hε] with k hk F _ P x N n
  have a := rank_mul_corank_sub_height_le_excess x (Class.sorted _ (j := m + 1) (k := r) fun i _ => h' i)
    (Class.sorted _ fun i _ => On.mono (On.image o _) (by rw [compl_compl]; exact (Set.subset_iUnion (g · '' T) i).trans (by simp))) n
  have b := (ht_sorted_le (fun i => (h' i).2.1) (cp.indep o o) (fun _ => Emb.rk_eq ..) (fun _ => ht_perm _ h.2.1) m r).trans hh
  replace hk := (x.exc_point_le₂ (x.le (const_sec ..)) (x.le (Class.sorted _ fun _ _ => const_sec ..))).trans hk
  rw [x.map_sorted fun _ => const_sec ..] at hk
  set G := fun i => x (sec σ k (perm (g i) B))
  have one : (1 - ε) * corank N - 2 * ε ≤ exc (sorted G (m + 1) r) N := by
    grw [excess_triangle₄ _ (sorted G (m + 1) r) N, cp.rk_sorted o] at a
    nlinarith [corank_nonneg N]
  have same i : exc (G i) N = exc (x (sec σ k B)) N :=
    exc_sec_perm x o c cp.disjoint (cp.fix i) (On.mono n (by gcongr; exact Set.subset_iUnion (g · '' T) i))
  have two : r * exc (sorted G (m + 1) r) N ≤ (m + 1) * exc (x (sec σ k B)) N := calc
    _ = ∑ _ ∈ range r, exc (sorted G (m + 1) r) N := by simp
    _ ≤ ∑ a ∈ range r, exc (sorted G (m + 1) (a + 1)) (sorted (fun _ => N) (m + 1) (a + 1)) :=
      sum_le_sum fun a h => excess_mono₃ (sorted_antitone _ _ (mem_range.1 h)) (sorted_le (by simp) a.succ_pos)
    _ ≤ _ := by grw [sum_le_sum_of_subset_of_nonneg (range_mono hi) (by simp), sum_excess_sorted_le₂]; simp [same]
  have three : (rk B - ε) * exc (sorted G (m + 1) r) N ≤ exc (x (sec σ k B)) N :=
    le_of_mul_le_mul_left (a := (m + 1 : ℝ)) (by nlinarith [exc_nonneg (sorted G (m + 1) r) N]) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left one (by linarith)).trans three)
  have := corank_nonneg N
  have : 0 ≤ (1 - rk B + ε) * (ε * (corank N + 2)) := mul_nonneg (by linarith [rk_le_one B]) (by positivity)
  linarith

theorem enough {B : L.Sub ι} (h : Off σ B) (hε : 0 < ε) : ∀ᶠ k in atTop,
    ∀ {F : Lin} [Tensor F] {P : Class L} (x : PPoint C.toClass P F) (S) (N : F.Sub (Fin k)), On Sᶜ B → On S N →
      (rk B - ε) * corank N - ε ≤ exc (x (σ.Γ k (sheaf B))) (N.left ι) := by
  cases isEmpty_or_nonempty ι
  · refine .of_forall fun k F _ P x S N _ _ => le_trans ?_ (exc_nonneg ..)
    have : rk B ≤ 0 := by simpa using rk_le_card B
    nlinarith [corank_nonneg N]
  have pos : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨T, c, o⟩ := exists_on B
  obtain ⟨Φ, p, m, oΦ⟩ := C.ample.exists_packing ι (σ.countable.union c)
  obtain ⟨U, lU, cU, oU⟩ := On.exists_countable oΦ
  have oσ : On σ.sitesᶜ Φ := On.mono oΦ (by simp)
  obtain ⟨V, cV, dV, H⟩ := sharp ((Off σ).pack (Off.const m oσ) h) (ε := ε / 2 / Nat.card ι) (by positivity)
  filter_upwards [H] with k H F _ P x S N oB n
  have cΓ := σ.const_Γ k (sheaf B)
  have main (N : F.Sub (Fin k)) (n : On (U ∪ V)ᶜ N) : (rk B - ε) * corank N - ε ≤ exc (x (σ.Γ k (sheaf B))) (N.left ι) := by
    have p' := x.isPacking m p
    have i : Indep N (x Φ) := On.indep n (x.on (x.le m) oU) (by grind)
    have a := H x N (On.mono n (by simp))
    have e := (p'.along (Fin k)).excess_pack_eq_mul_rank (X' := N.left ι)
      (On.indep_compl (x.on (x.le cΓ) (σ.on_Γ (lies_sheaf o))) (x.on (x.le m) oΦ)).base (Indep.base (by indep))
    rw [p'.pack_left i, p'.rk_base, ← x.map_packAlong m, ← x.map_pack_const (Class.packAlong _ m) cΓ] at e
    grw [x.mono (x.le (const_sec ..)) (x.le (Class.pack _ (Class.packAlong _ m) cΓ)) (sec_pack_le h p m oσ), e,
      p.rk_pack (On.indep_compl (On.inr o) oΦ), le_mul_inv_iff₀ pos] at a
    exact a.trans_eq' (by field_simp)
  obtain ⟨S', l, c', n⟩ := On.exists_countable n
  obtain ⟨T', l', c, o⟩ := On.exists_countable oB
  obtain ⟨g, fix, d⟩ := exists_copy (σ.countable.union c) (c'.mono (Set.sdiff_subset (t := σ.sites))) (cU.union cV) (by grind)
  have fix' s (m : s ∈ σ.sites) := fix s (.inl m)
  have := main (perm g N) (On.mono (On.copy (T := S' \ σ.sites) (On.mono n (by simp)) fix')
    (Set.union_subset (by grind) d.subset_compl_left))
  rw [← (perm g).excess_hom_eq, ← x.map_perm g (x.le cΓ), ← σ.Γ_move _ _ fix', move_sheaf, On.fixed o fun s m => fix s (.inr m)]
  simpa [corank] using this

theorem enough_at {B : L.Sub ι} (h : Off σ B) (x : PPoint C.toClass P F) : Enough (fun k => x (σ.Γ k (sheaf B))) (rk B) σ.sites :=
  fun ε hε => (enough h hε).mono fun k H N n => by rw [defect]; linarith [H x _ N h.2.2 n]

end GaussianFoundations.Fibres
