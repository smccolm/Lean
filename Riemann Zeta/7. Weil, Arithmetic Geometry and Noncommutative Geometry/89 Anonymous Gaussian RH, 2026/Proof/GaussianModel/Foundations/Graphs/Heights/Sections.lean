-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Heights.Relations
import GaussianModel.Foundations.RiemannRoch.Basic

noncomputable section
namespace GaussianFoundations.Heights
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {α β ι : Type} [Finite ι] {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) {k k' : ℕ}
  {w₀ w w₀' w' : ℝ} {S : Set Site} {J J' : Finset β}

/-- `(σ.Γw k w F).reindex (.prodPUnit _)`, as used in `Heights.on_sec`, `Heights.sec_mono`. -/
def sec (k : ℕ) (w : ℝ) (F : L.Sheaf Unit) : L.Sub (Fin k) := (σ.Γw k w F).reindex (.prodPUnit _)

theorem const_sec (k w F) : C (sec σ k w F) := C.reindex σ.const_Γw
theorem on_sec {F} (h : Lies S F) : On (σ.sites ∪ S) (sec σ k w F) := (On _).reindex (σ.on_Γw h)

/-- Conditions for sections with fields `regular`, `off`, `bdl`, `slopes`. See `Heights.count`. -/
structure Generator (w₀ : ℝ) (X : L.Sub ι) : Prop where
  regular : C.regular A X
  off : On σ.sitesᶜ X
  bdl : Bdl X
  slopes : SlopesGe 0 ⊥ X (-w₀)

variable {σ}

theorem sec_mono {F G} (hF : σ.Dom F) (hG : σ.Dom G) (l : F ≤ G) : sec σ k w F ≤ sec σ k w G := comap_mono _ (σ.Γw_mono hF hG l le_rfl)

theorem sec_inf_const {F} {Q : L.Sub Unit} (hF : σ.Dom F) (h : C Q) (o : On σ.sitesᶜ Q) : sec σ k w (F ⊓ sheaf Q) = sec σ k w F ⊓ Q.pow _ := by
  ext; simp [sec, Sections.Γw, σ.Γ_inf_const hF h o, and_right_comm]

theorem Generator.dom {X : L.Sub ι} (h : Generator σ w₀ X) : σ.Dom (sheaf X) := σ.dom_sheaf h.regular h.off

theorem Generator.h1_eq {X : L.Sub ι} (h : Generator σ w₀ X) (l : w₀ ≤ w) : h1 ⊥ X w = 0 := h.slopes.h1_eq (isSubbundlePair_bot h.bdl) (by linarith)

omit [World L] [Sheaves L] in
theorem reindex_finsetSup {κ : Type} [Finite κ] (e : ι ≃ κ) (X : β → L.Sub ι) : (J.sup X).reindex e = J.sup fun j => (X j).reindex e := by
  simp only [reindex_eq_map]
  induction J using Finset.cons_induction <;> simp [Lin.Sub.map_sup, *]

theorem exists_sum {X : β → L.Sub ι} (h : ∀ j ∈ J, Generator σ w₀ (X j)) (o : ∀ j ∈ J, On S (X j)) (k w) :
    ∃ (κ : Type) (_ : Finite κ) (P : L.Sub κ) (f : Mat κ ι), Generator σ w₀ P ∧ On S P ∧ (sheaf P).map f = (J.sup fun j => sheaf (X j)) ∧
      (σ.Γw k w (sheaf P)).map (f.right _) ≤ J.sup fun j => σ.Γw k w (sheaf (X j)) := by
  have h (j : J) := h j j.2
  have b j := (h j).bdl
  have e : (pi fun _ : J => (⊥ : L.Sub ι)) = ⊥ := by ext; simp [funext_iff]
  refine ⟨_, inferInstance, pi fun j : J => X j, .sumFst J, ⟨Class.pi _ fun j => (h j).regular, Class.pi _ fun j => (h j).off, Bdl.pi b, ?_⟩,
    Class.pi _ fun j => o j j.2, ?_, ?_⟩
  · rw [← step_eq_right (isSubbundlePair_bot (Bdl.pi b)), ← e, step_pi fun j => isSubbundlePair_bot (b j)]
    simp only [(step_eq_right (isSubbundlePair_bot (b _))).2 (h _).slopes]
  · classical
    rw [sheaf_pi b]
    refine le_antisymm ?_ (Finset.sup_le fun j hj x hx => ⟨fun p => if p.1 = ⟨j, hj⟩ then x p.2 else 0, mem_pi.2 fun a => ?_, by simp⟩)
    · rintro _ ⟨x, hx, rfl⟩
      rw [Mat.sumFst_app, ← Finset.sum_fn]
      exact sum_mem fun j _ => Finset.le_sup (f := fun j => sheaf (X j)) j.2 (mem_pi.1 hx j)
    · by_cases c : a = ⟨j, hj⟩ <;> simp [c, hx]
  · rw [sheaf_pi b]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Mat.right_app, Mat.sumFst_app]
    rw [← Finset.sum_fn]
    exact sum_mem fun j _ => Finset.le_sup (f := fun j => σ.Γw k w (sheaf (X j))) j.2
      ⟨(σ.mem_Γ_pi fun j => (h j).dom).1 hx.1 j, mem_left.2 fun i => mem_left.1 hx.2 (j, i)⟩

theorem two_copies {X X' : β → L.Sub Unit} {F F' I : L.Sheaf Unit} {ε : ℝ} (h : ∀ j ∈ J, Generator σ w₀ (X j))
    (h' : ∀ j ∈ J', Generator σ w₀ (X' j)) (o : ∀ j ∈ J, On S (X j)) (o' : ∀ j ∈ J', On Sᶜ (X' j)) (oI : Lies S I)
    (hF : (J.sup fun j => sheaf (X j)) = F) (hF' : (J'.sup fun j => sheaf (X' j)) = F')
    (c : 1 - rk (sat F) ≤ ε) (c' : 1 - rk (sat F') ≤ ε) (cI : 1 - rk (sat I) ≤ ε)
    (small : len (I ⊓ sheaf (sat F')) (F ⊔ F') ≤ ε * len (sheaf (sat F')) F') (w0 : 0 ≤ w₀) (l : 2 * w₀ ≤ w) (hk : w ≤ k) :
    w - height I - 3 * ε * w ≤ rk ((J.sup fun j => sec σ k w (sheaf (X j))) ⊔ J'.sup fun j => sec σ k w (sheaf (X' j))) := by
  obtain ⟨κ, _, P, f, g, o, e, s⟩ := exists_sum h o k w
  obtain ⟨κ', _, P', f', g', o', e', s'⟩ := exists_sum h' o' k w
  rw [hF] at e
  rw [hF'] at e'
  have ε0 : 0 ≤ ε := by linarith [rk_le_one (sat F)]
  have l' : w₀ ≤ w := by linarith
  have b := Bdl.prod g.bdl g'.bdl
  have E : (sheaf (P.prod P')).map (f.copair f') = F ⊔ F' := by
    rw [← e, ← e', sheaf_prod g.bdl g'.bdl]; ext z
    rw [mem_sup]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨_, hx.1, rfl⟩, _, ⟨_, hx.2, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩; exact ⟨Sum.elim x x', mem_prod.2 ⟨hx, hx'⟩, by simp⟩
  have le : (σ.Γw k w (sheaf (P.prod P'))).map ((f.copair f').right _) ≤ _ := (sup_le_sup s s').trans' <| by
    rw [sheaf_prod g.bdl g'.bdl]
    rintro _ ⟨x, ⟨hx, t⟩, rfl⟩
    rw [σ.Γ_prod g.dom g'.dom] at hx
    have hx := mem_prod.1 (mem_reindex.1 hx)
    exact mem_sup.2 ⟨_, ⟨_, ⟨hx.1, mem_left.2 fun i => mem_left.1 t (.inl i)⟩, rfl⟩, _,
      ⟨_, ⟨hx.2, mem_left.2 fun i => mem_left.1 t (.inr i)⟩, rfl⟩, by ext; simp⟩
  simp only [sec, ← reindex_finsetSup]
  rw [reindex_eq_map, reindex_eq_map, ← Lin.Sub.map_sup, ← reindex_eq_map, rk_reindex]
  refine le_trans ?_ (rk_mono le)
  rw [σ.rk_map_Γw _ (σ.dom_sheaf (Class.prod _ g.regular g'.regular) (Class.prod _ g.off g'.off)) (by linarith) hk, ← sheaf_ker,
    ← sheaf_inf b (by in_class), H0_bot_sheaf b, H0_bot_sheaf (by in_class)]
  have R {κ : Type} [Finite κ] {P : L.Sub κ} {f : Mat κ Unit} {F} (b : Bdl P) (e : (sheaf P).map f = F) :
      P.map f = sat F ∧ ht P - ht (P ⊓ ker f) = height F := by simp [← e, height_map_sheaf f b, sat_sheaf b]
  have a := h1_relations f f' g.bdl g'.bdl (On.indep_compl o o') g.slopes g'.slopes l
  have a₁ := h1_ker_le f g.bdl g.slopes w0 l'
  have a₂ := h1_ker_le f' g'.bdl g'.slopes w0 l'
  have a₃ := height_sup_le_of_small (e ▸ (Lies S).map (lies_sheaf o)) oI (e' ▸ (Lies _).map (lies_sheaf o')) ε0 small
  have a₄ := h0_sub_h1 ⊥ (P.prod P') w
  have a₅ := h1_prod (isSubbundlePair_bot g.bdl) (isSubbundlePair_bot g'.bdl) w
  rw [g.h1_eq l', g'.h1_eq l', show (⊥ : L.Sub κ).prod (⊥ : L.Sub κ') = ⊥ by ext; simp [funext_iff]] at a₅
  rw [← rk_exact (f.copair f'), (R b E).1] at a₄
  have n := h1_nonneg (isSubbundlePair_bot (Bdl.inf g.bdl (Bdl.comap (f := f) Bdl.bot))) w
  have n' := h1_nonneg (isSubbundlePair_bot (Bdl.inf g'.bdl (Bdl.comap (f := f') Bdl.bot))) w
  have p := height_nonneg F
  have p' := height_nonneg F'
  grw [(R g.bdl e).1, (R g'.bdl e').1, c, c'] at a
  grw [c, c', cI] at a₃
  rw [(R g.bdl e).2] at a₁
  rw [(R g'.bdl e').2] at a₂
  have r : 1 - ε ≤ rk (sat (F ⊔ F')) := by linarith [rk_mono (sat.mono (le_sup_left : F ≤ F ⊔ F'))]
  linarith [h0_sub_h1 ⊥ (P.prod P' ⊓ ker (f.copair f')) w, (R b E).2, mul_le_mul_of_nonneg_left a₁ ε0, mul_le_mul_of_nonneg_left a₂ ε0,
    mul_nonneg ε0 n', mul_le_mul_of_nonneg_left l ε0, mul_le_mul_of_nonneg_left r (w0.trans l')]

theorem rk_sup_sections {X : β → L.Sub ι} (h : ∀ j ∈ J, Generator σ w₀ (X j)) (w0 : 0 ≤ w₀) (l : w₀ ≤ w) (hk : w ≤ k) :
    rk (J.sup fun j => σ.Γw k w (sheaf (X j))) ∈ Set.Icc ((w - w₀) * rk (J.sup X)) (w * rk (J.sup X) - ht (J.sup X)) := by
  constructor
  · obtain ⟨κ, _, P, f, g, -, e, s⟩ := exists_sum h (fun _ _ => on_univ _) k w
    have a := σ.generation f g.dom w0 l hk
    rw [← Hom.map_map, e, Hom.map_finsetSup, Finset.sup_congr rfl fun j hj => sat_sheaf (h j hj).bdl, H1_bot_sheaf g.bdl, g.h1_eq le_rfl,
      sub_zero] at a
    exact a.trans ((excess_le_rk₂ ..).trans (rk_mono s))
  · have g : Generator σ w₀ (J.sup X) := ⟨Class.finsetSup _ fun j hj => (h j hj).regular, Class.finsetSup _ fun j hj => (h j hj).off,
      Class.finsetSup _ fun j hj => (h j hj).bdl, by simpa using SlopesGe.finsetSup (fun j hj => (h j hj).slopes) fun j hj => isSubbundlePair_bot (h j hj).bdl⟩
    refine (rk_mono (Finset.sup_le fun j hj => σ.Γw_mono (h j hj).dom g.dom (sheaf_mono g.bdl (Finset.le_sup hj)) le_rfl)).trans ?_
    rw [σ.rk_Γw g.dom (w0.trans l) hk, H0_bot_sheaf g.bdl, g.slopes.h0_eq (isSubbundlePair_bot g.bdl) (by linarith), ht_bot, rk_bot]
    linarith

theorem count {P P' : β → L.Sub Unit} (h : ∀ j ∈ J, Generator σ w₀ (P j)) (h' : ∀ j ∈ J, Generator σ w₀' (P' j)) (i : ∀ j ∈ J, Indep (P' j) (P j))
    (w0 : 0 ≤ w₀) (l : w₀ ≤ w) (hk : w ≤ k) (w0' : 0 ≤ w₀') (l' : w₀' ≤ w') (hk' : w' ≤ k') :
    ht (J.sup fun j => sec σ k w (sheaf (P j)) ⊓ (P' j).pow _) ≤ w' * rk (J.sup fun j => sec σ k w (sheaf (P j)) ⊓ (P' j).pow _) -
      (w - w₀) * rk (J.sup fun j => sec σ k' w' (sheaf (P' j)) ⊓ (P j).pow _) := by
  have side {P P' : β → L.Sub Unit} {w₀ w w₀' : ℝ} {k : ℕ} (k' w') (g : Equiv.Perm Site) (d : ∀ s ∈ σ.sites, g s ∉ σ.sites)
      (e : ∀ j ∈ J, perm g (P j) = P j) (e' : ∀ j ∈ J, On (g ⁻¹' σ.sitesᶜ) (P' j)) (h : ∀ j ∈ J, Generator σ w₀ (P j))
      (h' : ∀ j ∈ J, Generator σ w₀' (P' j)) (i : ∀ j ∈ J, Indep (P' j) (P j)) (w0 : 0 ≤ w₀) (l : w₀ ≤ w) (hk : w ≤ k) :
      let K := J.sup fun j => sec σ k' w' (sheaf (P' j)) ⊓ (P j).pow _
      rk (J.sup fun j => (sec σ k w (sheaf (P j))).tens (perm g (sec σ k' w' (sheaf (P' j))))) ∈ Set.Icc ((w - w₀) * rk K) (w * rk K - ht K) := by
    intro K
    have c j := C.perm g (const_sec σ k' w' (sheaf (P' j)))
    have o j hj : On σ.sitesᶜ (perm g (sec σ k' w' (sheaf (P' j)))) := on_perm.2 (On.mono (on_sec σ (lies_sheaf (e' j hj))) (Set.union_subset d le_rfl))
    have E : perm g K = J.sup fun j => perm g (sec σ k' w' (sheaf (P' j))) ⊓ (P j).pow _ := by
      rw [Hom.map_finsetSup]; exact Finset.sup_congr rfl fun j hj => by simp [e j hj]
    rw [← (perm g).rk_eq K, ← ht_perm g (X := K) (Bdl.finsetSup fun j hj => Bdl.inf (C.bundle_of_constant (const_sec ..)) (Bdl.pow (h j hj).bdl)), E]
    refine Set.mem_of_eq_of_mem (congrArg rk (Finset.sup_congr rfl fun j hj => ?_)).symm
      (rk_sup_sections (σ := σ) (J := J) (X := fun j => perm g (sec σ k' w' (sheaf (P' j))) ⊓ (P j).pow _) (fun j hj => ?_) w0 l hk)
    · rw [inf_comm, sheaf_inf (Bdl.pow (h j hj).bdl) (C.bundle_of_constant (c j)), sheaf_pow (h j hj).bdl, Sections.Γw,
        σ.Γ_inf_const (Class.pow _ (h j hj).dom) (c j) (o j hj)]
      ext x
      generalize perm g (sec σ k' w' (sheaf (P' j))) = X
      simp [σ.mem_Γ_pow (h j hj).dom, sec, Sections.Γw, forall_and]; tauto
    · have G := h j hj
      obtain ⟨S, a, b⟩ := i j hj
      have I := (On.indep_compl (on_sec σ (k := k') (w := w') (lies_sheaf a)) (Set.compl_union .. ▸ On.inter G.off b)).perm g
      rw [e j hj] at I
      exact ⟨Class.inf _ (C.regular_const (c j)) (Class.pow _ G.regular), Class.inf _ (o j hj) (Class.pow _ G.off), Bdl.inf (C.bundle_of_constant (c j)) (Bdl.pow G.bdl),
        by simpa using (adds_pow_sub (isSubbundlePair_bot (C.bundle_of_constant (c j))) G.bdl).ge (slopesGe_neutral (C.neutral (c j)) _) G.slopes⟩
  obtain ⟨V, off, cV, o⟩ := On.exists_countable_family (S := σ.sitesᶜ) (X := Sum.elim (fun j : J => P j) fun j : J => P' j)
    (by rintro (j | j); exacts [(h j j.2).off, (h' j j.2).off])
  obtain ⟨g, f, d⟩ := exists_copy cV σ.countable σ.countable (Set.subset_compl_iff_disjoint_right.1 off)
  have f' s (m : s ∈ V) : g⁻¹ s = s := Equiv.Perm.inv_eq_iff_eq.2 (f s m).symm
  have a := (side k' w' g (fun s m => d.notMem_of_mem_right ⟨s, m, rfl⟩) (fun j m => On.fixed (o (.inl ⟨j, m⟩)) f)
    (fun j m => On.mono (o (.inr ⟨j, m⟩)) fun s m => by rw [Set.mem_preimage, f s m]; exact off m) h h' i w0 l hk).1
  have b := (side k w g⁻¹ (fun s m n => d.notMem_of_mem_left m ⟨_, n, by simp⟩) (fun j m => On.fixed (o (.inr ⟨j, m⟩)) f')
    (fun j m => On.mono (o (.inl ⟨j, m⟩)) fun s m => by rw [Set.mem_preimage, f' s m]; exact off m) h' h (fun j m => (i j m).symm) w0' l' hk').2
  have := a.trans (b.trans_eq' (by
    rw [← (perm g).rk_eq, ← rk_reindex (.prodComm ..), Hom.map_finsetSup, reindex_finsetSup]
    congr 2; ext; simp [and_comm]))
  linarith

end GaussianFoundations.Heights
