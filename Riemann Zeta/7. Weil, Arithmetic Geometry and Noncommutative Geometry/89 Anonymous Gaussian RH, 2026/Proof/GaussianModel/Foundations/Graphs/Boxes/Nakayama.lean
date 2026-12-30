import GaussianModel.Foundations.Graphs.Excess

namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X X₁ X₂ N N' : L.Sub ι} {ε : ℝ}

theorem le_of_forall_bdl_of_continuous {f g : L.Sub ι → ℝ} (h : ∀ X, Bdl X → f X ≤ g X) (cf : Continuous f) (cg : Continuous g) (X) : f X ≤ g X :=
  Degrees.dense.induction h (isClosed_le cf cg) X

theorem exc_map_eq_exc_comap (f : Mat κ ι) (X : L.Sub κ) (N : L.Sub ι) : exc (X.map f) N = exc X (N.comap f) := by
  have := rk_exact f (X ⊓ N.comap f)
  rw [inf_assoc, inf_eq_right.2 (comap_mono f bot_le), Lin.Sub.map_inf_comap] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

variable [Sheaves L] [Places L] {J J' : L.Place → ℝ}

theorem excMod_add (hJ : Integrable J) (hJ' : Integrable J') (d : ∀ v, J v = 0 ∨ J' v = 0) (X N : L.Sub ι) :
    excMod (J + J') X N = excMod J X N + excMod J' X N := by
  simp only [excMod, ← integral_add (integrable_excessUpToDepth X N hJ) (integrable_excessUpToDepth X N hJ')]
  congr with v; obtain h | h := d v <;> simp [h]

variable (hJ : Integrable J) (h0 : 0 ≤ᵐ[volume] J)
include hJ h0

theorem excMod_sub_le (hJ' : Integrable J') (l : J ≤ J') (X N : L.Sub ι) : excMod J' X N - excMod J X N ≤ exc X N * ((∫ v, J' v) - ∫ v, J v) := by
  rw [excMod, excMod, ← integral_sub (integrable_excessUpToDepth X N hJ') (integrable_excessUpToDepth X N hJ), ← integral_sub hJ' hJ, ← integral_const_mul]
  refine integral_mono_ae ((integrable_excessUpToDepth X N hJ').sub (integrable_excessUpToDepth X N hJ)) ((hJ'.sub hJ).const_mul _) (h0.mono fun v (p : 0 ≤ J v) => ?_)
  simp only [excessUpToDepth]
  rw [← Set.Ioc_union_Ioc_eq_Ioc p (l v), setIntegral_union (by simp) measurableSet_Ioc (integrableOn_excessAtDepth ..) (integrableOn_excessAtDepth ..),
    add_sub_cancel_left, ← Real.volume_real_Ioc_of_le (l v)]
  exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const (by simp) fun a _ => by simpa [abs_of_nonneg] using excessAt_le_excess X N v a)

theorem lenMod_map_sup (f : Mat κ ι) (F : L.Sheaf κ) (n : Neutral N) :
    lenMod J (F.map f ⊔ sheaf N) - rk N * ∫ v, J v = lenMod J (F ⊔ sheaf (N.comap f)) - rk (N.comap f) * ∫ v, J v := by
  have e : (F.map f ⊔ sheaf N).comap f = F ⊔ sheaf (N.comap f) := by
    rw [sheaf_comap f n.1]
    refine le_antisymm (fun x m => ?_) (sup_le (map_le_iff.1 le_sup_left) (comap_mono f le_sup_right))
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩ := Lin.Sub.mem_sup.1 m
    exact Lin.Sub.mem_sup.2 ⟨a, ha, x - a, by simpa [← e], by simp⟩
  have T := tail_eq_of_bijective f (F := F ⊔ sheaf (N.comap f)) (G := F.map f ⊔ sheaf N) (by rw [e, inf_eq_right.2 (le_sheaf_sat _)]) fun x m => by
    have : sheaf (sat (F.map f ⊔ sheaf N)) ≤ (sheaf ⊤).map f ⊔ sheaf N := by
      rw [← sheaf_map f Neutral.top, ← sheaf_sup (Neutral.map Neutral.top) n]
      exact sheaf_mono (Bdl.sup (Bdl.map Bdl.top) n.1) (by rw [Hom.map_sup, Hom.map_map, sat_sheaf n.1]; gcongr; simp)
    obtain ⟨_, ⟨a, -, rfl⟩, b, hb, rfl⟩ := Lin.Sub.mem_sup.1 (this m)
    have hb : b ∈ F.map f ⊔ sheaf N := le_sup_right (a := F.map f) hb
    refine Lin.Sub.mem_sup.2 ⟨_, Lin.Sub.mem_map.2 ⟨a, ?_, rfl⟩, b, hb, rfl⟩
    rw [← e, Hom.map_comap, sheaf_comap f (isBundle_sat _)]
    exact (add_mem_cancel_right (le_sheaf_sat _ hb)).1 m
  have r := exc_map_eq_exc_comap f (sat F) N
  simp only [sheafCorank, Hom.map_sup, Hom.map_map, sat_sheaf n.1, sat_sheaf (Bdl.comap n.1), exc] at T r
  rw [sub_eq_sub_iff_sub_eq_sub, lenMod, lenMod, ← integral_sub (integrable_lenTo _ hJ) (integrable_lenTo _ hJ), ← sub_mul, ← integral_const_mul]
  refine integral_congr_ae (h0.mono fun v (p : 0 ≤ J v) => ?_)
  simp only [lenTo]
  rw [← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..),
    integral_congr_ae (g := fun _ => rk N - rk (N.comap f)) (.of_forall fun a => by dsimp only; linarith [T v a])]
  simp [p, mul_comm]

theorem excMod_comap_le (f : Mat κ ι) (n : Neutral N) : ∀ X : L.Sub κ, excMod J X (N.comap f) ≤ excMod J (X.map f) N := by
  refine le_of_forall_bdl_of_continuous (fun X b => ?_) (continuous_excMod hJ h0 (by fun_prop) (by fun_prop)) (continuous_excMod hJ h0 (by fun_prop) (by fun_prop))
  rw [excMod_eq hJ h0 b (Bdl.comap n.1), excMod_eq hJ h0 (Bdl.map b) n.1, ← lenMod_map_sup hJ h0 f _ n]
  exact sub_le_sub_right (lenMod_mono hJ (sup_le_sup_right (le_sheaf (Bdl.map b) (by simp [b])) _)) _

theorem lenMod_sheaf_sup_le {F : L.Sheaf ι} (b : Bdl X) (l : F ≤ sheaf X) (G : L.Sheaf ι) :
    lenMod J (sheaf X ⊔ G) + ∫ v, J v * rk (image v F) ≤ lenMod J (F ⊔ G) + rk X * ∫ v, J v := by
  have : ∫ v, J v * rk (image v F) ≤ lenMod J F :=
    integral_mono_of_nonneg (h0.mono fun v p => mul_nonneg p (rk_nonneg _)) (integrable_lenTo F hJ) (h0.mono fun v p =>
      (mul_le_mul_of_nonneg_left (le_sub_comm.1 (tail_le_share F v 0)) p).trans (le_lenTo F v p))
  linarith [lenMod_sup_sub_le hJ l G, lenMod_sheaf h0 b]

theorem le_integral_rk (f : Mat κ ι) (X : L.Sub κ) {r : ℝ} (h : ∀ᵐ v, J v ≠ 0 → r ≤ rk ((val v X).map f)) :
    r * ∫ v, J v ≤ ∫ v, J v * rk ((val v X).map f) := by
  rw [mul_comm, ← integral_mul_const]
  refine integral_mono_ae (hJ.mul_const r) (integrable_mul_rk f hJ X) ((h.and h0).mono fun v h => ?_)
  by_cases z : J v = 0
  exacts [by simp [z], mul_le_mul_of_nonneg_left (h.1 z) h.2]

theorem excMod_map_le (f : Mat κ ι) {X : L.Sub κ} (b : Bdl X) (n : Bdl N) (h : ∀ᵐ v, J v ≠ 0 → val v (X.map f) = (val v X).map f) :
    excMod J (X.map f) N ≤ lenMod J ((sheaf X).map f ⊔ sheaf N) - rk N * ∫ v, J v := by
  have := lenMod_sheaf_sup_le hJ h0 (F := (sheaf X).map f) (Bdl.map (f := f) b) (le_sheaf (Bdl.map b) (by simp [b])) (sheaf N)
  simp only [image_map, image_sheaf _ b] at this
  linarith [excMod_eq hJ h0 (Bdl.map (f := f) b) n, le_integral_rk hJ h0 f X (r := rk (X.map f)) (h.mono fun v h z => by simp [← h z])]

theorem excMod_le_of_span (n : Bdl N) (l₁ : X₁ ≤ X) (l₂ : X₂ ≤ X) (l : X₁ ≤ N) (h : ∀ᵐ v, J v ≠ 0 → exc (val v X) (val v X₁ ⊔ val v X₂) ≤ ε) :
    excMod J X N ≤ excMod J X₂ N + ε * ∫ v, J v := by
  have c : Continuous fun X => excMod J X N := continuous_excMod hJ h0 continuous_id continuous_const
  have key (p : L.Sub ι × L.Sub ι × L.Sub ι) : excMod J (p.1 ⊔ (p.2.1 ⊔ p.2.2)) N + ∫ v, J v * rk ((val v (p.2.1.prod p.2.2)).map (.fst + .snd)) ≤
      excMod J p.2.1 N + excMod J p.2.2 N + rk (p.1 ⊔ (p.2.1 ⊔ p.2.2)) * ∫ v, J v := by
    revert p
    refine (Degrees.dense.prod (Degrees.dense.prod Degrees.dense)).induction (fun ⟨X, X₁, X₂⟩ ⟨(b : Bdl X), (b₁ : Bdl X₁), (b₂ : Bdl X₂)⟩ => ?_)
      (isClosed_le ((c.comp (by fun_prop)).add ((continuous_integral_rk _ hJ).comp (f := fun p : _ × L.Sub ι × L.Sub ι => p.2.1.prod p.2.2) (by fun_prop)))
        (((c.comp (by fun_prop)).add (c.comp (by fun_prop))).add (by fun_prop)))
    have B := Bdl.sup b (Bdl.sup b₁ b₂)
    have := lenMod_sheaf_sup_le hJ h0 (F := sheaf X₁ ⊔ sheaf X₂) B (le_sheaf B (by rw [Hom.map_sup, sat_sheaf b₁, sat_sheaf b₂]; exact le_sup_right)) (sheaf N)
    have s := lenMod_sup_sub_le hJ (le_sup_right (a := sheaf X₁) (b := sheaf N)) (sheaf X₂)
    rw [sup_right_comm, sup_comm (sheaf N)] at s
    simp only [image_sup, image_sheaf _ b₁, image_sheaf _ b₂] at this
    simp only [excMod_eq hJ h0 B n, excMod_eq hJ h0 b₁ n, excMod_eq hJ h0 b₂ n, Lax.map_prod, ← Lin.Sub.sup_eq_map]
    linarith [lenMod_sheaf h0 n]
  have key := key (X, X₁, X₂)
  have z := excMod_le_exc_mul_integral hJ h0 X₁ N
  simp only [sup_eq_left.2 (sup_le l₁ l₂), excess_eq_zero₂.2 l] at key z
  linarith [le_integral_rk hJ h0 (.fst + .snd) (X₁.prod X₂) (r := rk X - ε) (h.mono fun v h z => by
    rw [Lax.map_prod, ← Lin.Sub.sup_eq_map]; linarith [h z, rk_le_rk_add_excess (val v X) (val v X₁ ⊔ val v X₂), (val v).rk_eq X])]

theorem excMod_inf_le (n : Neutral N) (n' : Neutral N') : ∀ X, excMod J X (N ⊓ N') ≤ excMod J X N + excMod J X N' := by
  have c (N : L.Sub ι) : Continuous fun X => excMod J X N := continuous_excMod hJ h0 continuous_id continuous_const
  refine le_of_forall_bdl_of_continuous (fun X b => ?_) (c _) ((c _).add (c _))
  rw [excMod_eq hJ h0 b n.1, excMod_eq hJ h0 b n'.1, excMod_eq hJ h0 b (Bdl.inf n.1 n'.1), sheaf_inf n.1 n'.1]
  have := lenMod_mono hJ (sup_le_sup (le_sup_right (a := sheaf X) (b := sheaf N)) (le_sup_right (a := sheaf X) (b := sheaf N')))
  rw [← sheaf_sup n n', lenMod_sheaf h0 (Bdl.sup n.1 n'.1)] at this
  linarith [lenMod_sup_add_inf hJ (sheaf X ⊔ sheaf N) (sheaf X ⊔ sheaf N'), lenMod_mono hJ (sup_inf_le (a := sheaf X) (b := sheaf N) (c := sheaf N')),
    congrArg (· * ∫ v, J v) (rk_sup_add_inf N N')]

theorem le_excMod_inf (n : Bdl N) (n' : Bdl N') : ∀ X, excMod J X N + excMod J (X ⊓ N) N' ≤ excMod J X (N ⊓ N') := by
  have c (N : L.Sub ι) : Continuous fun X => excMod J X N := continuous_excMod hJ h0 continuous_id continuous_const
  refine le_of_forall_bdl_of_continuous (fun X b => ?_) ((c _).add ((c _).comp (by fun_prop))) (c _)
  grw [excMod_mono hJ h0 (le_refl (X ⊓ N)) (inf_le_right (a := N) (b := N'))]
  rw [excMod_eq hJ h0 b n, excMod_eq hJ h0 b (Bdl.inf n n'), excMod_eq hJ h0 (Bdl.inf b n) (Bdl.inf n n'), sheaf_inf n n', sheaf_inf b n]
  have := lenMod_sup_sub_le hJ (sup_le_sup_right (inf_le_left (a := sheaf X) (b := sheaf N)) (sheaf N ⊓ sheaf N')) (sheaf N)
  simp only [sup_assoc, inf_le_left, inf_le_right, sup_of_le_right] at this
  linarith [lenMod_sheaf h0 n]

end GaussianFoundations.Boxes
