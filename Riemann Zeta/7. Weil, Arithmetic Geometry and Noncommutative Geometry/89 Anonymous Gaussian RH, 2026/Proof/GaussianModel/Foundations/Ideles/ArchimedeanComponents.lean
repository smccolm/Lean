-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.Basic

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function mixedEmbedding InfinitePlace.Completion
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

/-- `AdeleRing (𝓞 K) K`, as used in `Ideles.fin_eq_ev`, `Ideles.ev_withArch`. -/
abbrev Adele := AdeleRing (𝓞 K) K

variable {K}

/-- Construction for archimedean components used in `Ideles.fin_eq_ev`, `Ideles.ev_withArch`. -/
def ev (v : Place K) : Adele K →+* v.adicCompletion K where
  toFun z := z.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Construction for archimedean components used in `Ideles.arch_withArch`, `Ideles.arch_archIdele`. -/
def arch : Adele K →+* mixedSpace K := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom.comp (RingHom.fst _ _)

/-- `((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm y, z.2)`, as used in `Ideles.ev_withArch`, `Ideles.arch_withArch`. -/
def withArch (y : mixedSpace K) (z : Adele K) : Adele K := ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm y, z.2)

@[simp] theorem arch_withArch (y) (z : Adele K) : arch (withArch y z) = y := (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply y
@[simp] theorem ev_withArch (v y) (z : Adele K) : ev v (withArch y z) = ev v z := rfl
@[simp] theorem arch_algebraMap (a : K) : arch (algebraMap K _ a) = mixedEmbedding K a :=
  (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K).symm
@[simp] theorem ev_algebraMap (v : Place K) (a : K) : ev v (algebraMap K _ a) = algebraMap K _ a := rfl
theorem fin_eq_ev (v : Place K) (x : Idele K) : (fin v x).1 = ev v x.1 := rfl

theorem Adele.ext {z z' : Adele K} (a : arch z = arch z') (f : ∀ v, ev v z = ev v z') : z = z' :=
  Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace K).injective a) (FiniteAdeleRing.ext K f)

theorem eventually_norm_le (z : Adele K) : ∀ᶠ v in cofinite, ‖ev v z‖ ≤ 1 := z.2.2.mono fun _ => mem_integers.1

theorem normAtPlace_arch (w : InfinitePlace K) (z : Adele K) : normAtPlace w (arch z) = ‖z.1 w‖ := by
  rcases w.isReal_or_isComplex with h | h
  · rw [normAtPlace_apply_of_isReal h]
    exact (isometry_extensionEmbeddingOfIsReal h).norm_map_of_map_zero (map_zero _) _
  · rw [normAtPlace_apply_of_isComplex h]
    exact (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) _

theorem norm_le_iff_normAtPlace {y : mixedSpace K} {r : ℝ} : ‖y‖ ≤ r ↔ ∀ w, normAtPlace w y ≤ r := by
  simp [norm_eq_sup'_normAtPlace]

theorem normAtPlace_le (w) (y : mixedSpace K) : normAtPlace w y ≤ ‖y‖ := norm_le_iff_normAtPlace.1 le_rfl w

theorem arch_eq_one_iff {x : Idele K} : arch x.1 = 1 ↔ ∀ w, inf w x = 1 :=
  (map_eq_one_iff _ (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective).trans
    ⟨fun h w => Units.ext (congrFun h w), fun h => funext fun w => congrArg Units.val (h w)⟩

@[fun_prop] theorem continuous_ev (v : Place K) : Continuous (ev v) := (RestrictedProduct.continuous_eval v).comp continuous_snd

@[fun_prop] theorem continuous_arch : Continuous (arch (K := K)) :=
  .prodMk (continuous_pi fun w => (isometry_extensionEmbeddingOfIsReal w.2).continuous.comp ((continuous_apply w.1).comp continuous_fst))
    (continuous_pi fun w => (isometry_extensionEmbedding w.1).continuous.comp ((continuous_apply w.1).comp continuous_fst))

theorem continuous_mixed_symm : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm := by
  refine continuous_pi fun w => AddMonoidHomClass.continuous_of_bound
    ((Pi.evalRingHom _ w).comp (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toRingHom : mixedSpace K →+* w.Completion) 1 fun y => ?_
  refine (normAtPlace_arch w (withArch y 0)).symm.trans_le ?_
  simpa using normAtPlace_le w y

@[fun_prop] theorem continuous_withArch {X : Type} [TopologicalSpace X] {f : X → mixedSpace K} {g : X → Adele K} (a : Continuous f)
    (b : Continuous g) : Continuous fun x => withArch (f x) (g x) :=
  (continuous_mixed_symm.comp a).prodMk (continuous_snd.comp b)

/-- Construction for archimedean components used in `Ideles.ev_archIdele`, `Ideles.archIdele_val`. -/
def archIdele : (mixedSpace K)ˣ →* Idele K :=
  Units.map ⟨⟨(withArch · 1), by apply Adele.ext <;> simp⟩, fun _ _ => by apply Adele.ext <;> simp⟩

theorem archIdele_val (y : (mixedSpace K)ˣ) : (archIdele y).1 = withArch y.1 1 := rfl
@[simp] theorem arch_archIdele (y : (mixedSpace K)ˣ) : arch (archIdele y).1 = y := arch_withArch ..
@[simp] theorem ev_archIdele (v) (y : (mixedSpace K)ˣ) : ev v (archIdele y).1 = 1 := rfl
@[simp] theorem fin_archIdele (v) (y : (mixedSpace K)ˣ) : fin v (archIdele y) = 1 := Units.ext rfl

theorem extensionEmbedding_of_arch {z : Adele K} {r : ℝ} (h : arch z = algebraMap ℝ _ r) (w : InfinitePlace K) :
    extensionEmbedding w (z.1 w) = r := by
  rcases w.isReal_or_isComplex with k | k
  · rw [← extensionEmbeddingOfIsReal_apply k]
    exact congrArg (fun y : mixedSpace K => (y.1 ⟨w, k⟩ : ℂ)) h
  · exact congrArg (fun y : mixedSpace K => y.2 ⟨w, k⟩) h

instance : T2Space (Adele K) :=
  .of_injective_continuous (f := fun z => (arch z, fun v => ev v z))
    (fun _ _ h => Adele.ext (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))) (by fun_prop)

end GaussianFoundations.Ideles
