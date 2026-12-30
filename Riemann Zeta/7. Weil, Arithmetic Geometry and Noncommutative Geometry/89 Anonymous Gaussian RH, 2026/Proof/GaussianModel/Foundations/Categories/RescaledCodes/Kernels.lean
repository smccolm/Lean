import GaussianModel.Foundations.Categories.Completion.Basic
import GaussianModel.Foundations.Categories.RescaledCodes.FiniteOffsetTestObjects
import GaussianModel.Foundations.Assembly.CurveTheorems

noncomputable section
namespace GaussianFoundations.Cat
open Filter Probe
variable {Z : Flow} [IsMulCommutative Z] {π : Primes Z} {L L' : Lin} [World L] [World L'] [CurvesHaveGraphs] (lie : Z.Lie) (ind : π.Independent)
include lie ind

theorem kernels_of_curve (c : Curve L Z) (lip : c.Lipschitz) {d : PrimeDivisors L π.P} (l : Orbits.Lipschitz d c.A) : Nonempty (ModelKernelFamily π c.σ) := by
  obtain ⟨_, _, _, _, _, _⟩ := CurvesHaveGraphs.out c
  refine ⟨c.K, fun _ _ => by simp, fun h _ => c.comap_widen_K h _, fun p => c.rk_K_inf_T p |> fun h _ => h, fun k p q => c.K_sup p q k,
    fun u => ⟨c.tr u, by simp +contextual, by simp, fun k _ p => (c.K_shift p k u).symm⟩, fun V v => ?_, fun {ψ} b => ?_⟩
  · obtain ⟨t, l, l', s⟩ := c.S.exists_bump v
    have b := c.isBump_bump l l'
    exact ⟨_, ⟨b.1, b.2, b.3, b.4, _, fun h p z k w i => GraphHeights.out z l l' p i.1 i.2⟩, s⟩
  · exact Curve.IsBump.weil ⟨b.1, b.2, b.3, b.4, b.5.imp fun _ H h p z k => by simpa using! H h p z k k (by simp)⟩ lip l lie ind

theorem FiniteOffsetProbes.kernels {S : Set Site} {c : Code L π} (M : FiniteOffsetProbes S c.A) (s : S.Countable) (o : ∀ z, On S (c.A z)) (lip : c.Lipschitz) (f : c.Faithful)
    (same : ∀ i z z', dist (M.Y i z) (M.Y i z') = dist (c.A z) (c.A z')) (linear : ∃ C > 0, ∀ ε, M.depth ε = ε / C) {𝒰} {ξ : ℕ → ℝ}
    (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun n => (ξ n).exp) L') {A : Z → L'.Sub Unit} (t : ∀ z, Λ.To (fun n => c.A (z * Z.real (ξ n))) (A z))
    (σ : Sections Λ.constants A) (off : Disjoint σ.sites S) : Nonempty (ModelKernelFamily π σ) := by
  obtain ⟨b, C, h⟩ := c.exists_shape
  have h : Shape.Fits { b with sites := S, countable := s } C c.A := { h with on := o }
  have rich := M.rich h (fun i => ⟨M.on i, fun z => (M.rk_eq i z z).trans (h.rk_eq z), fun z z' => (same ..).trans (h.dist_eq z z'),
    fun z => (M.neutral i z).1, fun z => by simp [(M.neutral i z).2]⟩) Λ t
  obtain ⟨c', rfl, lip', -⟩ := (PrimeDivisors.InheritsDistanceBounds.limit (D₀ := c.toPrimeDivisors) (A₀ := c.A) Λ (fun _ => .self) (fun _ => rfl) t).exists_code h rich.1
  exact kernels_of_curve lie ind _ (rich.lipschitz_curve (h.injective rich.1 f.injective) σ (fun u n g z K h => c'.rk_translate g z (Λ.constants.neutral h) u)
    (fun z => On.compl (rich.on z) off) linear) (lip' lip).family

open Statement Bridge in
theorem Solved.kernels {F : Family Z} {K : Completion F.C L} (R : Solved F K) {τ δ} (r : Realizes τ δ (K.chart R.site R.spec)) (code : IsCode π τ F.A)
    (lip : IsLipschitz π τ F.A) (f : IsFaithful F.A) {A} (e : ∀ z, K.chart R.site R.spec (auxiliaryTransform (F.A z)) = A z) (M : FiniteOffsetProbes {R.site} A)
    (same : ∀ i z z', dist (M.Y i z) (M.Y i z') = dist (A z) (A z')) (linear : ∃ C > 0, ∀ ε, M.depth ε = ε / C) : Nonempty (ModelKernelFamily π R.σ) := by
  obtain ⟨c, -, e', lip', f'⟩ := r.exists_code code
  obtain rfl : c.A = A := funext fun z => (e' z).trans (e z)
  exact M.kernels lie ind (Set.countable_singleton _) (fun z => e z ▸ K.on_chart ..) (lip' lip) (f' f) same linear R.Λ (by simpa only [e] using R.to_A) R.σ
    (Set.disjoint_singleton_right.2 R.off)

end GaussianFoundations.Cat
