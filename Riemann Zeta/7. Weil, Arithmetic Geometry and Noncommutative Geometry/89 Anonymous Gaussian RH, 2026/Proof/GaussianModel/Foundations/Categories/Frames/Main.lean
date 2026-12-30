import GaussianModel.Foundations.Categories.Frames.Existence
import GaussianModel.Foundations.Categories.Frames.Kernels

noncomputable section
namespace GaussianFoundations.Cat
open Filter Frames Bridge
variable {Z : Flow} {F : Family Z} {L : Lin} [World L] {K : Completion F.C L}

theorem Solved.exists_sums (R : Solved F K) (sat : K.Saturated) {Λ : LimitCategory (fun _ => F.C) R.ξ} {A : Z → _}
    (h : ∀ z, Λ.HasSubobjectLimit (F := F.copies.tame _) (fun n => F.A (z * Z.real (R.ξ n))) (A z)) {p : Words F.C → Prop} (e : ∀ᶠ t in long, p t) :
    ∃ (t : _) (τ : Widths R.σ (Words.chart Λ R.Λ K t)) (σ : OnSums Λ.strict (W := F.copies) A), p t ∧ σ.T = τ.T := by
  obtain ⟨s, thin⟩ := R.thin
  obtain ⟨t, ⟨e, ⟨τ⟩⟩, l⟩ := exists_long s (e.and (long_widths Λ R.σ sat))
  have thin : Thin K t R.σ := fun _ _ k _ g => (thin k g).imp fun _ => .imp_right fun h n => (h n).imp_right fun ⟨w, h, m⟩ => ⟨w, h, fun a x y => l n (m a x y)⟩
  exact ⟨t, τ, (atlas Λ thin).onSums τ (spec_strict Λ fun _ => R.spec) fun z => reg_of_to Λ thin (fun _ => R.spec) (h z).sum (R.to_A z) (by simp), e, rfl⟩

theorem solvedGivesSums : SolvedGivesSums := by
  rintro Z F L _ K R ⟨_, Λ, _, A, _, h⟩ sat rfl
  obtain ⟨-, -, σ, -⟩ := R.exists_sums sat h (eventually_true _); exact ⟨σ⟩

theorem solvedGivesKernels : SolvedGivesKernels := by
  rintro Z π F L _ K R ⟨_, Λ, _, A, _, h⟩ sat rfl κ
  have sep k := ((separable_kernels κ k).prod (TopologicalSpace.isSeparable_range (continuous_T R.σ k))).image continuous_inf
  obtain ⟨t, τ, σ, has, e⟩ := R.exists_sums sat h <|
    eventually_countable_forall.2 fun k => (long_closure Λ (Ω := R.Λ) (K := K) (sep k)).and (eventually_long_chart_surjOn Λ (Ω := R.Λ) (K := K) (sep k))
  suffices H : HasKernels κ (t.chart Λ R.Λ K) A by
    obtain ⟨κ', b⟩ := H.exists_kernels τ
    exact ⟨σ, e ▸ ⟨κ', by simpa only [b] using And.intro κ.exists_bump fun ψ => κ.weil (ψ := ψ)⟩⟩
  refine ⟨t.keeps .., fun k w p => (has k).1 ⟨(_, _), ⟨⟨_, p, rfl⟩, w, rfl⟩, rfl⟩, fun k w p => (has k).2 _ ⟨(_, _), ⟨⟨_, p, rfl⟩, w, rfl⟩, rfl⟩, fun k p ε z => ?_⟩
  choose tr const copy move using κ.translate
  obtain ⟨E, x, d⟩ := Class.closure_iff.1 (κ.algebraic k p).1 ε z
  obtain ⟨t', ⟨X, y, r⟩, l⟩ := exists_long (fun n => (t n).1) (long_expr K sat (V := F.copies) (fun _ => R.spec) (fun z => ⟨_, (h z).sum, R.to_A z⟩) tr const copy x)
  obtain ⟨q, e⟩ := (t'.converges Λ R.Λ K).exists_pad (t.converges Λ R.Λ K) (.of_forall fun n => word_le K _ _ (l n))
  exact ⟨_, q, _, X, chart_ext e, y, fun u => by rwa [r, ← move u k _ p, dist_comm, (tr u).dist_eq (κ.algebraic k p).1 (Constants.algebraic_of_expr x)]⟩

end GaussianFoundations.Cat
