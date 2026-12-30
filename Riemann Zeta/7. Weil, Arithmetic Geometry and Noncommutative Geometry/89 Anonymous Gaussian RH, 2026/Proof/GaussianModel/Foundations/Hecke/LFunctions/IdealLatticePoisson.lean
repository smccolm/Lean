-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.Poisson

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Real Matrix Module ComplexConjugate
open ComplexEmbedding (conjugate)
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K]

/-- `ec (Algebra.trace ℚ K y)`, as used in `HeckeCharacters₂.tr_add`, `HeckeCharacters₂.tr_eq_one`. -/
def tr (y : K) : ℂ := ec (Algebra.trace ℚ K y)

theorem tr_add (y z : K) : tr (y + z) = tr y * tr z := by simp [tr, additiveCharacter_add₂]

theorem tr_eq_one {y : K} : tr y = 1 ↔ ∃ n : ℤ, Algebra.trace ℚ K y = n :=
  additiveCharacter_eq_one.trans (exists_congr fun n => by norm_cast)

variable (K) in
/-- `differentIdeal ℤ (𝓞 K)`, as used in `HeckeCharacters₂.mem_dual`, `HeckeCharacters₂.Harmonic.poisson`. -/
abbrev diff : Ideal (𝓞 K) := differentIdeal ℤ (𝓞 K)

theorem mem_dual {𝔞 𝔟 : Ideal (𝓞 K)} {δ : 𝓞 K} (h : δ ≠ 0) (e : 𝔞 * 𝔟 * diff K = .span {δ}) (y : K) :
    (∀ a ∈ 𝔞, tr (y * a) = 1) ↔ ∃ b ∈ 𝔟, (b : K) / δ = y := by
  have ha : (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 fun k => by
    simp [k, eq_comm (a := ⊥), h] at e
  have hd := FractionalIdeal.dual_ne_zero ℤ ℚ (one_ne_zero (α := FractionalIdeal (𝓞 K)⁰ K))
  have : (𝔟 : FractionalIdeal (𝓞 K)⁰ K) = .spanSingleton _ (δ : K) * FractionalIdeal.dual ℤ ℚ 𝔞 := by
    rw [← FractionalIdeal.coeIdeal_span_singleton, ← e, FractionalIdeal.dual_eq_mul_inv, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_mul, coeIdeal_differentIdeal ℤ ℚ]
    field_simp
  have hδ : (δ : K) ≠ 0 := by simpa using h
  have := congrArg ((δ : K) * y ∈ ·) this
  simp only [FractionalIdeal.mem_singleton_mul, mul_right_inj' hδ, exists_eq_right', FractionalIdeal.mem_dual ha,
    FractionalIdeal.mem_coeIdeal, eq_iff_iff] at this
  simp only [div_eq_iff hδ, mul_comm y δ, tr_eq_one]
  refine .trans ?_ this.symm
  simp [eq_comm (a := Algebra.trace ℚ K _)]

/-- Construction for ideal lattice poisson used in `HeckeCharacters₂.coords_dot`, `HeckeCharacters₂.coords_apply`. -/
def coords (r : (K →+* ℂ) → ℝ) (s : ℝ) : K →ₗ[ℚ] (K →+* ℂ) → ℝ :=
  (AddMonoidHom.mk' (fun a σ => r σ * ((σ a).re + s * (σ a).im)) fun a b => by ext; simp; ring).toRatLinearMap

theorem coords_apply (r s) (a : K) (σ) : coords r s a σ = r σ * ((σ a).re + s * (σ a).im) := rfl

theorem sum_conjugate {f g : (K →+* ℂ) → ℝ} (h : ∀ σ, f σ + f (conjugate σ) = 2 * g σ) : ∑ σ, f σ = ∑ σ, g σ := by
  have := Finset.sum_congr (s₁ := .univ) rfl fun σ _ => h σ
  rw [Finset.sum_add_distrib, (ComplexEmbedding.involutive_conjugate K).bijective.sum_comp, ← Finset.mul_sum] at this
  linarith

theorem coords_dot {r r' : (K →+* ℂ) → ℝ} (h : ∀ σ, r σ * r' σ = 1) (a b : K) :
    coords r (-1) a ⬝ᵥ coords r' 1 b = Algebra.trace ℚ K (a * b) := by
  have := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := a * b))
  rw [eq_ratCast, Complex.ratCast_re, Complex.re_sum, ← (RingHom.equivRatAlgHom K ℂ).sum_comp] at this
  refine .trans (sum_conjugate fun σ => ?_) this.symm
  simp only [coords_apply, mul_mul_mul_comm (r _), h]
  simp; ring

@[to_additive]
theorem prod_places {M : Type*} [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ σ : K →+* ℂ, f (.mk σ) = ∏ v, f v ^ v.mult := by
  rw [← Finset.prod_fiberwise' _ InfinitePlace.mk]
  simp [InfinitePlace.card_filter_mk_eq]

variable (K) in
/-- Structure for ideal lattice poisson with fields `σ`, `k`, `mk_eq`, `le`. See `HeckeCharacters₂.Harmonic.poisson`. -/
structure Harmonic where
  /-- Field of `Harmonic` used by `HeckeCharacters₂.Harmonic.orthogonal`, `HeckeCharacters₂.Harmonic.gauss_coords`. -/
  σ : InfinitePlace K → K →+* ℂ
  /-- Field of `Harmonic` used by `HeckeCharacters₂.Harmonic.gauss_coords`, `HeckeCharacters₂.Harmonic.bell`. -/
  k : InfinitePlace K → ℕ
  mk_eq (v) : InfinitePlace.mk (σ v) = v
  le {v} : v.IsReal → k v ≤ 1

/-- `exp (x v / v.mult)`, as used in `HeckeCharacters₂.Harmonic.gauss_coords`, `HeckeCharacters₂.Harmonic.bell`. -/
def radius (x : InfinitePlace K → ℝ) (v : InfinitePlace K) : ℝ := exp (x v / v.mult)

namespace Harmonic
variable (P : Harmonic K)

/-- Construction for ideal lattice poisson used in `HeckeCharacters₂.Harmonic.poisson`, `Statement.Hecke.bell`. -/
def bell (x : InfinitePlace K → ℝ) (a : K) : ℂ :=
  ∏ v, (radius x v * P.σ v a) ^ P.k v * (exp (-π * (v.mult * (radius x v * v a) ^ 2)) : ℝ)

/-- Construction for ideal lattice poisson used in `HeckeCharacters₂.Harmonic.orthogonal`, `HeckeCharacters₂.Harmonic.gauss_coords`. -/
def form (σ : K →+* ℂ) : (K →+* ℂ) → ℂ :=
  Pi.single σ ((1 + Complex.I) / 2) + Pi.single (conjugate σ) ((1 - Complex.I) / 2)

/-- Construction for ideal lattice poisson used in `HeckeCharacters₂.Harmonic.orthogonal`, `HeckeCharacters₂.Harmonic.gauss_coords`. -/
def factors : Finset ((_ : InfinitePlace K) × ℕ) := Finset.univ.sigma fun v => .range (P.k v)

theorem orthogonal : (P.factors : Set ((_ : InfinitePlace K) × ℕ)).Pairwise fun i j =>
    form (P.σ i.1) ⬝ᵥ form (P.σ j.1) = 0 := by
  rintro ⟨v, i⟩ hi ⟨w, j⟩ hj ne
  have ne' : conjugate (P.σ w) ≠ P.σ v := fun e => by
    obtain rfl : w = v := by simpa [P.mk_eq] using congrArg InfinitePlace.mk e
    have := P.le (v := w) ⟨_, ComplexEmbedding.isReal_iff.2 e, P.mk_eq w⟩
    simp [factors] at hi hj ne; omega
  have inv := ComplexEmbedding.involutive_conjugate K
  have ne'' : P.σ w ≠ conjugate (P.σ v) := fun e => ne' (e ▸ inv _)
  simp only [form, dotProduct_add, dotProduct_single, Pi.add_apply, Pi.single_apply, ne', ne'', inv.injective.eq_iff]
  split_ifs <;> first | contradiction | simp [Complex.ext_iff] <;> norm_num

theorem gauss_coords (x) {s : ℝ} (hs : s ^ 2 = 1) (a : K) :
    gauss (fun i => form (P.σ i.1)) P.factors (coords (fun σ => radius x (.mk σ)) s a) =
      ∏ v, (radius x v * ((P.σ v a).re + s * (P.σ v a).im * Complex.I)) ^ P.k v *
        (exp (-π * (v.mult * (radius x v * v a) ^ 2)) : ℝ) := by
  rw [gauss, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← exp_sum, ← Finset.mul_sum, factors, Finset.prod_sigma]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    simp only [Finset.prod_const, Finset.card_range, lin_apply]
    congr 1
    change form _ ⬝ᵥ _ = _
    simp [form, coords_apply, P.mk_eq]; ring
  · congr 3
    simp only [← nsmul_eq_mul, ← sum_places]
    refine sum_conjugate fun σ => ?_
    simp [coords_apply, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    linear_combination 2 * radius x (.mk σ) ^ 2 * (σ a).im ^ 2 * hs

theorem poisson : ∃ c : ℂ, ∀ {𝔞 𝔟 : Ideal (𝓞 K)} {δ : 𝓞 K}, δ ≠ 0 → 𝔞 * 𝔟 * diff K = .span {δ} → ∀ x (a₀ : K),
    ∃ S, HasSum (fun a : 𝔞 => P.bell x (a₀ + a.1)) S ∧
      HasSum (fun b : 𝔟 => c * conj (P.bell (-x) (b.1 / δ)) * tr (b.1 / δ * a₀))
        (𝔞.absNorm * (exp (∑ v, x v) : ℝ) * S) := by
  let b₀ : Basis (K →+* ℂ) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  let J : Matrix (K →+* ℂ) (K →+* ℂ) ℝ := .of fun σ i => coords 1 1 (b₀ i : K) σ
  refine ⟨(-Complex.I) ^ P.factors.card / |J.det|, fun {𝔞 𝔟 δ} hδ e x a₀ => ?_⟩
  have ha : 𝔞 ≠ ⊥ := fun k => by simp [k, eq_comm (a := ⊥), hδ] at e
  have bI := 𝔞.selfBasis b₀ ha
  let j : 𝔞 →+ K := .mk' (fun a => a.1) (by simp)
  obtain ⟨b, hb⟩ : ∃ b : Basis (K →+* ℂ) ℚ K, ∀ i, b i = j (bI i) :=
    ⟨basisOfLinearIndependentOfCardEqFinrank ((LinearIndependent.iff_fractionRing ℤ ℚ).1
      (bI.linearIndependent.map_injOn j.toIntLinearMap (RingOfIntegers.coe_injective.comp Subtype.val_injective).injOn))
      (Embeddings.card K ℂ), by simp⟩
  let mat (r s) (b : Basis (K →+* ℂ) ℚ K) : Matrix (K →+* ℂ) (K →+* ℂ) ℝ := .of fun σ i => coords r s (b i) σ
  have vec (r s b) (q : _ → ℚ) : mat r s b *ᵥ (fun i => q i) = coords r s (b.equivFun.symm q) := by
    simp only [Basis.equivFun_symm_apply, map_sum, map_smul]
    ext σ; simp [mat, mulVec, dotProduct, Rat.smul_def, mul_comm]
  have inv (σ) : radius (-x) (.mk σ) * radius x (.mk σ) = 1 := by simp [radius, ← exp_add, neg_div]
  have det : |(mat (fun σ => radius x (.mk σ)) 1 b).det| = exp (∑ v, x v) * |J.det| * 𝔞.absNorm := by
    have : mat (fun σ => radius x (.mk σ)) 1 b =
        diagonal (fun σ => radius x (.mk σ)) * (J * (b₀.toMatrix (Subtype.val ∘ bI)).map Int.cast) := by
      ext σ i
      rw [diagonal_mul]
      change radius x (.mk σ) * _ = _
      have := congrArg (fun a : 𝓞 K => coords 1 1 (a : K) σ) (b₀.sum_repr (bI i))
      simp only [map_sum, map_zsmul] at this
      congr 1
      simpa [coords_apply, hb, j, J, Matrix.mul_apply, Basis.toMatrix_apply, mul_comm] using this.symm
    rw [this, det_mul, det_mul, det_diagonal, prod_places, ← Int.cast_det, ← Basis.det_apply,
      ← Ideal.natAbs_det_basis_change b₀ 𝔞 bI]
    simp [radius, ← exp_nat_mul, mul_div_cancel₀, ← exp_sum, mul_assoc]
  have F := fast_gauss (fun i : (_ : InfinitePlace K) × ℕ => form (P.σ i.1)) P.factors
  obtain ⟨S, h₁, h₂⟩ := F.poisson_matrix (hat_gauss _ P.orthogonal ▸ F.const_mul _)
    (M := mat (fun σ => radius x (.mk σ)) 1 b) (N := mat (fun σ => radius (-x) (.mk σ)) (-1) b.traceDual) (by
      ext i k
      refine (coords_dot inv _ _).trans ?_
      simp [one_apply, apply_ite, eq_comm]) fun i => b.equivFun a₀ i
  refine ⟨S, bI.equivFun.symm.toEquiv.hasSum_iff.1 (h₁.congr_fun fun n => ?_), ?_⟩
  · have := vec (fun σ => radius x (.mk σ)) 1 b (b.equivFun a₀ + fun i => (n i : ℚ))
    have e : b.equivFun.symm (fun i => (n i : ℚ)) = j (bI.equivFun.symm n) := by simp [hb, Int.cast_smul_eq_zsmul]
    simp only [Pi.add_apply, Rat.cast_add, Rat.cast_intCast, b.equivFun.symm.map_add, LinearEquiv.symm_apply_apply, e] at this
    refine .trans ?_ (congrArg _ this.symm)
    rw [P.gauss_coords x (one_pow 2)]
    simp only [Complex.ofReal_one, one_mul, Complex.re_add_im]; rfl
  have dual (y) : (∃ c ∈ 𝔟, (c : K) / δ = y) ↔ ∀ i, ∃ n : ℤ, b.traceDual.equivFun y i = n := by
    simp only [← mem_dual hδ e, Basis.equivFun_apply, Basis.traceDual_repr_apply, Algebra.traceForm_apply, hb, tr_eq_one]
    refine ⟨fun h i => h _ (bI i).2, fun h a m => ?_⟩
    choose n h using h
    refine ⟨∑ i, bI.repr ⟨a, m⟩ i * n i, ?_⟩
    rw [show (a : K) = _ from congrArg j (bI.sum_repr ⟨a, m⟩).symm]
    simp only [map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm, h]; simp
  choose n hn using fun c : 𝔟 => (dual _).1 ⟨c.1, c.2, rfl⟩
  have hc (c : 𝔟) : b.traceDual.equivFun.symm (fun i => (n c i : ℚ)) = c.1 / δ :=
    (LinearEquiv.symm_apply_eq _).2 (funext (hn c)).symm
  have bij : Function.Bijective n := ⟨fun c d k => by simpa [k, hc, hδ, -Basis.equivFun_symm_apply] using (hc c).symm, fun m => by
    obtain ⟨c, h, k⟩ := (dual (b.traceDual.equivFun.symm fun i => m i)).2 fun i => ⟨m i, by rw [LinearEquiv.apply_symm_apply]⟩
    exact ⟨⟨c, h⟩, funext fun i => by simpa only [k, LinearEquiv.apply_symm_apply, Int.cast_inj] using (hn ⟨c, h⟩ i).symm⟩⟩
  have hJ : J.det ≠ 0 := by
    let b : Basis (K →+* ℂ) ℚ K := b₀.localizationLocalization ℚ ℤ⁰ K
    refine (isUnit_det_of_left_inverse (B := (mat 1 (-1) b.traceDual)ᵀ) ?_).ne_zero
    ext i k
    refine (coords_dot (r := 1) (r' := 1) (by simp) _ _).trans ?_
    rw [show (b₀ k : K) = b k by simp [b]]
    simp [one_apply, apply_ite, eq_comm]
  convert ((Equiv.ofBijective n bij).hasSum_iff.2 h₂).div_const (|J.det| : ℝ) using 1
  · ext c
    have v := vec (fun σ => radius (-x) (.mk σ)) (-1) b.traceDual fun i => n c i
    simp only [Rat.cast_intCast, hc] at v
    have t : (pt (n c) ⬝ᵥ fun i => (b.equivFun a₀ i : ℝ)) = Algebra.trace ℚ K (c.1 / δ * a₀) := by
      conv_rhs => rw [← b.sum_equivFun a₀]
      simp only [Basis.equivFun_apply, Basis.traceDual_repr_apply, Algebra.traceForm_apply] at hn
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hn]
      simp [dotProduct, pt, mul_comm]
    have cj (z : ℂ) : z.re + (-1 : ℝ) * z.im * Complex.I = conj z := by simp [Complex.ext_iff]
    simp only [Function.comp, Equiv.ofBijective_apply, t, hat_gauss _ P.orthogonal]
    rw [show pt (n c) = fun i => (n c i : ℝ) from rfl, v, P.gauss_coords _ (by simp)]
    simp only [cj, bell, map_prod, map_mul, map_pow, Complex.conj_ofReal, tr]; ring
  · have : ((|J.det| : ℝ) : ℂ) ≠ 0 := by simpa using hJ
    rw [det]; push_cast; field_simp

end Harmonic
end GaussianFoundations.HeckeCharacters₂
