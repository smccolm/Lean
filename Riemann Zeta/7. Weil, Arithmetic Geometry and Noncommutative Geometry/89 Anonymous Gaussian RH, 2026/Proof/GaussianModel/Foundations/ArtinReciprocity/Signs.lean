-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

namespace GaussianFoundations.Artin
open NumberField Complex ComplexConjugate ComplexEmbedding

theorem near {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : AddSubgroup V} {w : V}
    (h : w ∈ Submodule.span ℝ (Λ : Set V)) : ∃ C, ∀ t : ℝ, ∃ e ∈ Λ, ‖e - t • w‖ ≤ C := by
  induction h using Submodule.span_induction with
  | mem w h =>
    refine ⟨‖w‖, fun t => ⟨⌊t⌋ • w, Λ.zsmul_mem h _, ?_⟩⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_sub_rev, ← sub_smul, norm_smul, Int.self_sub_floor, Real.norm_eq_abs, Int.abs_fract]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le
  | zero => exact ⟨0, fun t => ⟨0, Λ.zero_mem, by simp⟩⟩
  | add v w _ _ a b =>
    obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
    refine ⟨C + D, fun t => ?_⟩
    obtain ⟨e, he, a⟩ := a t; obtain ⟨f, hf, b⟩ := b t
    exact ⟨e + f, Λ.add_mem he hf, by rw [smul_add, add_sub_add_comm]; exact norm_add_le_of_le a b⟩
  | smul c w _ a => exact a.imp fun C a t => by simpa [mul_smul] using a (t * c)

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {r : ℕ}

/-- `∀ φ : F →+* ℝ, 0 < φ a`, as used in `Artin.pos_sq`, `Artin.Pos.norm`. -/
def Pos (a : F) : Prop := ∀ φ : F →+* ℝ, 0 < φ a

omit [NumberField F] in
theorem pos_sq {a : F} (h : a ≠ 0) : Pos (a ^ 2) := fun φ => by
  have := (map_ne_zero φ).2 h
  rw [map_pow]; positivity

theorem exists_signs (hr : 0 < r) (s : (F →+* ℝ) → ℝ) (h : ∀ φ, s φ ≠ 0) :
    ∃ t : 𝓞 F, (r : 𝓞 F) ∣ t - 1 ∧ ∀ φ : F →+* ℝ, 0 < φ t * s φ := by
  let f : 𝓞 F →+ ((F →+* ℝ) → ℝ) := .mk' (fun a φ => φ a) fun a b => by ext; simp
  have top : Submodule.span ℝ (f.range : Set ((F →+* ℝ) → ℝ)) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.2 ((linearIndependent_monoidHom (𝓞 F) ℝ).comp
      (fun φ : F →+* ℝ => (φ.comp (algebraMap (𝓞 F) F) : 𝓞 F →* ℝ))
      fun φ ψ e => IsFractionRing.ringHom_ext (A := 𝓞 F) (DFunLike.congr_fun e))
  obtain ⟨C, hC⟩ := near (w := fun φ => |s φ| / s φ) (top ▸ Submodule.mem_top)
  obtain ⟨_, ⟨a, rfl⟩, le⟩ := hC (C + 2)
  refine ⟨1 + r * a, by simp, fun φ => ?_⟩
  have le : |φ a - (C + 2) * (|s φ| / s φ)| ≤ C := (norm_le_pi_norm _ φ).trans le
  have : (1 : ℝ) ≤ r := mod_cast hr
  rw [show φ ((1 + r * a : 𝓞 F) : F) = 1 + r * φ a by simp]
  obtain n | p := (h φ).lt_or_gt
  · rw [abs_of_neg n, neg_div, div_self (h φ), abs_le] at le
    exact mul_pos_of_neg_of_neg (by nlinarith) n
  · rw [abs_of_pos p, div_self (h φ), abs_le] at le
    exact mul_pos (by nlinarith) p

/-- `⟨v φ + v (conjugate φ), v φ - v (conjugate φ)⟩`, as used in `Artin.exists_log`, `Artin.Pos.exists_log`. -/
def cx (v : (F →+* ℂ) → ℝ) (φ : F →+* ℂ) : ℂ := ⟨v φ + v (conjugate φ), v φ - v (conjugate φ)⟩

omit [NumberField F] in
theorem exists_log (u : (F →+* ℂ) → ℂ) (hc : ∀ φ, u (conjugate φ) = conj (u φ)) (h0 : ∀ φ, u φ ≠ 0)
    (hp : ∀ φ : F →+* ℝ, 0 < (u (ofRealHom.comp φ)).re) : ∃ v, ∀ φ, exp (cx v φ) = u φ := by
  let : LinearOrder (F →+* ℂ) := IsWellOrder.linearOrder WellOrderingRel
  let z (φ) := if φ ≤ conjugate φ then log (u φ) else conj (log (u (conjugate φ)))
  have hz (φ) : z (conjugate φ) = conj (z φ) := by
    simp only [z, show conjugate (conjugate φ) = φ from star_star φ]
    obtain l | e | l := lt_trichotomy (conjugate φ) φ
    · simp [l.le, l.not_ge]
    · have p := hp (IsReal.embedding e)
      rw [show ofRealHom.comp (IsReal.embedding e) = φ from RingHom.ext (IsReal.coe_embedding_apply e)] at p
      rw [e, ite_eq_left le_rfl, ← log_conj _ fun h => (arg_eq_pi_iff.1 h).1.not_gt p, ← hc, e]
    · simp [l.le, l.not_ge]
  refine ⟨fun φ => ((z φ).re + (z φ).im) / 2, fun φ => .trans (b := exp (z φ)) (congrArg _ ?_) ?_⟩
  · apply Complex.ext <;> simp only [cx, hz, conj_re, conj_im] <;> ring
  simp only [z]; split_ifs
  · exact exp_log (h0 φ)
  · rw [exp_conj, exp_log (h0 _), hc, conj_conj]

theorem Pos.exists_log {a : F} (h : Pos a) (h0 : a ≠ 0) : ∃ v, ∀ φ : F →+* ℂ, exp (cx v φ) = φ a :=
  Artin.exists_log _ (fun _ => rfl) (by simpa) h

theorem Pos.norm {a : E} (h : Pos a) (h0 : a ≠ 0) : Pos (Algebra.norm F a) := fun φ => by
  obtain ⟨v, hv⟩ := h.exists_log h0
  let := (ofRealHom.comp φ).toAlgebra
  have e : (φ (Algebra.norm F a) : ℂ) = exp (∑ τ : E →ₐ[F] ℂ, cx v τ) :=
    (Algebra.norm_eq_prod_embeddings F ℂ a).trans (by simp [exp_sum, hv])
  let c (τ : E →ₐ[F] ℂ) : E →ₐ[F] ℂ := ⟨conjugate τ, fun x => (congrArg conj (τ.commutes x)).trans (conj_ofReal _)⟩
  have i : Function.Involutive c := fun τ => AlgHom.ext fun x => conj_conj _
  have z : (∑ τ : E →ₐ[F] ℂ, cx v τ).im = 0 := by
    simp only [im_sum, cx, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (i.bijective.sum_comp fun τ => v τ).symm
  have := congrArg re e
  rw [ofReal_re, exp_re, z, Real.cos_zero] at this
  rw [this]; positivity

theorem dvd_intNorm_sub_one (hr : 0 < r) {a : 𝓞 E} (h : (r : 𝓞 E) ∣ a - 1) :
    (r : 𝓞 F) ∣ Algebra.intNorm (𝓞 F) (𝓞 E) a - 1 := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨y, i, e⟩ : ∃ y, IsIntegral ℤ y ∧ algebraMap F (AlgebraicClosure F) (Algebra.norm F (a : E)) = 1 + r * y := by
    rw [Algebra.norm_eq_prod_embeddings]
    refine Finset.prod_induction _ (fun x : AlgebraicClosure F => ∃ y, IsIntegral ℤ y ∧ x = 1 + r * y) ?_ ⟨0, isIntegral_zero, by simp⟩
      fun τ _ => ⟨τ b, map_isIntegral_int τ b.2, by simp [eq_add_of_sub_eq' hb]⟩
    rintro _ _ ⟨x, i, rfl⟩ ⟨y, j, rfl⟩
    exact ⟨x + y + r • (x * y), (i.add j).add ((i.mul j).nsmul r), by ring⟩
  have : algebraMap F (AlgebraicClosure F) ((Algebra.norm F (a : E) - 1) / r) = y := by simp [e, hr.ne']
  rw [← this, isIntegral_algebraMap_iff] at i
  obtain ⟨c, hc⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 i
  refine ⟨c, RingOfIntegers.coe_injective ?_⟩
  simp [hc, Algebra.algebraMap_intNorm (L := E), mul_div_cancel₀, hr.ne']

theorem dvd_norm_sub_one {a : 𝓞 F} (h : (r : 𝓞 F) ∣ a - 1) : (r : ℤ) ∣ Algebra.norm ℤ a - 1 := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, e⟩ := Algebra.norm_one_add_smul (r : ℤ) b
  rw [show a = 1 + (r : ℤ) • b by simp [← hb], e]
  exact ⟨Algebra.trace ℤ _ b + c * r, by ring⟩

end GaussianFoundations.Artin
