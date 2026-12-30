-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Fibres.Defs
import GaussianModel.Foundations.Fibres.Packings
import GaussianModel.Foundations.RiemannRoch.Basic
import GaussianModel.Foundations.Orbits.Separation

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Places Filter Topology Finset Orbits Subgroup
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {v : L.Place} {u : Z} {S : Set Site}

theorem mem_stab_of_expr (h : ∀ B : L.Sub Unit, c.Expr B → On c.σ.sitesᶜ B → val v (c.tr u B) = val v B) : u ∈ c.stab v := by
  replace h (B : L.Sub Unit) (m : c.Expr B) : val v (c.tr u B) = val v B := by
    obtain ⟨g, o⟩ := exists_on_compl c.σ.countable B
    simpa [val_perm] using h _ (c.C.expr_perm g m) o
  intro ι _
  replace h (B : L.Sub ι) (m : c.Expr B) : c.place v (c.tr u B) = c.place v B := by
    cases isEmpty_or_nonempty ι
    · ext x; simp [Subsingleton.elim x 0]
    obtain ⟨S, n, o⟩ := exists_on B
    obtain ⟨Φ, p, k, o'⟩ := c.C.ample.exists_packing ι n
    have a := c.alg_of_expr m
    have b := c.alg_of_const k
    have i := On.indep_compl o o'
    have j := On.indep_compl (c.on_tr u o) o'
    have e := h (pack Φ B) (c.Expr.pack (Class.le_adjoin _ _ k) m)
    rw [show c.tr u (pack Φ B) = pack Φ (c.tr u B) by simp (disch := in_class) [pack], ← c.place_apply, ← c.place_apply,
      (c.place v).map_pack k p a i, (c.place v).map_pack k p (c.alg_tr u a) j, ← dist_eq_zero,
      ((c.place v).isPacking k p).dist_pack ((c.place v).indep (c.alg_tr u a) b j) ((c.place v).indep a b i)] at e
    simpa [Nat.card_pos.ne'] using e
  intro B m
  obtain ⟨Y, e, t⟩ := Class.closure_iff_seq.1 m
  have k := (val v).continuous (ι := ι) |>.tendsto
  exact tendsto_nhds_unique (((k _).comp (((c.tr u).tendsto_iff (.of_forall fun n => c.alg_of_expr (e n)) m).2 t)).congr fun n => h _ (e n)) ((k _).comp t)

variable (c) in
/-- Structure for closed orbits with fields `ι`, `Y`, `expr`, `off`. See `Curve.Family.dom`. -/
structure Family where
  /-- Field of `Family` used by `Curve.Family.dom`, `Curve.Family.on_span`. -/
  ι : Type
  [fintype : Fintype ι]
  /-- Field of `Family` used by `Curve.Family.dom`, `Curve.Family.on_span`. -/
  Y : ι → L.Sub Unit
  expr (i) : c.Expr (Y i)
  off (i) : On c.σ.sitesᶜ (Y i)

namespace Family
attribute [instance] fintype
variable (𝒴 𝒴' : c.Family)

/-- Construction for closed orbits used in `Curve.Family.on_span`, `Curve.Family.share`. -/
def span (v : L.Place) (z : Z) : (Fib v).Sub Unit := univ.sup fun i => val v (c.tr z (𝒴.Y i))

/-- `rk (𝒴.span v z)`, as used in `Curve.Family.share_mul`, `Curve.Family.continuous_share`. -/
def share (v : L.Place) (z : Z) : ℝ := rk (𝒴.span v z)

/-- Construction for closed orbits used in `Curve.Family.const_sections`, `Curve.Family.exists_mul`. -/
def sections (u : Z) (k : ℕ) : L.Sub (Fin k) := univ.sup fun i => (c.σ.Γ k (Sheaf.sheaf (c.tr u (𝒴.Y i)))).reindex (.prodPUnit _)

theorem const_sections (u k) : c.C (𝒴.sections u k) := c.C.toClass.finsetSup fun _ _ => c.C.toClass.reindex (c.σ.const_Γ ..)

theorem dom (u i) : c.σ.Dom (Sheaf.sheaf (c.tr u (𝒴.Y i))) :=
  c.σ.dom_sheaf (c.reg_of_alg (c.alg_tr u (c.alg_of_expr (𝒴.expr i)))) (c.on_tr u (𝒴.off i))

@[fun_prop] theorem continuous_share (v) : Continuous (𝒴.share v) :=
  continuous_rk.comp (.finset_sup_apply fun _ _ => (val v).continuous.comp (c.continuous_tr _))

theorem share_mul (h : u ∈ c.stab v) (z) : 𝒴.share v (z * u) = 𝒴.share v z := by simp only [share, span, c.val_tr_mul h]

theorem on_span (h : ∀ i, On S (𝒴.Y i)) (v z) : On S (𝒴.span v z) := (On S).finsetSup fun i _ => on_val v (c.on_tr z (h i))

theorem exists_one : ∃ 𝒴 : c.Family, ∀ v z, 𝒴.share v z = 1 := ⟨⟨Unit, fun _ => ⊤, by simp, by simp⟩, by simp [share, span]⟩

theorem exists_copy : ∃ (𝒲 : c.Family) (S : Set Site), (∀ i, On S (𝒴.Y i)) ∧ (∀ i, On Sᶜ (𝒲.Y i)) ∧ 𝒲.share = 𝒴'.share := by
  obtain ⟨S, n, o⟩ := exists_on_family 𝒴.Y
  obtain ⟨T, n', o'⟩ := exists_on_family 𝒴'.Y
  obtain ⟨g, d⟩ := Site.exists_disjoint n' (c.σ.countable.union n)
  rw [Set.disjoint_union_left] at d
  refine ⟨⟨𝒴'.ι, fun i => perm g (𝒴'.Y i), fun i => c.C.expr_perm g (𝒴'.expr i), fun i => On.compl (On.image (o' i) g) d.1⟩, S, o,
    fun i => On.compl (On.image (o' i) g) d.2, ?_⟩
  ext; simp only [share, span, c.tr_perm, val_perm, ← Hom.map_finsetSup, Emb.rk_eq]

theorem exists_mul : ∃ 𝒲 : c.Family, (∀ v z, 𝒲.share v z = 𝒴.share v z * 𝒴'.share v z) ∧ ∀ u k, 𝒲.sections u k ≤ 𝒴.sections u k := by
  obtain ⟨𝒲, S, a, b, e⟩ := 𝒴.exists_copy 𝒴'
  let P : c.Family := ⟨𝒴.ι × 𝒲.ι, fun i => 𝒴.Y i.1 ⊓ 𝒲.Y i.2, fun _ => c.Expr.inf (𝒴.expr _) (𝒲.expr _), fun _ => (On _).inf (𝒴.off _) (𝒲.off _)⟩
  refine ⟨P, fun v z => ?_, fun u k => Finset.sup_le fun i _ => le_sup_of_le (mem_univ i.1) <| reindex_mono <|
    c.σ.Γ_mono (P.dom u i) (𝒴.dom u i.1) (Sheaf.sheaf_mono (c.isBundle_of_expr (c.expr_tr u (𝒴.expr _)))
      ((c.tr u).mono (c.alg_of_expr (P.expr i)) (c.alg_of_expr (𝒴.expr _)) inf_le_left))⟩
  rw [← e, share, share, share, ← (On.indep_compl (𝒴.on_span a v z) (𝒲.on_span b v z)).rk_inf]
  congr 1
  refine (sup_product_left univ univ _).trans (.trans (sup_congr rfl fun i _ => ?_)
    (isProduct_inf.finsetSup fun i _ => On.indep_compl (on_val v (c.on_tr z (a i))) (𝒲.on_span b v z)).symm)
  have k j := On.indep_compl (c.on_tr z (a i)) (c.on_tr z (b j))
  refine .trans (sup_congr rfl fun j _ => ?_) (isProduct_inf.flip.finsetSup fun j _ => indep_val v (k j)).symm
  simpa [P, c.alg_of_expr, 𝒴.expr, 𝒲.expr] using val_inf_pow v (k j)

theorem exists_union : ∃ 𝒲 : c.Family, ∀ v z, 𝒲.share v z = 1 - (1 - 𝒴.share v z) * (1 - 𝒴'.share v z) := by
  obtain ⟨𝒲, S, a, b, e⟩ := 𝒴.exists_copy 𝒴'
  refine ⟨⟨𝒴.ι ⊕ 𝒲.ι, Sum.elim 𝒴.Y 𝒲.Y, Sum.rec 𝒴.expr 𝒲.expr, Sum.rec 𝒴.off 𝒲.off⟩, fun v z => ?_⟩
  rw [← e, share, share, share, ← (On.indep_compl (𝒴.on_span a v z) (𝒲.on_span b v z)).rk_sup]
  exact congrArg rk (sup_disjSum univ univ _)

end Family

theorem conj_mem_stab {v' θ} (e : ∀ (𝒴 : c.Family) z, 𝒴.share v z = 𝒴.share v' (z * θ)) (h : u ∈ c.stab v) : θ⁻¹ * u * θ ∈ c.stab v' :=
  mem_stab_of_expr fun B m o => by
    have := e ⟨Bool, fun i => c.tr (cond i (θ⁻¹ * u) θ⁻¹) B, fun _ => c.expr_tr _ m, fun _ => c.on_tr _ o⟩ 1
    simp only [Family.share, Family.span, Fintype.univ_bool, sup_insert, sup_singleton, cond, c.tr_tr, mul_one, one_mul, c.val_tr_mul h,
      inv_mul_cancel, c.tr_one, rk_sup_eq_dist, Spec.rk_eq, c.rk_tr, dist_self] at this
    exact dist_eq_zero.1 (by linarith)

variable (c) in
/-- Structure for closed orbits with fields `place`, `period`, `pos`, `stab_eq`. See `Curve.Periodic.isConj`. -/
structure Periodic where
  /-- Field of `Periodic` used by `Curve.Periodic.shares`, `Curve.Periodic.chain`. -/
  place : L.Place
  /-- Field of `Periodic` used by `Curve.Periodic.period_mk`, `Curve.Periodic.isConj`. -/
  period : Z
  pos : 0 < Z.pos period
  stab_eq : c.stab place = zpowers period

instance Periodic.setoid : Setoid c.Periodic where
  r v v' := ∃ θ, ∀ (𝒴 : c.Family) z, 𝒴.share v.place z = 𝒴.share v'.place (z * θ)
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨θ, e⟩ => ⟨θ⁻¹, by simp [e]⟩, fun ⟨θ, e⟩ ⟨θ', e'⟩ => ⟨θ * θ', by simp [e, e', mul_assoc]⟩⟩

variable (c) in
/-- `Quotient (Periodic.setoid (c := c))`, as used in `Curve.bezout`, `Curve.good_primes`. -/
abbrev Orbit : Type := Quotient (Periodic.setoid (c := c))

/-- `γ.out.period`, as used in `Curve.Periodic.period_mk`, `Curve.bezout`. -/
def Orbit.period (γ : c.Orbit) : Z := γ.out.period

namespace Periodic

theorem isConj {v v' : c.Periodic} : v ≈ v' → IsConj v.period v'.period := fun ⟨θ, e⟩ => by
  obtain ⟨m, a⟩ := mem_zpowers_iff.1 (v'.stab_eq ▸ conj_mem_stab e (v.stab_eq ▸ mem_zpowers v.period))
  obtain ⟨n, b⟩ := mem_zpowers_iff.1 (v.stab_eq ▸ conj_mem_stab (v' := v.place) (θ := θ⁻¹) (by simp [e]) (v'.stab_eq ▸ mem_zpowers v'.period))
  have p : m * Z.pos v'.period = Z.pos v.period := by simpa using congrArg Z.pos a
  have q : n * Z.pos v.period = Z.pos v'.period := by simpa using congrArg Z.pos b
  rw [← p, ← mul_assoc, mul_eq_right₀ v'.pos.ne'] at q
  obtain rfl := Int.eq_one_of_mul_eq_one_left (a := n) (b := m) (le_of_lt (by simpa [← p, v'.pos] using v.pos)) (mod_cast q)
  exact isConj_iff.2 ⟨θ⁻¹, by simp [← a]⟩

theorem period_mk [IsMulCommutative Z] (v : c.Periodic) : Orbit.period ⟦v⟧ = v.period := by
  obtain ⟨θ, e⟩ := isConj_iff.1 (isConj (Quotient.mk_out v))
  rwa [mul_comm' θ, mul_inv_cancel_right] at e

theorem shares : Shares fun (𝒴 : c.Family) (v : c.Periodic) => 𝒴.share v.place where
  boolean := ⟨fun _ _ => ⟨rk_nonneg _, rk_le_one _⟩, ⟨⟨Empty, nofun, nofun, nofun⟩, by simp [Family.share, Family.span]⟩,
    Family.exists_one.imp fun _ e _ => e _ _, fun 𝒴 𝒴' => (𝒴.exists_mul 𝒴').imp fun _ e _ => e.1 _ _, fun 𝒴 𝒴' => (𝒴.exists_union 𝒴').imp fun _ e _ => e _ _⟩
  continuous 𝒴 _ := 𝒴.continuous_share _
  translate 𝒴 u := ⟨⟨𝒴.ι, fun i => c.tr u (𝒴.Y i), fun i => c.expr_tr u (𝒴.expr i), fun i => c.on_tr u (𝒴.off i)⟩, by simp [Family.share, Family.span]⟩
  periodic v := ⟨v.period, v.pos, fun 𝒴 z n => 𝒴.share_mul (by simp [v.stab_eq]) z⟩

theorem eq_of_mem (v : c.Periodic) {s s' : Z} (m : s ∈ domain v.period) (m' : s' ∈ domain v.period) (h : s⁻¹ * s' ∈ c.stab v.place) : s = s' := by
  obtain ⟨n, e⟩ := mem_zpowers_iff.1 (v.stab_eq ▸ h)
  obtain rfl : n = 0 := (existsUnique_domain v.pos s).unique (by simpa [e]) (by simpa)
  exact inv_mul_eq_one.1 (by simp [← e])

end Periodic
end GaussianFoundations.Curve
