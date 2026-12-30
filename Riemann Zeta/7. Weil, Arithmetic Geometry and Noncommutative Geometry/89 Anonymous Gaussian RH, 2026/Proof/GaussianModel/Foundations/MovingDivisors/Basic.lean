-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.MovingDivisors.Vanishing
import GaussianModel.Foundations.MovingDivisors.Sheaf
import GaussianModel.Foundations.Curve.PurePlaces
import GaussianModel.Foundations.Places.Length

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {ι : Type} {β : Type*} [Finite ι] {c : Curve L Z}
  [MovingDivisors c]

namespace Div
variable {D D' E E' : c.Div} {y : c.Point} {u : Z} {S S' : Set Z} {B : L.Sub ι}

omit [RegularDivisors L] in
theorem integrable (D : c.Div) (y) : Integrable (D y) := (D.regular y).integrable

omit [RegularDivisors L] in
theorem ext (h : ∀ᶠ y in c.generic, D y =ᵐ[volume] D' y) : D = D' := by
  obtain ⟨y, h, e⟩ := (h.and (D.dist_eq D')).exists
  rw [← dist_eq_zero, e]; exact integral_eq_zero_of_ae (h.mono fun v h => by simp [h])

omit [RegularDivisors L] in
theorem coe_of {J} (h : c.MovingDiv J) : ∀ᶠ y in c.generic, of J y =ᵐ[volume] J y := h.coe_of

omit [RegularDivisors L] in
theorem of_eq {J} (h : ∀ᶠ y in c.generic, D y =ᵐ[volume] J y) : of J = D :=
  ext (((D.moving.congr (h.mono fun _ => .symm)).coe_of.and h).mono fun _ h => h.1.trans h.2.symm)

omit [RegularDivisors L] in
theorem coe_zero : ∀ᶠ y in c.generic, (0 : c.Div) y =ᵐ[volume] 0 := (coe_add (0 : c.Div) 0).mono fun _ h => h.mono fun v h => by simpa using h

omit [RegularDivisors L] in
theorem le_iff : D ≤ D' ↔ ∀ᶠ y in c.generic, D y ≤ᵐ[volume] D' y := by
  rw [← sup_eq_right]
  exact ⟨fun e => (D.coe_sup D').mono fun y h => h.mono fun v h => by simpa [e] using h,
    fun l => ext ((l.and (D.coe_sup D')).mono fun y h => h.2.trans (h.1.mono fun _ => max_eq_right))⟩

instance : OrderBot c.Div where
  bot := 0
  bot_le D := le_iff.2 (coe_zero.mono fun y h => h.trans_le (.of_forall (D.nonneg y)))

omit [RegularDivisors L] in
@[simp] theorem bot_eq : (⊥ : c.Div) = 0 := rfl
omit [RegularDivisors L] in
@[simp] protected theorem zero_le (D : c.Div) : 0 ≤ D := bot_le

omit [RegularDivisors L] in
private theorem add_le_iff : D + E ≤ D' + E ↔ D ≤ D' := by
  simp only [le_iff]; apply eventually_congr
  filter_upwards [D.coe_add E, D'.coe_add E] with y a b; apply eventually_congr
  filter_upwards [a, b] with v a b; simp [a, b]

instance : IsOrderedCancelAddMonoid c.Div where
  add_le_add_left _ _ h _ := add_le_iff.2 h
  le_of_add_le_add_left E _ _ := by simp [add_comm E, add_le_iff]

omit [RegularDivisors L] in
theorem coe_sum (s : Finset β) (D : β → c.Div) : ∀ᶠ y in c.generic, ∀ᵐ v, (∑ b ∈ s, D b) y v = ∑ b ∈ s, D b y v := by
  induction s using Finset.cons_induction with
  | empty => exact coe_zero
  | cons b s _ ih =>
    filter_upwards [ih, (D b).coe_add (∑ b ∈ s, D b)] with y a b
    filter_upwards [a, b] with v a b; simp [a, b]

omit [RegularDivisors L] in
theorem coe_nsmul (n : ℕ) (D : c.Div) : ∀ᶠ y in c.generic, ∀ᵐ v, (n • D) y v = n * D y v := by simpa using coe_sum (.range n) fun _ => D

omit [RegularDivisors L] in
theorem coe_finsetSup (s : Finset β) (D : β → c.Div) : ∀ᶠ y in c.generic, ∀ᵐ v, ∀ a ≥ 0, s.sup D y v ≤ a ↔ ∀ b ∈ s, D b y v ≤ a := by
  induction s using Finset.cons_induction with
  | empty => exact coe_zero.mono fun _ h => h.mono fun _ h => by simp [h]
  | cons b s _ ih =>
    filter_upwards [ih, (D b).coe_sup (s.sup D)] with y a b
    filter_upwards [a, b] with v a b x p; simp [a x p, b]

omit [RegularDivisors L] in
theorem add_sup (E D D' : c.Div) : E + D ⊔ D' = (E + D) ⊔ (E + D') := ext <| by
  filter_upwards [E.coe_add (D ⊔ D'), D.coe_sup D', (E + D).coe_sup (E + D'), E.coe_add D, E.coe_add D'] with y a b c d e
  filter_upwards [a, b, c, d, e] with v a b c d e; simp [a, b, c, d, e, add_max]

omit [RegularDivisors L] in
theorem sup_add_inf (D D' : c.Div) : D ⊔ D' + D ⊓ D' = D + D' := ext <| by
  filter_upwards [(D ⊔ D').coe_add (D ⊓ D'), D.coe_sup D', D.coe_inf D', D.coe_add D'] with y a b c d
  filter_upwards [a, b, c, d] with v a b c d; simp [a, b, c, d]

omit [RegularDivisors L] in
theorem mass_eq (D : c.Div) : ∀ᶠ y in c.generic, ∫ v, D y v = D.mass := by
  filter_upwards [D.dist_eq 0, coe_zero] with y e h
  rw [mass, e]; exact integral_congr_ae (h.mono fun v h => by simp [h, abs_of_nonneg])

omit [RegularDivisors L] in
@[simp] theorem mass_nonneg (D : c.Div) : 0 ≤ D.mass := dist_nonneg
omit [RegularDivisors L] in
@[simp] theorem mass_zero : (0 : c.Div).mass = 0 := dist_self _
omit [RegularDivisors L] in
@[simp] theorem mass_eq_zero : D.mass = 0 ↔ D = 0 := dist_eq_zero
omit [RegularDivisors L] in
theorem abs_mass_sub_le (D D' : c.Div) : |D.mass - D'.mass| ≤ dist D D' := abs_dist_sub_le ..
omit [RegularDivisors L] in
@[fun_prop] theorem continuous_mass : Continuous (mass : c.Div → ℝ) := continuous_id.dist continuous_const

omit [RegularDivisors L] in
@[simp] theorem mass_add (D D' : c.Div) : (D + D').mass = D.mass + D'.mass := by
  obtain ⟨y, a, b, s, e⟩ := (D.mass_eq.and (D'.mass_eq.and ((D + D').mass_eq.and (D.coe_add D')))).exists
  rw [← a, ← b, ← s, integral_congr_ae e, integral_add' (D.integrable y) (D'.integrable y)]

omit [RegularDivisors L] in
@[simp] theorem mass_sum (s : Finset β) (D : β → c.Div) : (∑ b ∈ s, D b).mass = ∑ b ∈ s, (D b).mass := by
  induction s using Finset.cons_induction <;> simp [*]
omit [RegularDivisors L] in
@[simp] theorem mass_nsmul (n : ℕ) (D : c.Div) : (n • D).mass = n * D.mass := by simpa using mass_sum (.range n) fun _ => D
omit [RegularDivisors L] in
theorem mass_sup_add_inf (D D' : c.Div) : (D ⊔ D').mass + (D ⊓ D').mass = D.mass + D'.mass := by simp only [← mass_add, sup_add_inf]
omit [RegularDivisors L] in
theorem mass_sup_le (D D' : c.Div) : (D ⊔ D').mass ≤ D.mass + D'.mass := by simp [← mass_sup_add_inf D]

omit [RegularDivisors L] in
theorem dist_of_le (h : D ≤ D') : dist D D' = D'.mass - D.mass := by
  obtain ⟨y, a, b, e, l⟩ := (D.mass_eq.and (D'.mass_eq.and ((D'.dist_eq D).and (le_iff.1 h)))).exists
  rw [← a, ← b, dist_comm, e, ← integral_sub (D'.integrable y) (D.integrable y)]
  exact integral_congr_ae (l.mono fun v l => by simpa)

omit [RegularDivisors L] in
@[gcongr] theorem mass_mono (h : D ≤ D') : D.mass ≤ D'.mass := sub_nonneg.1 (dist_of_le h ▸ dist_nonneg)

omit [RegularDivisors L] in
private theorem dist_op {f : c.Div → c.Div → c.Div} {φ : ℝ → ℝ → ℝ} (e : ∀ D E, ∀ᶠ y in c.generic, ∀ᵐ v, f D E y v = φ (D y v) (E y v))
    (l : ∀ a b a' b', |φ a b - φ a' b'| ≤ |a - a'| + |b - b'|) (D E D' E') : dist (f D E) (f D' E') ≤ dist D D' + dist E E' := by
  obtain ⟨y, a, b, d, e, e'⟩ := ((D.dist_eq D').and ((E.dist_eq E').and (((f D E).dist_eq (f D' E')).and ((e D E).and (e D' E'))))).exists
  have i (D D' : c.Div) : Integrable fun v => |D y v - D' y v| := ((D.integrable y).sub (D'.integrable y)).abs
  rw [a, b, d, ← integral_add (i _ _) (i _ _)]
  exact integral_mono_ae (i _ _) ((i _ _).add (i _ _)) ((e.and e').mono fun v h => by simp only [h, l])

omit [RegularDivisors L] in
theorem dist_add_add (D E D' E' : c.Div) : dist (D + E) (D' + E') ≤ dist D D' + dist E E' := dist_op (φ := (· + ·)) coe_add (by grind) ..
omit [RegularDivisors L] in
theorem dist_sup_sup (D E D' E' : c.Div) : dist (D ⊔ E) (D' ⊔ E') ≤ dist D D' + dist E E' := dist_op (φ := max) coe_sup (by grind) ..
omit [RegularDivisors L] in
theorem dist_inf_inf (D E D' E' : c.Div) : dist (D ⊓ E) (D' ⊓ E') ≤ dist D D' + dist E E' := dist_op (φ := min) coe_inf (by grind) ..

omit [RegularDivisors L] in
private theorem continuous_op {f : c.Div → c.Div → c.Div} (h : ∀ a b c d, dist (f a b) (f c d) ≤ dist a c + dist b d) :
    Continuous fun p : c.Div × c.Div => f p.1 p.2 :=
  continuous_prod_of_continuous_lipschitzWith _ 1 (fun a => (LipschitzWith.mk_one fun b d => by simpa using h a b a d).continuous)
    fun b => .mk_one fun a d => by simpa using h a b d b

instance : ContinuousAdd c.Div := ⟨continuous_op dist_add_add⟩
instance : TopologicalLattice c.Div := { continuous_inf := continuous_op dist_inf_inf, continuous_sup := continuous_op dist_sup_sup }
instance : OrderClosedTopology c.Div := ⟨by simpa using isClosed_eq (continuous_sup (L := c.Div)) continuous_snd⟩

theorem rk_K (D : c.Div) (k : ℕ) : rk (D.K k) = max (k - D.mass) 0 := by
  obtain ⟨y, g, e⟩ := (D.good.and D.mass_eq).exists
  rw [← y.emb.rk_eq (g.dom k), g.apply_K, c.σ.vanLaws.rk_eq (D.regular y), e]

theorem rk_K_inf_T (D : c.Div) {k : ℕ} {w : ℝ} (l : w ≤ k) : rk (D.K k ⊓ c.σ.T k w) = max (w - D.mass) 0 := by
  obtain ⟨y, g, e, t⟩ := (D.good.and (D.mass_eq.and (c.eventually_dom (c.alg_of_const (c.σ.const_T k w))))).exists
  rw [← y.emb.rk_eq (y.Dom.inf (g.dom k) t), y.emb.map_inf (g.dom k) t, g.apply_K, y.map_const (c.σ.const_T k w),
    c.σ.vanLaws.rk_inf_T (D.regular y) l, e]

@[simp] theorem K_zero (k) : (0 : c.Div).K k = ⊤ := rk_eq_card.1 (by simp [rk_K])

@[simp] theorem K_sup (D D' : c.Div) (k) : (D ⊔ D').K k = D.K k ⊓ D'.K k := by
  obtain ⟨y, g, g', s, e⟩ := (D.good.and (D'.good.and ((D ⊔ D').good.and (D.coe_sup D')))).exists
  rw [← y.emb.eq_iff (s.dom k) (y.Dom.inf (g.dom k) (g'.dom k)), y.emb.map_inf (g.dom k) (g'.dom k), g.apply_K, g'.apply_K, s.apply_K,
    c.σ.vanLaws.congr e, c.σ.vanLaws.sup (D.regular y) (D'.regular y)]

theorem K_finsetSup (s : Finset β) (D : β → c.Div) (k) : (s.sup D).K k = s.inf fun b => (D b).K k := by
  induction s using Finset.cons_induction <;> simp [*]

@[gcongr] theorem K_anti (h : D ≤ D') (k) : D'.K k ≤ D.K k := by rw [← inf_eq_right, ← K_sup, sup_eq_right.2 h]

theorem comap_widen (D : c.Div) {j k} (h : j ≤ k) : (D.K k).comap (.widen h) = D.K j := by
  obtain ⟨y, g⟩ := D.good.exists
  rw [← y.emb.eq_iff (y.Dom.comap (g.dom k)) (g.dom j), y.emb.map_comap _ (g.dom k), g.apply_K, g.apply_K, c.σ.vanLaws.comap_widen]

@[simp] theorem on_K (D : c.Div) (k) : On c.σ.sites (D.K k) := (on_iff c.σ.countable).2 fun p h => by
  obtain ⟨y, g, d⟩ := (D.good.and (c.eventually_dom ((c.alg_perm (g := p)).2 (D.alg_K k)))).exists
  rw [← y.emb.eq_iff d (g.dom k), y.map_perm, g.apply_K, On.fixed (c.σ.vanLaws.on k _) h]

omit [RegularDivisors L] in
theorem Good.dist_K (g : D.Good y) (g' : D'.Good y) (k) : dist (D.K k) (D'.K k) = dist (c.σ.van k (D y)) (c.σ.van k (D' y)) := by
  rw [← g.apply_K, ← g'.apply_K, y.emb.dist_eq (g.dom k) (g'.dom k)]

theorem dist_K_le (D D' : c.Div) (k) : dist (D.K k) (D'.K k) ≤ dist D D' := by
  obtain ⟨y, g, g', e⟩ := (D.good.and (D'.good.and (D.dist_eq D'))).exists
  rw [g.dist_K g', e]; exact c.σ.dist_van_le (D.regular y) (D'.regular y) k

theorem eventually_dist_K (D D' : c.Div) : ∀ᶠ k in atTop, dist (D.K k) (D'.K k) = dist D D' := by
  obtain ⟨y, g, g', e⟩ := (D.good.and (D'.good.and (D.dist_eq D'))).exists
  simpa only [g.dist_K g', e] using c.σ.eventually_dist_van (D.regular y) (D'.regular y)

theorem ext_K (h : ∀ k, D.K k = D'.K k) : D = D' := by simpa [h, eq_comm] using (D.eventually_dist_K D').exists
@[fun_prop] theorem continuous_K (k) : Continuous fun D : c.Div => D.K k := (LipschitzWith.mk_one (dist_K_le · · k)).continuous

theorem excess_kernel_le_mass_sub (D D' : c.Div) (k) : exc (D.K k) (D'.K k) ≤ (D ⊔ D').mass - D.mass := by
  simpa [excess_eq_rank_sub_rank_inf₂, GaussianFoundations.dist_of_le, dist_of_le, dist_comm (D.K k)] using D.dist_K_le (D ⊔ D') k

theorem exc_sections_mem_Icc₂ (D : c.Div) (r : c.Reg B) (b : Bdl B) (o : On c.σ.sitesᶜ B) (k : ℕ) :
    exc (c.σ.Γ k (sheaf B)) ((D.K k).left ι) ∈ Set.Icc (rk B * D.mass - H1 ⊥ (sheaf B) (k - D.mass)) (rk B * D.mass) := by
  obtain ⟨y, g, e, t⟩ := (D.good.and (D.mass_eq.and (c.eventually_dom (c.alg_of_const (c.σ.const_Γ k (sheaf B)))))).exists
  rw [← y.emb.exc_apply_apply t (y.Dom.left (g.dom k)), y.emb.map_left (g.dom k), g.apply_K, y.map_const (c.σ.const_Γ _ _), ← e,
    ← lenMod_sheaf (D.regular y).nonneg b]
  exact ⟨sub_le_iff_le_add.2 (c.σ.vanLaws.lenMod_le (c.σ.dom_sheaf r o) (D.regular y) k),
    c.σ.vanLaws.excess_le_lenMod (c.σ.dom_sheaf r o) (D.regular y) k⟩

@[simp] theorem tr_one (D : c.Div) : D.tr 1 = D := ext_K (by simp)
@[simp] theorem tr_tr (D : c.Div) (u u') : (D.tr u).tr u' = D.tr (u * u') := ext_K (by simp)
@[simp] theorem tr_zero : (0 : c.Div).tr u = 0 := ext_K (by simp)

omit [RegularDivisors L] in
private theorem tr_op {f : c.Div → c.Div → c.Div} {φ} (e : ∀ D E, ∀ᶠ y in c.generic, f D E y =ᵐ[volume] (φ : _ → _ → _) (D y) (E y)) :
    (f D E).tr u = f (D.tr u) (E.tr u) := ext <| by
  filter_upwards [c.eventually_smul (e D E), e (D.tr u) (E.tr u)] with y a b
  simp only [coe_tr] at b ⊢; exact (a u).trans b.symm

omit [RegularDivisors L] in
@[simp] theorem tr_add : (D + E).tr u = D.tr u + E.tr u := tr_op coe_add
omit [RegularDivisors L] in
@[simp] theorem tr_sup : (D ⊔ E).tr u = D.tr u ⊔ E.tr u := tr_op coe_sup
omit [RegularDivisors L] in
@[simp] theorem tr_inf : (D ⊓ E).tr u = D.tr u ⊓ E.tr u := tr_op coe_inf
@[simp] theorem tr_nsmul (n : ℕ) : (n • D).tr u = n • D.tr u := by induction n <;> simp [succ_nsmul, *]
@[simp] theorem tr_sum (s : Finset β) (D : β → c.Div) : (∑ b ∈ s, D b).tr u = ∑ b ∈ s, (D b).tr u := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem tr_finsetSup (s : Finset β) (D : β → c.Div) : (s.sup D).tr u = s.sup fun b => (D b).tr u := by
  induction s using Finset.cons_induction <;> simp [*]
omit [RegularDivisors L] in
@[gcongr] theorem tr_mono (h : D ≤ D') (u) : D.tr u ≤ D'.tr u := by rw [← sup_eq_right, ← tr_sup, sup_eq_right.2 h]

@[simp] theorem dist_tr : dist (D.tr u) (D'.tr u) = dist D D' := by
  obtain ⟨k, a, b⟩ := (((D.tr u).eventually_dist_K (D'.tr u)).and (D.eventually_dist_K D')).exists
  simp [← a, ← b]

@[simp] theorem mass_tr : (D.tr u).mass = D.mass := by rw [mass, ← tr_zero (u := u), dist_tr]; rfl

theorem dist_K (D D' : c.Div) {k : ℕ} (l : (D ⊔ D').mass ≤ k) : dist (D.K k) (D'.K k) = dist D D' := by
  have e {k : ℕ} (l : (D ⊔ D').mass ≤ k) : dist (D.K k) (D'.K k) = 2 * (D ⊔ D').mass - D.mass - D'.mass := by
    have := rk_inf_eq_dist (D.K k) (D'.K k)
    simp only [← K_sup, rk_K] at this
    have := mass_mono (le_sup_left : D ≤ D ⊔ D'); have := mass_mono (le_sup_right : D' ≤ D ⊔ D'); grind
  obtain ⟨j, a, b⟩ := ((D.eventually_dist_K D').and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (D ⊔ D').mass)).exists
  rw [← a, e l, e b]

theorem uniformContinuous_tr (D : c.Div) : UniformContinuous D.tr := by
  obtain ⟨k, l⟩ := exists_nat_ge (D.mass + D.mass)
  have e u u' := (D.tr u).dist_K (D.tr u') (k := k) ((mass_sup_le ..).trans (by simpa))
  simpa only [Metric.uniformContinuous_iff, ← e, K_tr] using c.uniformContinuous_tr (D.K k)

@[fun_prop] theorem continuous_tr (D : c.Div) : Continuous D.tr := D.uniformContinuous_tr.continuous

omit [RegularDivisors L] in
@[simp] theorem good_tr : (D.tr u).Good y ↔ D.Good (u • y) :=
  ⟨fun h => ⟨by simpa using h.1, by simpa using h.2⟩, fun h => ⟨by simpa using h.1, by simpa using h.2⟩⟩

theorem Good.dist_eq (g : D.Good y) (g' : D'.Good y) : dist D D' = ∫ v, |D y v - D' y v| := by
  obtain ⟨k, a, b⟩ := ((D.eventually_dist_K D').and (c.σ.eventually_dist_van (D.regular y) (D'.regular y))).exists
  rw [← a, ← b, g.dist_K g']

theorem Good.mass_eq (g : D.Good y) : ∫ v, D y v = D.mass := by
  obtain ⟨k, l⟩ := exists_nat_gt D.mass
  have := y.emb.rk_eq (g.dom k)
  rw [g.apply_K, c.σ.vanLaws.rk_eq (D.regular y), rk_K] at this; grind

theorem good_of {J} (r : c.Regular J) (d : ∀ k, y.Dom (D.K k)) (e : ∀ k, y (D.K k) = c.σ.van k J) : D.Good y :=
  ⟨d, fun k => (e k).trans (c.σ.vanLaws.congr (D.coe_eq r e).symm k)⟩

theorem Good.sup (g : D.Good y) (g' : D'.Good y) : (D ⊔ D').Good y ∧ (D ⊔ D') y =ᵐ[volume] D y ⊔ D' y := by
  have r := c.C.regularLaws.sup (D.regular y) (D'.regular y)
  have e k : y ((D ⊔ D').K k) = c.σ.van k (D y ⊔ D' y) := by
    simp [g.dom, g'.dom, g.apply_K, g'.apply_K, c.σ.vanLaws.sup (D.regular y) (D'.regular y)]
  exact ⟨good_of r (fun k => K_sup D D' k ▸ y.Dom.inf (g.dom k) (g'.dom k)) e, coe_eq _ r e⟩

theorem isClosed_good (y : c.Point) : IsClosed {D : c.Div | D.Good y} := IsSeqClosed.isClosed fun E D g t => by
  obtain ⟨J, r, l⟩ := Constants.Regular.exists_limit (fun n => (E n).regular y) t.cauchySeq fun m n => Good.dist_eq (g m) (g n)
  have t k := ((continuous_K k).tendsto D).comp t
  have d k := Eventually.of_forall (f := atTop) fun n => (g n).dom k
  have d' k := y.closed.of_tendsto (t k) (d k)
  exact good_of r d' fun k => tendsto_nhds_unique (((y.emb.tendsto_iff (d k) (d' k)).2 (t k)).congr fun n => (g n).apply_K k)
    (c.σ.tendsto_van r (fun n => (E n).regular y) l k)

namespace EqOff

omit [RegularDivisors L] in
protected theorem rfl : D.EqOff D S := by simp [EqOff]
omit [RegularDivisors L] in
theorem symm (h : D.EqOff D' S) : D'.EqOff D S := by simpa only [EqOff, eq_comm] using h
omit [RegularDivisors L] in
theorem trans (h : D.EqOff D' S) (h' : D'.EqOff E S) : D.EqOff E S :=
  (h.and h').mono fun _ h => (h.1.and h.2).mono fun _ h n => (h.1 n).trans (h.2 n)
omit [RegularDivisors L] in
theorem mono (h : D.EqOff D' S) (l : S ⊆ S') : D.EqOff D' S' := Eventually.mono h fun y h => h.mono fun _ h n => h fun m => n (y.Ω_mono l m)
omit [RegularDivisors L] in
theorem tr (h : D.EqOff D' S) (u) : (D.tr u).EqOff (D'.tr u) ((· * u) '' S) :=
  (c.eventually_smul h).mono fun y h => by simpa only [coe_tr, Point.Ω_smul] using h u

omit [RegularDivisors L] in
private theorem op {f : c.Div → c.Div → c.Div} (φ : ℝ → ℝ → ℝ) (e : ∀ D E, ∀ᶠ y in c.generic, ∀ᵐ v, f D E y v = φ (D y v) (E y v))
    (h : D.EqOff D' S) (h' : E.EqOff E' S) : (f D E).EqOff (f D' E') S := by
  filter_upwards [h, h', e D E, e D' E'] with y a b c d
  filter_upwards [a, b, c, d] with v a b c d n; rw [c, d, a n, b n]

omit [RegularDivisors L] in
theorem add : D.EqOff D' S → E.EqOff E' S → (D + E).EqOff (D' + E') S := op (· + ·) coe_add
omit [RegularDivisors L] in
theorem sup : D.EqOff D' S → E.EqOff E' S → (D ⊔ E).EqOff (D' ⊔ E') S := op max coe_sup
omit [RegularDivisors L] in
theorem inf : D.EqOff D' S → E.EqOff E' S → (D ⊓ E).EqOff (D' ⊓ E') S := op min coe_inf

end EqOff
end Div

variable (c) {r : ℝ}

omit [RegularDivisors L] [MovingDivisors c] in
theorem cork_sup_code_le (z) {X : L.Sub Unit} (h : c.C X) (e : rk X = rk (c.A 1)) : sheafCorank (sheaf (c.A z) ⊔ sheaf X) ≤ 1 - rk (c.A 1) - c.gap / 2 := by
  rw [sheafCorank_unit, Hom.map_sup, sat_sheaf (c.bdl z), sat_sheaf (c.finiteHeight_of_const h), rk_sup_eq_dist, e, c.rk_code]; linarith [c.gap_le z h]

variable {c} in
omit [RegularDivisors L] [MovingDivisors c] in
theorem Point.rk_code (y : c.Point) (z) : rk (y (c.A z)) = rk (c.A 1) := by simpa using c.rk_code z

variable (l : r < c.gap) (z z' : Z)
include l

omit [RegularDivisors L] [MovingDivisors c] in
theorem cork_sup_code_lt (y : c.Point) : sheafCorank (sheaf (c.A z) ⊔ sheaf (y (c.A z'))) < 1 - rk (c.A 1) - r / 2 := by
  linarith [c.cork_sup_code_le z (y.const _) (y.rk_code z')]

omit [RegularDivisors L] in
theorem coe_N : ∀ᶠ y : c.Point in c.generic, c.N r z z' y =ᵐ[volume] quantile (sheaf (c.A z) ⊔ sheaf (y (c.A z'))) (1 - rk (c.A 1) - r / 2) :=
  (((MovingIn.const (c.C.sheaves_sheaf (c.C.regular_self z))).sup (.value (c.alg_code z'))).quantile (.of_forall (c.cork_sup_code_lt l z z'))).coe_of

omit [RegularDivisors L] in
theorem N_pos : ∀ᶠ y : c.Point in c.generic, ∀ᵐ v, 0 < c.N r z z' y v ↔ dist (val v (c.A z)) (val v (y (c.A z'))) < r := by
  filter_upwards [c.coe_N l z z'] with y e
  filter_upwards [e, ae_lt_quantile_iff (sheaf (c.A z) ⊔ sheaf (y (c.A z'))), ae_tail_zero (sheaf (c.A z) ⊔ sheaf (y (c.A z')))] with v e q t
  rw [e, q _ (c.cork_sup_code_lt l z z' y) 0 le_rfl, t, share_sup v (c.bdl z) (y.isBundle_point_apply _), y.rk_code, c.rk_code z]
  simp only [Nat.card_unique, Nat.cast_one]; constructor <;> intro <;> linarith

omit [RegularDivisors L] in
theorem mass_N_le : (c.N r z z').mass ≤ ht (c.A z) / ((c.gap - r) / 2) := by
  obtain ⟨y, e, m⟩ := ((c.coe_N l z z').and (c.N r z z').mass_eq).exists
  rw [← m, integral_congr_ae e]
  refine (integral_quantile_le (c.cork_sup_code_lt l z z' y)).trans (div_le_div₀ (Degrees.ht_nonneg (c.bdl z)) ?_ (by linarith) ?_)
  · exact (sub_le_self _ (hiddenDegree_nonneg _)).trans ((height_sup_le ..).trans (by rw [height_neutral (y.neutral _)]; simp))
  · linarith [c.cork_sup_code_le z (y.const _) (y.rk_code z')]

omit [RegularDivisors L] in
theorem N_tr (u) : (c.N r z z').tr u = c.N r z (z' * u) :=
  (Div.of_eq ((c.eventually_smul (c.coe_N l z z')).mono fun y h => by simpa using h u)).symm

end GaussianFoundations.Curve
