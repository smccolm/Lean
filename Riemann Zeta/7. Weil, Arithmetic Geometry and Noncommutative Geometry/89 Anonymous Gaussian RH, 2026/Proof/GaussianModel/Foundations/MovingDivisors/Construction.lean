-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.MovingDivisors.Kernel

noncomputable section
namespace GaussianFoundations.Curve.Build
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) {J : c.Point → L.Place → ℝ}

theorem exists_divisor (K : ∀ k, L.Sub (Fin k)) : ∃ J, (0 ≤ J ∧ Measurable J ∧ c.Regular J) ∧
    ∀ J', c.Regular J' → (∀ k, K k = c.σ.van k J') → J =ᵐ[volume] J' := by
  by_cases h : ∃ J, c.Regular J ∧ ∀ k, K k = c.σ.van k J
  · obtain ⟨J, r, e⟩ := h
    obtain ⟨M, m, p, a⟩ := r.integrable.aemeasurable.exists_measurable_nonneg r.nonneg
    exact ⟨M, ⟨p, m, c.C.regularLaws.congr r a⟩, fun J' r' e' => a.symm.trans (c.σ.ae_eq_of_van r r' fun k => (e k).symm.trans (e' k))⟩
  · exact ⟨0, ⟨le_rfl, measurable_const, c.C.regularLaws.zero⟩, fun J r e => (h ⟨J, r, e⟩).elim⟩

/-- Construction for construction used in `Curve.Build.small`, `Curve.Build.moving`. -/
def germs : AddSubmonoid (Germ (c.generic.curry (ae (volume : Measure L.Place))) ℝ) where
  carrier := {g | ∃ J, c.MovingDivIn c.Alg J ∧ ↑(Function.uncurry J) = g}
  zero_mem' := ⟨_, .const c.C.regularLaws.zero, rfl⟩
  add_mem' := by rintro _ _ ⟨_, h, rfl⟩ ⟨_, h', rfl⟩; exact ⟨_, h.add h', rfl⟩

variable {c}

/-- Construction for construction used in `Curve.Build.rule_sup`, `Curve.Build.rule_inf`. -/
scoped instance : Lattice (germs c) := Subtype.lattice (by rintro _ _ ⟨_, h, rfl⟩ ⟨_, h', rfl⟩; exact ⟨_, h.sup h', rfl⟩)
  (by rintro _ _ ⟨_, h, rfl⟩ ⟨_, h', rfl⟩; exact ⟨_, h.inf h', rfl⟩)

variable (D D' : germs c)

/-- `(D.2.choose_spec.1.isValue c.σ k).choose`, as used in `Curve.Build.kernel_tr`, `Curve.Build.alg_kernel`. -/
def kernel (k : ℕ) : L.Sub (Fin k) := (D.2.choose_spec.1.isValue c.σ k).choose
/-- Construction for construction used in `Curve.Build.rule_mk`, `Curve.Build.rule_tr`. -/
def rule (y : c.Point) : L.Place → ℝ := (exists_divisor c fun k => y (kernel D k)).choose

theorem alg_kernel (k) : c.Alg (kernel D k) := (D.2.choose_spec.1.isValue c.σ k).choose_spec.1

theorem rule_spec : ∀ᶠ y in c.generic, rule D y =ᵐ[volume] D.2.choose y ∧ ∀ k, y (kernel D k) = c.σ.van k (rule D y) := by
  have m := D.2.choose_spec.1
  filter_upwards [m.regular, eventually_countable_forall.2 fun k => (m.isValue c.σ k).choose_spec.2] with y r e
  have a := (exists_divisor c fun k => y (kernel D k)).choose_spec.2 _ r e
  exact ⟨a, fun k => (e k).trans (c.σ.vanLaws.congr a.symm k)⟩

theorem moving : c.MovingDivIn c.Alg (rule D) := D.2.choose_spec.1.congr ((rule_spec D).mono fun _ => And.left)

theorem germ_rule : D.1 = ↑(Function.uncurry (rule D)) :=
  .symm (.trans (Germ.coe_eq.2 (eventually_curry_iff.2 ((rule_spec D).mono fun _ => And.left))) D.2.choose_spec.2)

theorem rule_eq_iff : (∀ᶠ y in c.generic, rule D y =ᵐ[volume] J y) ↔ D.1 = ↑(Function.uncurry J) := by rw [germ_rule D, Germ.coe_eq]; rfl

/-- `⟨_, J, h, rfl⟩`, as used in `Curve.Build.rule_mk`, `Curve.Build.rule_tr`. -/
def mk (h : c.MovingDivIn c.Alg J) : germs c := ⟨_, J, h, rfl⟩

theorem rule_mk (h : c.MovingDivIn c.Alg J) : ∀ᶠ y in c.generic, rule (mk h) y =ᵐ[volume] J y := (rule_eq_iff _).2 rfl

theorem regular (y) : c.Regular (rule D y) := (exists_divisor c _).choose_spec.1.2.2

theorem kernel_tr (u : Z) (k) : kernel (mk ((moving D).tr u)) k = c.tr u (kernel D k) := by
  have m := (moving D).tr u
  obtain ⟨y, e, a, b, d, d'⟩ := ((rule_mk m).and ((rule_spec (mk m)).and ((c.eventually_smul (rule_spec D)).and
    ((c.eventually_dom (alg_kernel (mk m) k)).and (c.eventually_dom (alg_kernel D k)))))).exists
  rw [← y.emb.eq_iff d (y.dom_tr u d'), a.2, c.σ.vanLaws.congr e, ← (b u).2]; rfl

/-- `((moving D).exists_dist (moving D')).choose`, as used in `Curve.Build.distance_eq`. -/
def distance : ℝ := ((moving D).exists_dist (moving D')).choose

theorem distance_eq : ∀ᶠ y in c.generic, distance D D' = ∫ v, |rule D y v - rule D' y v| :=
  ((moving D).exists_dist (moving D')).choose_spec.mono fun _ => .symm

theorem integrable (y) : Integrable fun v => |rule D y v - rule D' y v| := ((regular D y).integrable.sub (regular D' y).integrable).abs

/-- Construction for construction in terms of `Lin`, `World`. -/
scoped instance : MetricSpace (germs c) where
  dist := distance
  dist_self D := by simpa using distance_eq D D
  dist_comm D D' := by
    obtain ⟨y, a, b⟩ := ((distance_eq D D').and (distance_eq D' D)).exists
    simp only [a, b, abs_sub_comm]
  dist_triangle D E D' := by
    obtain ⟨y, a, b, e⟩ := ((distance_eq D D').and ((distance_eq D E).and (distance_eq E D'))).exists
    rw [a, b, e, ← integral_add (integrable _ _ y) (integrable _ _ y)]
    exact integral_mono (integrable _ _ y) ((integrable _ _ y).add (integrable _ _ y)) fun v => abs_sub_le ..
  eq_of_dist_eq_zero {D D'} z := Subtype.ext <| by
    rw [germ_rule D', ← rule_eq_iff]
    filter_upwards [distance_eq D D'] with y e
    exact ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (integrable _ _ y)).1 (e.symm.trans z)).mono (by simp [sub_eq_zero])

scoped instance : CompleteSpace (germs c) := Metric.complete_of_cauchySeq_tendsto fun D cauchy => by
  obtain ⟨J, t⟩ := ((eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun n => distance_eq (D m) (D n)).mono
    fun y => Constants.Regular.exists_limit (fun n => regular (D n) y) cauchy).choice
  have m := MovingDivIn.of_tendsto (fun n => moving (D n)) t
  obtain ⟨y, t, e, d⟩ := (t.and ((rule_mk m).and (eventually_countable_forall.2 fun n => distance_eq (D n) (mk m)))).exists
  exact ⟨mk m, tendsto_iff_dist_tendsto_zero.2 (t.2.congr fun n => .trans (integral_congr_ae (e.mono fun v e => by simp only [e])) (d n).symm)⟩

theorem rule_add : ∀ᶠ y in c.generic, rule (D + D') y =ᵐ[volume] rule D y + rule D' y := by
  rw [rule_eq_iff]; exact congrArg₂ (· + ·) (germ_rule D) (germ_rule D')
theorem rule_sup : ∀ᶠ y in c.generic, rule (D ⊔ D') y =ᵐ[volume] rule D y ⊔ rule D' y := by
  rw [rule_eq_iff]; exact congrArg₂ (· ⊔ ·) (germ_rule D) (germ_rule D')
theorem rule_inf : ∀ᶠ y in c.generic, rule (D ⊓ D') y =ᵐ[volume] rule D y ⊓ rule D' y := by
  rw [rule_eq_iff]; exact congrArg₂ (· ⊓ ·) (germ_rule D) (germ_rule D')

theorem rule_tr (u : Z) (y) : rule (mk ((moving D).tr u)) y = rule D (u • y) :=
  have e : (fun k => y (kernel (mk ((moving D).tr u)) k)) = fun k => (u • y) (kernel D k) := funext fun k => congrArg (y ·) (kernel_tr D u k)
  (congrArg (fun K => (exists_divisor c K).choose) e :)

theorem small : Small.{0} (germs c) := small_of_injective (f := kernel) fun D D' e => Subtype.ext <| by
  have : rule D = rule D' := funext fun y => (congrArg (fun K : ∀ k, L.Sub (Fin k) => (exists_divisor c fun k => y (K k)).choose) e :)
  rw [germ_rule D, germ_rule D', this]

variable (c) in
theorem nonempty : Nonempty (MovingDivisors c) := by
  obtain ⟨T, ⟨e⟩⟩ := small (c := c)
  replace e := e.symm
  let _ := e.lattice; let _ := e.addCommMonoid; let _ := MetricSpace.induced e e.injective inferInstance
  have := (IsometryEquiv.mk e fun _ _ => rfl).completeSpace
  let _ : c.Divisors := { Div := T, order D := rule (e D), K D := kernel (e D), tr D u := e.symm (mk ((moving (e D)).tr u)) }
  have back {p : germs c → Prop} {D} (h : p D) : p (e (e.symm D)) := by rwa [e.apply_symm_apply]
  exact ⟨{
    exists_kernel := MovingIn.isValue
    exists_rk h := h.exists_rk_height.1
    exists_height h := h.exists_rk_height.2
    exists_lenMod h D := (moving (e D)).exists_lenMod h
    quantile := MovingIn.movingDiv_quantile
    coe_of {P i J} m := by
      unfold Div.of; split
      next h => exact h.choose_spec
      next h => exact (h ⟨_, back (p := fun D => ∀ᶠ y in c.generic, rule D y =ᵐ[volume] J y) (rule_mk (m.mono i.alg))⟩).elim
    moving D := moving (e D)
    nonneg D y := (exists_divisor c _).choose_spec.1.1
    measurable D y := (exists_divisor c _).choose_spec.1.2.1
    regular D := regular (e D)
    alg_K D := alg_kernel (e D)
    good D := ((eventually_countable_forall.2 fun k => c.eventually_dom (alg_kernel (e D) k)).and (rule_spec (e D))).mono fun _ h => ⟨h.1, h.2.2⟩
    coe_eq D y J := (exists_divisor c _).choose_spec.2 J
    coe_add D D' := back (p := fun E => ∀ᶠ y in c.generic, rule E y =ᵐ[volume] D y + D' y) (rule_add (e D) (e D'))
    coe_sup D D' := back (p := fun E => ∀ᶠ y in c.generic, rule E y =ᵐ[volume] D y ⊔ D' y) (rule_sup (e D) (e D'))
    coe_inf D D' := back (p := fun E => ∀ᶠ y in c.generic, rule E y =ᵐ[volume] D y ⊓ D' y) (rule_inf (e D) (e D'))
    dist_eq D D' := distance_eq (e D) (e D')
    coe_tr D u y := back (p := fun E => rule E y = D (u • y)) (rule_tr (e D) u y)
    K_tr D u k := back (p := fun E => kernel E k = c.tr u (D.K k)) (kernel_tr (e D) u k) }⟩

end GaussianFoundations.Curve.Build
