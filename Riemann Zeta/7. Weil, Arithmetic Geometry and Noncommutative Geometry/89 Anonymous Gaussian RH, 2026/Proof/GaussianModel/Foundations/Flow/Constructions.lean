-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.Flow
open Filter Topology Set Metric
open scoped Pointwise

/-- Structure for constructions with fields including `pos`, `pos_mul`, `continuous_pos`, `isCompact_ker`. See `Flow.Pre.pos_one`. -/
structure Pre (Z : Type) [Group Z] [TopologicalSpace Z] where
  /-- Field of `Pre` used by `Flow.Pre.pos_one`, `Flow.Pre.pos_inv`. -/
  pos : Z → ℝ
  pos_mul : ∀ z z', pos (z * z') = pos z + pos z'
  continuous_pos : Continuous pos
  isCompact_ker : IsCompact {z | pos z = 0}
  /-- Field of `Pre` used by `Flow.Pre.real_neg`, `Flow.Pre.real_zero`. -/
  real : ℝ → Z
  real_add : ∀ s t, real (s + t) = real s * real t
  pos_real : ∀ t, pos (real t) = t
  real_comm : ∀ t z, real t * z = z * real t
  continuous_real : Continuous real

namespace Pre
variable {Z : Type} [Group Z] [TopologicalSpace Z] (P : Pre Z)

theorem pos_one : P.pos 1 = 0 := by simpa using P.pos_mul 1 1
theorem pos_inv (z : Z) : P.pos z⁻¹ = -P.pos z := eq_neg_of_add_eq_zero_left (by simp [← P.pos_mul, P.pos_one])
theorem real_zero : P.real 0 = 1 := by simpa using P.real_add 0 0
theorem real_neg (t : ℝ) : P.real (-t) = (P.real t)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← P.real_add, P.real_zero])

/-- Construction for constructions used in `Flow.Pre.pos_phase`, `Flow.Pre.phase_apply`. -/
def phase : Z →* Z := .mk' (fun z => P.real (-P.pos z) * z) fun z z' => by
  rw [P.pos_mul, neg_add, P.real_add, mul_assoc, mul_assoc, ← mul_assoc z, ← P.real_comm _ z, mul_assoc]

theorem phase_apply (z : Z) : P.phase z = P.real (-P.pos z) * z := rfl
theorem pos_phase (z : Z) : P.pos (P.phase z) = 0 := by simp [phase_apply, P.pos_mul, P.pos_real]

/-- Conditions for constructions with fields `comm`, `continuous`, `abs_pos_le`, `real_le`. See `Flow.Pre.isNorm_supNorm`. -/
structure IsNorm (ν : GroupNorm Z) : Prop where
  comm : ∀ a b, ν (a * b) = ν (b * a)
  continuous : Continuous ν
  abs_pos_le : ∀ z, |P.pos z| ≤ ν z
  real_le : ∀ t, ν (P.real t) ≤ |t|

variable [IsTopologicalGroup Z]

theorem isCompact_setOf_abs_pos_le₂ (r : ℝ) : IsCompact {z | |P.pos z| ≤ r} :=
  (((isCompact_Icc (a := -r) (b := r)).image P.continuous_real).mul P.isCompact_ker).of_isClosed_subset
    (isClosed_le P.continuous_pos.abs continuous_const)
    fun z m => ⟨_, ⟨_, abs_le.1 m, rfl⟩, _, P.pos_phase z, by simp [phase_apply, P.real_neg]⟩

variable {P} {ν : GroupNorm Z}

theorem IsNorm.exists_ball (h : P.IsNorm ν) {V : Set Z} (o : IsOpen V) (m : 1 ∈ V) : ∃ ε > 0, ∀ z, ν z < ε → z ∈ V := by
  obtain ⟨ε, p, k⟩ := ((P.isCompact_setOf_abs_pos_le₂ 1).diff o).exists_forall_le' (a := 0) h.continuous.continuousOn
    fun z n => map_pos_of_ne_one ν (ne_of_mem_of_not_mem m n.2).symm
  refine ⟨min ε 1, by positivity, fun z l => by_contra fun n => ?_⟩
  rw [lt_min_iff] at l
  exact (k z ⟨(h.abs_pos_le z).trans l.2.le, n⟩).not_gt l.1

/-- Construction for constructions used in `Flow.Pre.IsNorm.flow`. -/
abbrev IsNorm.metric (h : P.IsNorm ν) : MetricSpace Z :=
  .ofDistTopology (fun a b => ν (a⁻¹ * b)) (by simp) (fun a b => by rw [← map_inv_eq_map]; simp)
    (fun a b c => by simpa [mul_assoc] using map_mul_le_add ν (a⁻¹ * b) (b⁻¹ * c))
    (fun s => ⟨fun o x m => by
      obtain ⟨ε, p, k⟩ := h.exists_ball (o.preimage (continuous_const_mul x)) (by simpa)
      exact ⟨ε, p, fun y l => by simpa using k _ l⟩, fun k => isOpen_iff_forall_mem_open.2 fun x m => by
      obtain ⟨ε, p, k⟩ := k x m
      exact ⟨{y | ν (x⁻¹ * y) < ε}, k, isOpen_lt (h.continuous.comp (by fun_prop)) continuous_const, by simpa⟩⟩)
    fun a b e => inv_mul_eq_one.1 ((map_eq_zero_iff_eq_one ν).1 e)

/-- Construction for constructions used in `Flow.prod`, `Flow.quotient`. -/
def IsNorm.flow (h : P.IsNorm ν) : Flow :=
  letI := h.metric
  have d (a b : Z) : dist a b = ν (a⁻¹ * b) := rfl
  have le (a b : Z) : |P.pos a - P.pos b| ≤ dist a b := by
    simpa [P.pos_mul, P.pos_inv, neg_add_eq_sub, abs_sub_comm, d] using h.abs_pos_le (a⁻¹ * b)
  { P with
    carrier := Z
    proper := ⟨fun x r => (P.isCompact_setOf_abs_pos_le₂ (|P.pos x| + r)).of_isClosed_subset isClosed_closedBall fun z m => by
      have := (le z x).trans m
      change |P.pos z| ≤ _
      linarith [abs_sub_abs_le_abs_sub (P.pos z) (P.pos x)]⟩
    left := ⟨fun c => .of_dist_eq fun a b => by simp [d, mul_assoc]⟩
    right := ⟨fun c => .of_dist_eq fun a b => by
      simpa [d, mul_assoc] using h.comm c.unop⁻¹ (a⁻¹ * b * c.unop)⟩
    abs_pos_sub_le := le
    dist_real := fun s t => le_antisymm (by
      rw [d, ← P.real_neg, ← P.real_add, neg_add_eq_sub, abs_sub_comm]; exact h.real_le _)
      (by simpa [P.pos_real] using le (P.real s) (P.real t)) }

variable (P)

/-- Construction for constructions used in `Flow.Pre.isNorm_supNorm`, `Flow.prod`. -/
def supNorm (ν : GroupSeminorm Z) (h : ∀ z, P.pos z = 0 → ν z = 0 → z = 1) : GroupNorm Z where
  toFun z := max |P.pos z| (ν (P.phase z))
  map_one' := by simp [P.pos_one]
  mul_le' a b := by
    rw [P.pos_mul, map_mul]
    exact (max_le_max (abs_add_le _ _) (map_mul_le_add ν _ _)).trans max_add_add_le_max_add_max
  inv' := by simp [P.pos_inv]
  eq_one_of_map_eq_zero' z e := by
    obtain ⟨a, b⟩ := max_le_iff.1 e.le
    rw [abs_nonpos_iff] at a
    exact h z a (le_antisymm (by simpa [phase_apply, a, P.real_zero] using b) (apply_nonneg ν z))

theorem isNorm_supNorm (ν : GroupSeminorm Z) (h) (comm : ∀ a b, ν (a * b) = ν (b * a)) (c : Continuous ν) : P.IsNorm (P.supNorm ν h) where
  comm a b := by
    change max _ _ = max _ _
    rw [P.pos_mul, P.pos_mul, add_comm, P.phase.map_mul, P.phase.map_mul, comm]
  continuous := P.continuous_pos.abs.max (c.comp ((P.continuous_real.comp P.continuous_pos.neg).mul continuous_id))
  abs_pos_le _ := le_max_left ..
  real_le t := max_le (by rw [P.pos_real]) (by simp [phase_apply, P.pos_real, P.real_neg])

end Pre

section
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G]

theorem exists_groupNorm : ∃ ν : GroupNorm G, (∀ a b, ν (a * b) = ν (b * a)) ∧ Continuous ν := by
  let := TopologicalSpace.metrizableSpaceMetric G
  let F : C(G, C(G × G, G)) := .curry ⟨fun p => p.2.1 * p.1 * p.2.2, by fun_prop⟩
  have le (a b x y : G) : dist (F (a * x * b)) (F (a * y * b)) ≤ dist (F x) (F y) :=
    (ContinuousMap.dist_le dist_nonneg).2 fun p => by
      simpa [F, mul_assoc] using ContinuousMap.dist_apply_le_dist (f := F x) (g := F y) (p.1 * a, b * p.2)
  have eq (a b x y : G) := le_antisymm (le a b x y) (by simpa [mul_assoc] using le a⁻¹ b⁻¹ (a * x * b) (a * y * b))
  refine ⟨⟨⟨fun g => dist (F g) (F 1), dist_self _, fun a b => ?_, fun a => ?_⟩, fun a h => ?_⟩, fun a b => ?_,
    F.continuous.dist continuous_const⟩
  · have := eq a 1 b 1
    simp only [mul_one] at this
    linarith [dist_triangle (F (a * b)) (F a) (F 1)]
  · simpa [dist_comm] using eq a⁻¹ 1 a 1
  · simpa [F] using DFunLike.congr_fun (dist_eq_zero.1 h) (1, 1)
  · change dist (F _) _ = dist (F _) _
    simpa [mul_assoc] using eq a a⁻¹ (b * a) 1

/-- Construction for constructions used in `Flow.prod`. -/
def preProd : Pre (Multiplicative ℝ × G) where
  pos z := z.1.toAdd
  pos_mul _ _ := rfl
  continuous_pos := continuous_toAdd.comp continuous_fst
  isCompact_ker := by convert (isCompact_singleton (x := (1 : Multiplicative ℝ))).prod (isCompact_univ (X := G)); ext; simp
  real t := (.ofAdd t, 1)
  real_add := by simp
  pos_real _ := rfl
  real_comm t z := Prod.ext (mul_comm ..) (by simp)
  continuous_real := continuous_ofAdd.prodMk continuous_const

/-- Construction for constructions used in `Flow.prod_pos`, `Flow.prod_ext`. -/
def prod : Flow :=
  ((preProd G).isNorm_supNorm ((exists_groupNorm G).choose.toGroupSeminorm.comp (.snd ..))
    (fun _ a b => Prod.ext a ((exists_groupNorm G).choose.eq_one_of_map_eq_zero' _ b))
    (fun _ _ => (exists_groupNorm G).choose_spec.1 ..) ((exists_groupNorm G).choose_spec.2.comp continuous_snd)).flow

/-- `.refl _`, as used in `Flow.prodEquiv_real`, `Flow.prod_pos`. -/
def prodEquiv : prod G ≃ₜ* Multiplicative ℝ × G := .refl _

/-- `.snd (Multiplicative ℝ) G`, as used in `Flow.snd_inr`, `Flow.snd_real`. -/
def snd : prod G →ₜ* G := .snd (Multiplicative ℝ) G

/-- `.inr (Multiplicative ℝ) G`, as used in `Flow.pos_inr`, `Flow.snd_inr`. -/
def inr : G →ₜ* prod G := .inr (Multiplicative ℝ) G

variable {G}

theorem prod_pos (z : prod G) : (prod G).pos z = (prodEquiv G z).1.toAdd := rfl
@[simp] theorem prodEquiv_real (t : ℝ) : prodEquiv G ((prod G).real t) = (.ofAdd t, 1) := rfl
@[simp] theorem pos_inr (g : G) : (prod G).pos (inr G g) = 0 := rfl
@[simp] theorem snd_inr (g : G) : snd G (inr G g) = g := rfl
@[simp] theorem snd_real (t : ℝ) : snd G ((prod G).real t) = 1 := rfl
theorem prod_ext {z z' : prod G} (a : (prod G).pos z = (prod G).pos z') (b : snd G z = snd G z') : z = z' := Prod.ext a b
theorem real_mul_inr (z : prod G) : (prod G).real ((prod G).pos z) * inr G (snd G z) = z := by apply prod_ext <;> simp

instance [IsMulCommutative G] : IsMulCommutative (prod G) :=
  ⟨⟨fun a b => prod_ext (by simp [add_comm]) (by simpa using mul_comm' _ _)⟩⟩

end

variable (Z : Flow) (S : Subgroup Z) [S.Normal] (closed : IsClosed (S : Set Z)) (le : S ≤ Z.ker)

/-- Construction for constructions used in `Flow.isNorm_quotientNorm`, `Flow.quotient`. -/
def preQuotient : Pre (Z ⧸ S) where
  pos c := (QuotientGroup.lift S Z.posHom le c).toAdd
  pos_mul := by simp
  continuous_pos := (QuotientGroup.isQuotientMap_mk S).continuous_iff.2 Z.continuous_pos
  isCompact_ker := by
    convert Z.isCompact_ker.image (QuotientGroup.continuous_mk (N := S))
    exact (image_preimage_eq _ QuotientGroup.mk_surjective).symm
  real t := Z.real t
  real_add := by simp [Z.real_add]
  pos_real := Z.pos_real
  real_comm t := QuotientGroup.forall_mk.2 fun z => congrArg _ (Z.real_comm t z)
  continuous_real := QuotientGroup.continuous_mk.comp Z.continuous_real

omit [S.Normal] in
theorem infDist_map {f : Z → Z} (i : Isometry f) (s : Function.Surjective f) (h : ∀ z, f z ∈ S ↔ z ∈ S) (z : Z) :
    infDist (f z) S = infDist z S := by
  rw [← infDist_image i (x := z)]
  congr 1
  exact (image_preimage_eq _ s).symm.trans (congrArg _ (Set.ext h))

include closed in
omit [S.Normal] in
theorem exists_infDist (z : Z) : ∃ s ∈ S, infDist z S = dist z s := closed.exists_infDist_eq_dist ⟨1, S.one_mem⟩ z

/-- Construction for constructions used in `Flow.isNorm_quotientNorm`, `Flow.quotient`. -/
def quotientNorm : GroupNorm (Z ⧸ S) where
  toFun := Quotient.lift (infDist · S) fun a b h => by
    have h : a⁻¹ * b ∈ S := QuotientGroup.leftRel_apply.1 h
    simpa using (Z.infDist_map S (isometry_mul_right (a⁻¹ * b)) (mul_right_surjective _) (fun _ => S.mul_mem_cancel_right h) a).symm
  map_one' := infDist_zero_of_mem S.one_mem
  mul_le' := by
    rintro ⟨a⟩ ⟨b⟩
    obtain ⟨s, m, p⟩ := Z.exists_infDist S closed a
    obtain ⟨t, n, q⟩ := Z.exists_infDist S closed b
    change infDist (a * b) S ≤ infDist a S + infDist b S
    rw [p, q]
    exact (infDist_le_dist_of_mem (S.mul_mem m n)).trans (Z.dist_mul_mul_le ..)
  inv' := by rintro ⟨a⟩; exact Z.infDist_map S isometry_inv inv_surjective (fun _ => S.inv_mem_iff) a
  eq_one_of_map_eq_zero' := by
    rintro ⟨a⟩ h; exact (QuotientGroup.eq_one_iff a).2 ((closed.mem_iff_infDist_zero ⟨1, S.one_mem⟩).2 h)

theorem isNorm_quotientNorm : (Z.preQuotient S le).IsNorm (Z.quotientNorm S closed) where
  comm := by
    rintro ⟨a⟩ ⟨b⟩
    change infDist (a * b) S = infDist (b * a) S
    simpa [mul_assoc] using Z.infDist_map S ((isometry_mul_right a⁻¹).comp (isometry_mul_left a))
      ((mul_right_surjective _).comp (mul_left_surjective _)) (fun z => (‹S.Normal›.mem_comm_iff).trans (by simp)) (b * a)
  continuous := (QuotientGroup.isQuotientMap_mk S).continuous_iff.2 (continuous_infDist_pt (S : Set Z))
  abs_pos_le := by
    rintro ⟨a⟩
    obtain ⟨s, m, p⟩ := Z.exists_infDist S closed a
    change |Z.pos a| ≤ infDist a S
    simpa [p, Z.mem_ker.1 (le m)] using Z.abs_pos_sub_le a s
  real_le t := (infDist_le_dist_of_mem (x := Z.real t) S.one_mem).trans (by simpa using (Z.dist_real t 0).le)

/-- `(Z.isNorm_quotientNorm S closed le).flow`, as used in `Flow.exists_lift`, `Flow.toQuotient_eq`. -/
def quotient : Flow := (Z.isNorm_quotientNorm S closed le).flow

/-- Construction for constructions used in `Flow.toQuotient_eq`, `Flow.toQuotient_eq_one`. -/
def toQuotient : Hom Z (Z.quotient S closed le) :=
  ⟨⟨QuotientGroup.mk' S, QuotientGroup.continuous_mk⟩, QuotientGroup.mk_surjective, fun _ => rfl, fun _ => rfl⟩

variable {Z S closed le}

@[simp] theorem toQuotient_eq_one {z : Z} : Z.toQuotient S closed le z = 1 ↔ z ∈ S := QuotientGroup.eq_one_iff z
theorem toQuotient_eq {z z' : Z} : Z.toQuotient S closed le z = Z.toQuotient S closed le z' ↔ z⁻¹ * z' ∈ S := QuotientGroup.eq

theorem dist_toQuotient_le (z z' : Z) : dist (Z.toQuotient S closed le z) (Z.toQuotient S closed le z') ≤ dist z z' :=
  (infDist_le_dist_of_mem (x := z⁻¹ * z') S.one_mem).trans (by rw [← dist_mul_left z, dist_comm]; simp)

theorem exists_lift (z : Z) (c : Z.quotient S closed le) :
    ∃ z', Z.toQuotient S closed le z' = c ∧ dist z z' = dist (Z.toQuotient S closed le z) c := by
  obtain ⟨y, rfl⟩ := (Z.toQuotient S closed le).surjective c
  obtain ⟨s, m, p⟩ := Z.exists_infDist S closed (z⁻¹ * y)
  refine ⟨y * s⁻¹, by simpa, Eq.trans ?_ p.symm⟩
  rw [← dist_mul_left z _ s, ← dist_mul_right z _ s, dist_comm]; simp

theorem Hom.isMulCommutative {Z' : Flow} [IsMulCommutative Z] (f : Hom Z Z') : IsMulCommutative Z' :=
  ⟨⟨f.surjective.forall₂.2 fun a b => by rw [← map_mul, mul_comm', map_mul]⟩⟩

instance [IsMulCommutative Z] : IsMulCommutative (Z.quotient S closed le) := (Z.toQuotient S closed le).isMulCommutative

end GaussianFoundations.Flow
