-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.SlopeSpread

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub

section
variable {𝒟 : Divisors} {L : Lin} [Sited L] [Deg 𝒟 L] {ι κ : Type} [Finite ι] [Finite κ]

/-- `(exists_vol D).choose`, as used in `TestsBoundedBy.local_eq`, `TestsBoundedBy.continuous_local`. -/
def local' (D : ι → 𝒟.group) : L.Sub ι → ℝ := (exists_vol D).choose

@[fun_prop] theorem continuous_local (D : ι → 𝒟.group) : Continuous (local' (L := L) D) := (exists_vol D).choose_spec.1
theorem local_eq (D) {X : L.Sub ι} (h : Bd X) : local' D X = dg D X - dg (fun _ => 0) X := (exists_vol D).choose_spec.2 X h

theorem subDegree_diagonal (D E : 𝒟.group) :
    dg (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = 𝒟.degree (D ⊓ E) := by
  have k (F : Unit ⊕ Unit → 𝒟.group) (i) (e : F i = D ⊓ E) (l : ∀ j, D ⊓ E ≤ F j) : dg F (ker (.fst - .snd) : L.Sub _) = 𝒟.degree (D ⊓ E) := by
    convert degree_map_of_integral (L := L) (f := .pull fun _ => ()) (g := .pull fun _ => i) (D := fun _ => D ⊓ E) (.pull l) (.pull fun _ => e.le) Bd.top (by simp)
    · ext x; simp [funext_iff, Unique.forall_iff, sub_eq_zero]; exact ⟨fun h => ⟨fun _ => _, rfl, h⟩, fun ⟨_, a, b⟩ => a ▸ b⟩
    · simp [degree_top_eq_sum]
  have := degree_local (L := L) (fun _ => D ⊓ E) (D := Sum.elim (fun _ : Unit => D - D ⊓ E) fun _ : Unit => 0) (E := Sum.elim 0 fun _ => E - D ⊓ E)
    (U := D - D ⊓ E) (V := E - D ⊓ E) (by simp [abs_of_nonneg]) (by simp [abs_of_nonneg]) (by rw [← inf_sub, sub_self])
    (Bd.comap (f := .fst - .snd) Bd.bot)
  rw [k (fun _ => _ ⊓ _) (.inl ()) rfl (by simp), k (fun _ => _ + D ⊓ E) (.inr ()) (by simp) (by simp),
    k (fun _ => _ + D ⊓ E) (.inl ()) (by simp) (by simp), add_left_inj] at this
  convert this with (_ | _) <;> simp

variable [Exact L] (dense : ∀ {ι : Type} [Finite ι], Dense {X : L.Sub ι | Bd X})

/-- Construction for hidden variables used in `TestsBoundedBy.deg_eq_degree`, `TestsBoundedBy.toTensorDegreeStructure`. -/
abbrev toDegrees : Degrees L where
  divisors := 𝒟
  Bdl := Bd
  ht X := -dg (fun _ => 0) X
  vol := local'
  dense := dense
  closed c := by simpa only [neg_le] using Exact.closed (L := L) (-c)
  ht_nonneg h := by simpa using Exact.err h
  ht_top := by simp
  ht_prod h h' := by rw [← neg_add, ← degree_prod_sumElim _ _ h h']; simp
  continuous_vol := continuous_local
  vol_bot _ := by simp [local_eq]
  vol_zero := dense.induction (fun _ h => by simp [local_eq _ h.out]) (isClosed_eq (by fun_prop) (by fun_prop))
  vol_add D E := dense.induction (fun _ h => by rw [local_eq _ h.out, local_eq _ h.out, degreeAdd _ _ h.out]; ring) (isClosed_eq (by fun_prop) (by fun_prop))
  vol_prod D E X := dense.induction (fun Y h' => dense.induction (P := fun X => local' _ (X.prod Y) = local' D X + _)
    (fun X h => by
      have := degree_prod_sumElim (fun _ => 0) (fun _ => 0) h.out h'.out
      rw [local_eq _ h.out, local_eq _ h'.out, local_eq _ (Bd.prod h.out h'.out), degree_prod_sumElim _ _ h.out h'.out]; simp at this; linarith)
    (isClosed_eq (by fun_prop) (by fun_prop)) X) (isClosed_eq (by fun_prop) (by fun_prop))
  vol_diagonal D E := by
    rw [local_eq _ (Bd.comap Bd.bot), subDegree_diagonal]; simpa using subDegree_diagonal (L := L) 0 0
  exact i h := by
    rw [local_eq _ h, local_eq _ (Bd.map h), local_eq _ (Bd.inf h (Bd.comap Bd.bot))]; simpa using degree_fibre i h Bd.bot

theorem deg_eq_degree (D) {X : L.Sub ι} (h : Bd X) : letI := toDegrees @dense; GaussianFoundations.deg D X = dg D X := by
  show local' _ _ - -_ = _; rw [local_eq _ h]; ring

/-- Construction for hidden variables in terms of `Divisors`, `Lin`. -/
abbrev toTensorDegreeStructure [Symmetric L] [Pure L]
    (pack : ∀ (ι : Type) [Finite ι] [Nonempty ι], ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bd Φ ∧ -dg (fun _ => 0) Φ = 0) : World L where
  rk_tens := Pure.rk_tens 𝒟
  complete := Complete.complete
  toDegrees := toDegrees @dense
  bdl_perm := bd_perm
  ht_perm g _ h := congr(-$(degreePerm g _ h))
  vol_perm g D := dense.induction (P := fun X => local' D (perm g X) = local' D X)
    (fun _ h => by rw [local_eq _ h.out, local_eq _ (bd_perm g h.out), degreePerm _ _ h.out, degreePerm _ _ h.out]) (isClosed_eq (by fun_prop) (by fun_prop))
  exists_packing := pack
  deg_tens D E _ _ _ o o' x y := by
    rw [deg_eq_degree dense _ x, deg_eq_degree dense _ y, deg_eq_degree dense _ (Bd.tens x y)]; exact subDegree_tens D E o o' x y
  slopes_tens {ι κ _ _} D E S X' X Y' Y o₁ o₂ o₃ o₄ x' x y' y l l' := by
    let _ := toDegrees @dense
    have p : Quot S X' X := ⟨o₁, o₂, x', x, l⟩
    have q : Quot Sᶜ Y' Y := ⟨o₃, o₄, y', y, l'⟩
    have e {ι : Type} [Finite ι] {D a} {Y' Y : L.Sub ι} (h : Bd Y') : SlopesLe D Y' Y a ↔ Near D Y' Y a 0 :=
      forall₂_congr fun V v => by rw [deg_eq_degree dense _ v, deg_eq_degree dense _ h, add_zero]
    have b := Bd.sup (Bd.tens x' y) (Bd.tens x y')
    refine ⟨?_, fun _ _ h h' => (e b).2 (near_tens D E p q ((e x').1 h) ((e y').1 h'))⟩
    rw [deg_eq_degree dense _ b, deg_eq_degree dense _ (Bd.tens x' y), deg_eq_degree dense _ (Bd.tens x y'), deg_eq_degree dense _ (Bd.tens x' y')]
    linarith [subDegree_tens_sup_tens D E p q, subDegree_tens D E o₂ o₃ x y', subDegree_tens D E o₁ o₃ x' y']

end

/-- Predicate for hidden variables used in `TestsBoundedBy.Approx.exists_action`, `TestsBoundedBy.Approx.exists_packing`. -/
def Rules.HasUnits (Γ : Rules) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι], ∃ E : ι → ι → Γ.R,
  (∀ i j, Γ.mor (E i j) 0) ∧ ∑ i, E i i = 1 ∧ ∀ i j k l, E i j * E k l = if j = k then E i l else 0

theorem isPacking {L : Lin} {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι) {E : ι → ι → AddMonoid.End L.M} {G : ι → Graph L}
    (g : ∀ i, IsGraph (G i) (E o i)) (one : ∑ i, E i i = 1) (mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) :
    IsPacking (inter fun i => (G i).comap (.pull (Sum.elim .inr fun _ => .inl i))) := by
  have one u : ∑ i, E i i u = u := (AddMonoidHom.finsetSum_apply ..).symm.trans congr($one u)
  have mul i j k l u : E i j (E k l u) = if j = k then E i l u else 0 := congr($(mul i j k l) u).trans (by split <;> rfl)
  refine ⟨⟨(G o).comap (.pull fun _ => ()), le_antisymm (map_le_iff.2 fun x m => ?_) fun x m => ?_⟩,
    top_le_iff.1 fun y _ => ⟨Sum.elim (E o · (y ())) y, by simp [g _ _]⟩, le_bot_iff.1 fun x m => ?_, le_bot_iff.1 fun x m => ?_⟩
  · simp [g _ _] at m ⊢; simp [← m, mul]
  · exact ⟨Sum.elim x fun _ => ∑ i, E i o (x i), by simpa [g _ _, mul] using m, by simp⟩
  · simp [g _ _, funext_iff, Unique.forall_iff] at m ⊢
    exact ⟨m.2, (one _).symm.trans (Finset.sum_eq_zero fun i _ => by simpa [m] using (mul i o o i (x (.inr ()))).symm)⟩
  · simp [g _ _, funext_iff, Unique.forall_iff] at m ⊢; simp [← m.1, m.2]

/-- Structure for hidden variables with fields including `div`, `div_inf`, `divisorDegree_div`, `op`. See `TestsBoundedBy.Approx.exists_action`. -/
structure Action (Γ : Rules) (L : Lin) [World L] where
  /-- Field of `Action` used by `TestsBoundedBy.Action.large`. -/
  div : Γ.𝒟.group →ₗ[ℝ] L.Div
  div_inf (D E) : div (D ⊓ E) = div D ⊓ div E
  divisorDegree_div (D) : ddeg (div D) = Γ.𝒟.degree D
  /-- Field of `Action` used by `TestsBoundedBy.Action.op_mem`, `TestsBoundedBy.Action.op_sub`. -/
  op : Γ.R →+* AddMonoid.End L.M
  /-- Field of `Action` used by `TestsBoundedBy.Approx.exists_action`, `TestsBoundedBy.exists_tensorDegreeStructure_hasSum_le`. -/
  graph : Γ.R → Graph L
  isGraph (a) : IsGraph (graph a) (op a)
  on_graph {I a} : Γ.on I a → On I (graph a)
  bdl_graph (a) : Bdl (graph a)
  deg_graph {a D} : Γ.mor a D → deg (Sum.elim (fun _ => 0) fun _ => div D) (graph a) = 0
  keeps {ι : Type} [Finite ι] {I a} {X : L.Sub ι} : Γ.on I a → On (↑I)ᶜ X → Sends (graph a) X X
  swaps {ι : Type} [Finite ι] (s t) (X : L.Sub ι) : Sends (graph (Γ.swap s t)) X (perm (Equiv.swap s t) X)
  dense {ι : Type} [Finite ι] : Dense {X : L.Sub ι | ∃ I : Finset Site, On I X}

/-- Construction for hidden variables used in `TestsBoundedBy.Approx.exists_action`, `TestsBoundedBy.IndexedApproximation.local_val`. -/
def Local {L : Lin} [Sited L] : Class L where
  Mem X := ∃ I : Finset Site, On I X
  top := ⟨∅, by simp⟩
  inf := fun ⟨I, h⟩ ⟨J, h'⟩ => ⟨I ∪ J, by simpa using (On _).inf (On.inl h) (On.inr h')⟩
  map := .imp fun _ => Class.map _
  comap := .imp fun _ => Class.comap _

theorem IndexedApproximation.local_val {Γ : Rules} {ω : IndexedApproximation Γ} [Exact ω.L] (opt : Optimal sharp score ω) {n} (s : Term Γ n) : Local (ω.val s) := by
  have key (r : Name Γ) (h : ∀ b, Local (ω.val (r.S b))) : Local (ω.X r) := by
    choose I o using fun b => Local.map (f := r.p b) (h b)
    refine ⟨Finset.univ.biUnion I, (on_iff (Finset.countable_toSet _)).2 fun g f => ?_⟩
    have x := ω.bd_X r; have y := bd_perm g x
    have e b : rk (perm g (ω.X r) ⊓ (ω.tilt r).Z b) = rk (ω.X r ⊓ (ω.tilt r).Z b) := by
      rw [← (perm g).rk_eq (ω.X r ⊓ _), Hom.map_inf, On.fixed (X := (ω.tilt r).Z b) (o b) fun s m => f s (Finset.mem_biUnion.2 ⟨b, by simp, m⟩)]
    have v : (ω.tilt r).val (perm g (ω.X r)) = (ω.tilt r).val (ω.X r) := by simp only [Tilt.val, e, degreePerm _ _ x, Emb.rk_eq]
    have a := degreeRankFunctional_le_of_optimal r opt (Bd.sup x y)
    have k := rk_sup_add_inf (ω.X r) (perm g (ω.X r))
    rw [degreeRankFunctional_eq, degreeRankFunctional_eq] at a; rw [Emb.rk_eq] at k
    have : (rk (ω.X r ⊔ perm g (ω.X r)) - rk (ω.X r)) ^ 2 ≤ 0 := le_of_mul_le_mul_left (by
      linear_combination a + (max_X r opt).2 _ (Bd.inf x y) + (ω.tilt r).val_super x y - v - 2 * r.β * rk (ω.X r) * k) r.pos
    exact eq_of_le_of_rk_le (left_eq_sup.1 (eq_of_le_of_rk_le le_sup_left (sub_eq_zero.1 ((sq_nonpos_iff _).1 this)).le)) (by simp)
  induction s with
  | bot => exact Class.bot _
  | graph a => exact Class.comap _ ((Γ.exists_on a).imp fun _ => ω.on_graph)
  | inf _ _ a b => exact Class.inf _ a b
  | comap _ _ a => exact Class.comap _ a
  | perm g _ a => obtain ⟨I, o⟩ := a; exact ⟨I.image g, by rw [Finset.coe_image]; exact On.image o g⟩
  | name D m S p a w β q h => exact key ⟨_, D, m, S, p, a, w, β, q⟩ h

section
variable {Γ : Rules} (ω : Approx Γ) (good : ω.Good) (units : Γ.HasUnits) [Exact ω.L] (dense : ∀ {ι : Type} [Finite ι], Dense {X : ω.L.Sub ι | Bd X})
include good units dense

theorem Approx.exists_packing (ι : Type) [Finite ι] [n : Nonempty ι] : ∃ Φ : ω.L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bd Φ ∧ -dg (fun _ => 0) Φ = 0 := by
  classical
  let _ := toDegrees @dense
  have := Fintype.ofFinite ι
  obtain ⟨E, m, one, mul⟩ := units ι
  have k i : Neutral (ω.graph (E n.some i)) :=
    ⟨ω.bd_graph _, neg_eq_zero.2 (by simpa using (ω.subDegree_graph_nonpos _ _).antisymm (good.mor (m n.some i)))⟩
  exact ⟨_, isPacking n.some (E := fun i j => ω.rep.op (E i j)) (G := fun i => ω.graph (E n.some i)) (fun _ => ω.rep.isGraph _)
    (by rw [← map_sum, one, _root_.map_one]) fun i j k l => by rw [← map_mul, mul, apply_ite ω.rep.op, map_zero],
    neutral_iff.1 (Neutral.inter fun i => Neutral.comap (k i))⟩

theorem Approx.exists_action [Pure ω.L] (loc : ∀ {ι : Type} [Finite ι], Dense {X : ω.L.Sub ι | Local X}) :
    ∃ (L : Lin) (_ : World L) (ρ : Action Γ L), ∀ a, rk ((ρ.graph a).comap .inl) = rk ((ω.graph a).comap .inl) := by
  have k {ι : Type} [Finite ι] {I a} {X : ω.L.Sub ι} (h : Γ.on I a) (o : On (↑I)ᶜ X) : Sends (ω.graph a) X X := by
    simpa using ω.keeps h o (g := 1) (by simp)
  have z {a D} (h : Γ.mor a D) := (deg_eq_degree dense _ (ω.bd_graph a)).trans ((ω.subDegree_graph_nonpos a _).antisymm (good.mor h))
  let w := toTensorDegreeStructure @dense (ω.exists_packing good units @dense)
  exact ⟨ω.L, w, ⟨.id, fun _ _ => rfl, fun _ => rfl, ω.rep.op, ω.graph, ω.rep.isGraph, ω.on_graph, ω.bd_graph, z, k, ω.swaps, loc⟩, fun _ => rfl⟩

end

theorem exists_tensorDegreeStructure_hasSum_le {Γ : Rules} (A : Approx Γ) (good : A.Good) (err : Err A.L 0) (units : Γ.HasUnits) :
    ∃ (L : Lin) (_ : World L) (ρ : Action Γ L) (c : ℝ),
      HasSum (fun k => Γ.weight k * (1 - rk ((ρ.graph (Γ.test k)).comap .inl))) c ∧ c ≤ ∑' k, A.fine k := by
  obtain ⟨B, _, opt, le⟩ := IndexedApproximation.exists_final A good err
  obtain ⟨ω, _, fin, e⟩ := IndexedApproximation.exists_kept opt
  have := fin.pure
  obtain ⟨L, w, ρ, h⟩ := ω.exists_action ω.good units (fin.dense_class Bd ω.bd_val) (fin.dense_class Local (IndexedApproximation.local_val fin.opt))
  exact ⟨L, w, ρ, _, by simp only [h]; exact ω.good.summable.hasSum, e.trans_le le⟩

end GaussianFoundations.TestsBoundedBy
