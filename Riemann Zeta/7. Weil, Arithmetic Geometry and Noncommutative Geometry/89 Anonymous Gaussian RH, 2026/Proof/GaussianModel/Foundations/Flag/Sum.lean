import GaussianModel.Foundations.Flag.CompleteLattice
import GaussianModel.Foundations.Flag.Map

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable (y z : Flag α)

theorem joint_finsetInf (c : ℝ) (A : Finset ℚ) :
    (joint y z).real {p | ∀ a ∈ A, a ≤ p.1 ∨ c - a ≤ p.2} = rk (A.inf fun a => y a ⊔ z (c - a)) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A lt ih =>
  obtain rfl | n := A.eq_empty_or_nonempty
  · simp only [insert_empty_eq, Finset.mem_singleton, forall_eq, joint_or, Finset.inf_singleton]
  obtain ⟨m, hm, le⟩ := A.exists_max_image ((↑) : ℚ → ℝ) n
  have l : (m : ℝ) ≤ a := by exact_mod_cast (lt m hm).le
  have h := measureReal_union_add_inter' (μ := joint y z) (s := {p | a ≤ p.1 ∨ c - a ≤ p.2}) (t := {p | ∀ a ∈ A, a ≤ p.1 ∨ c - a ≤ p.2}) (by measurability)
  have e : {p : ℝ × ℝ | a ≤ p.1 ∨ c - a ≤ p.2} ∪ {p | ∀ a ∈ A, a ≤ p.1 ∨ c - a ≤ p.2} = {p : ℝ × ℝ | m ≤ p.1 ∨ c - a ≤ p.2} := Set.ext fun p =>
    ⟨fun h => h.elim (.imp_left l.trans) fun h => (h m hm).imp_right fun _ => by linarith,
      fun h => h.elim (fun h => .inr fun b hb => .inl ((le b hb).trans h)) fun h => .inl (.inr h)⟩
  have e' : y a ⊔ z (c - a) ⊔ (A.inf fun a => y a ⊔ z (c - a)) = y m ⊔ z (c - a) :=
    le_antisymm (sup_le (by gcongr ?_ ⊔ _; exact y.antitone l) ((Finset.inf_le hm).trans (sup_le_sup_left (z.antitone (by linarith)) _)))
      (sup_le (le_sup_of_le_right (Finset.le_inf fun b hb => le_sup_of_le_left (y.antitone (le b hb)))) (le_sup_of_le_left le_sup_right))
  rw [e, ih, joint_or, joint_or, ← e'] at h
  simp only [Finset.forall_mem_insert, ofPred_and, Finset.inf_insert]
  linarith [rk_sup_add_inf (y a ⊔ z (c - a)) (A.inf fun a => y a ⊔ z (c - a))]

theorem joint_finsetSup (c : ℝ) (A : Finset ℚ) :
    (joint y z).real {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2} = rk (A.sup fun a => y a ⊓ z (c - a)) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A lt ih =>
  obtain rfl | n := A.eq_empty_or_nonempty
  · simp only [insert_empty_eq, Finset.mem_singleton, exists_eq_left, joint_and, Finset.sup_singleton]
  obtain ⟨m, hm, le⟩ := A.exists_max_image ((↑) : ℚ → ℝ) n
  have l : (m : ℝ) ≤ a := by exact_mod_cast (lt m hm).le
  have h := measureReal_union_add_inter' (μ := joint y z) (s := {p | a ≤ p.1 ∧ c - a ≤ p.2}) (t := {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2}) (by measurability)
  have e : {p : ℝ × ℝ | a ≤ p.1 ∧ c - a ≤ p.2} ∩ {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2} = {p : ℝ × ℝ | a ≤ p.1 ∧ c - m ≤ p.2} := Set.ext fun p =>
    ⟨fun ⟨h, b, hb, h'⟩ => ⟨h.1, by linarith [le b hb]⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, m, hm, l.trans h.1, h.2⟩⟩
  have e' : y a ⊓ z (c - a) ⊓ (A.sup fun a => y a ⊓ z (c - a)) = y a ⊓ z (c - m) :=
    le_antisymm (inf_le_inf inf_le_left (Finset.sup_le fun b hb => inf_le_of_right_le (z.antitone (by linarith [le b hb]))))
      (le_inf (inf_le_inf_left _ (z.antitone (by linarith))) (Finset.le_sup_of_le hm (inf_le_inf_right _ (y.antitone l))))
  rw [e, ih, joint_and, joint_and, ← e'] at h
  simp only [Finset.exists_mem_insert, ofPred_or, Finset.sup_insert]
  linarith [rk_sup_add_inf (y a ⊓ z (c - a)) (A.sup fun a => y a ⊓ z (c - a))]

variable [CompleteSpace α] {x w y' z' : Flag α} {c : ℝ}

theorem joint_real_le_add_eq_rk_glb (c : ℝ) : (joint y z).real {p | c ≤ p.1 + p.2} = rk (glb fun a : ℚ => y a ⊔ z (c - a)) := by
  refine tendsto_nhds_unique ?_ (tendsto_rk (tendsto_finset_inf_glb _))
  simp only [← joint_finsetInf]
  refine tendsto_real _ (fun _ => by measurability) fun p => ?_
  obtain h | h := le_or_gt c (p.1 + p.2)
  · exact .of_forall fun _ => iff_of_true (fun a _ => by grind) h
  obtain ⟨a, h1, h2⟩ := exists_rat_btwn (lt_sub_iff_add_lt.2 h)
  exact (eventually_mem_finset a).mono fun A ha => iff_of_false (fun h => by have := h a ha; grind) h.not_ge

instance instAdd : Add (Flag α) := ⟨fun y z => ofVar (fun c => glb fun a : ℚ => y a ⊔ z (c - a))
  (fun _ _ l => le_glb fun a => (glb_le _ a).trans (by gcongr)) (memLp_add y z) (by simp) (joint_real_le_add_eq_rk_glb y z)⟩

protected theorem add_apply (c : ℝ) : (y + z) c = glb fun a : ℚ => y a ⊔ z (c - a) := rfl

theorem law_add : (y + z).law = (joint y z).map fun p => p.1 + p.2 := law_ofVar ..
theorem rk_add (c : ℝ) : rk ((y + z) c) = (joint y z).real {p | c ≤ p.1 + p.2} := (joint_real_le_add_eq_rk_glb y z c).symm

theorem inf_le_add {a b c : ℝ} (h : c ≤ a + b) : y a ⊓ z b ≤ (y + z) c := le_glb fun q => (le_total (q : ℝ) a).elim
  (fun l => le_sup_of_le_left (inf_le_of_left_le (y.antitone l))) fun l => le_sup_of_le_right (inf_le_of_right_le (z.antitone (by linarith)))

theorem add_le_sup {a b c : ℝ} (h : a + b ≤ c) : (y + z) c ≤ y a ⊔ z b :=
  ge_of_tendsto ((y.tendsto_lt a).sup_nhds tendsto_const_nhds) <| eventually_nhdsWithin_of_forall fun s hs =>
    let ⟨q, h1, h2⟩ := exists_rat_btwn (mem_Iio.1 hs)
    (glb_le _ q).trans (sup_le_sup (y.antitone h1.le) (z.antitone (by linarith)))

variable {y z} in
theorem le_add_iff : w ≤ y + z ↔ ∀ a b, w (a + b) ≤ y a ⊔ z b :=
  ⟨fun h _ _ => (h _).trans (add_le_sup y z le_rfl), fun h c => le_glb fun a => by simpa using h a (c - a)⟩

variable {y z} in
theorem add_le_iff : y + z ≤ w ↔ ∀ a b, y a ⊓ z b ≤ w (a + b) := by
  refine ⟨fun h _ _ => (inf_le_add y z le_rfl).trans (h _), fun h t => inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left ?_)⟩
  refine ge_of_tendsto (tendsto_rk (((y + z) ⊓ w).tendsto_lt t)) (eventually_nhdsWithin_of_forall fun c (hc : c < t) => ?_)
  have := tendsto_real (l := atTop) (joint y z) (S := fun A : Finset ℚ => {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2} ∩ {p | t ≤ p.1 + p.2})
    (T := {p | t ≤ p.1 + p.2}) (fun _ => by measurability) fun p => by
      by_cases h : t ≤ p.1 + p.2
      · obtain ⟨a, h1, h2⟩ := exists_rat_btwn (show c - p.2 < p.1 by linarith)
        exact (eventually_mem_finset a).mono fun A ha => and_iff_right ⟨a, ha, h2.le, by linarith⟩
      · simp [h]
  refine (rk_add y z t).trans_le (le_of_tendsto' this fun A => (measureReal_mono inter_subset_left).trans ?_)
  rw [joint_finsetSup]
  exact rk_mono (Finset.sup_le fun a _ => le_inf (inf_le_add y z (by simp)) (by simpa using h a (c - a)))

theorem integral_law_add (f : ℝ → ℝ) (hf : Measurable f := by fun_prop) : ∫ x, f x ∂(y + z).law = ∫ p, f (p.1 + p.2) ∂joint y z := by
  rw [law_add, integral_map (by fun_prop) hf.aestronglyMeasurable]

@[simp] theorem mean_add : (y + z).mean = y.mean + z.mean := by rw [mean, integral_law_add y z _, integral_quad y z 0 0 0 1 1 0]; ring
protected theorem norm_add_sq : ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + 2 * pair y z + ‖z‖ ^ 2 := by
  rw [norm_sq, integral_law_add y z _, integral_quad y z 1 2 1 0 0 0]; ring
protected theorem norm_add_le : ‖y + z‖ ≤ ‖y‖ + ‖z‖ :=
  le_of_sq_le_sq (by rw [Flag.norm_add_sq]; linarith [pair_le y z]) (add_nonneg (by simp) (by simp))

variable {y z} in
theorem add_eq (h : ∀ a b, y a ⊓ z b ≤ w (a + b)) (m : w.mean ≤ y.mean + z.mean) : y + z = w :=
  eq_of_le_of_mean_le (add_le_iff.2 h) (by simpa)

instance : AddCommMagma (Flag α) where
  add_comm y z := add_eq (fun a b => inf_comm (y a) _ ▸ inf_le_add z y (add_comm ..).le) (by simp [add_comm])

instance : AddLeftMono (Flag α) := ⟨fun y _ z h => add_le_iff.2 fun _ b => (inf_le_inf_left _ (h b)).trans (inf_le_add y z le_rfl)⟩
instance : AddRightMono (Flag α) := ⟨fun y _ _ h => by simp only [Function.swap, add_comm _ y]; gcongr⟩

@[simp] theorem add_const (c : ℝ) : y + const c = y.shift c := add_eq (fun a b => by
  rw [const_apply, shift_apply]; split_ifs; exacts [inf_le_of_left_le (y.antitone (by linarith)), by simp]) (by simp)

instance : AddZeroClass (Flag α) where
  add_zero y := by simpa using y.add_const 0
  zero_add y := by simpa [add_comm y] using y.add_const 0

theorem shift_add (c : ℝ) : y.shift c + z = (y + z).shift c :=
  add_eq (fun a b => by simp only [shift_apply]; exact inf_le_add y z (by linarith)) (by simp; linarith)
theorem add_shift (c : ℝ) : y + z.shift c = (y + z).shift c := by simp only [add_comm y, shift_add]

protected theorem smul_add (h : 0 ≤ c) : c • (y + z) = c • y + c • z := by
  obtain rfl | l := h.eq_or_lt
  · simp
  exact .symm <| add_eq (fun a b => by simp only [Flag.smul_apply _ l]; exact inf_le_add y z (add_div ..).le) (by simp [mean_smul, h, mul_add])

theorem comp_add_comp {φ ψ χ : ℝ → ℝ} (h : Score φ) (h' : Score ψ) (h'' : Score χ) (e : ∀ x, χ x = φ x + ψ x) :
    y.comp φ h + y.comp ψ h' = y.comp χ h'' := by
  refine add_eq (fun a b => ?_) ?_
  · obtain l | l := ((isUpperSet_Ici a).preimage h.mono).total ((isUpperSet_Ici b).preimage h'.mono)
    · exact inf_le_of_left_le (y.on_mono h h'' fun x hx => e x ▸ add_le_add hx (l hx))
    · exact inf_le_of_right_le (y.on_mono h' h'' fun x hx => e x ▸ add_le_add (l hx) hx)
  · simp only [mean_comp, e, integral_add ((h.memLp y).integrable one_le_two) ((h'.memLp y).integrable one_le_two), le_rfl]

protected theorem add_smul {d : ℝ} (h : 0 ≤ c) (h' : 0 ≤ d) : (c + d) • y = c • y + d • y :=
  (y.comp_add_comp _ _ _ (by simp [h, h', add_nonneg, add_mul])).symm

theorem add_self : y + y = (2 : ℝ) • y := by simpa [one_add_one_eq_two] using (y.add_smul zero_le_one zero_le_one).symm

theorem dist_add_le (y y' z : Flag α) : dist (y + z) (y' + z) ≤ dist y y' := by
  have := mean_mono (show y ⊓ y' + z ≤ (y + z) ⊓ (y' + z) from le_inf (by gcongr; simp) (by gcongr; simp))
  simp only [dist_eq_inf, mean_add] at this ⊢; linarith

variable {y z} in
theorem In.add {P : α → Prop} (h : y.In P) (h' : z.In P) (hP : IsLat P) (c : IsClosed {a | P a}) : (y + z).In P :=
  fun _ => hP.glb c fun _ => hP.sup (h _) (h' _)

section
variable [CompleteSpace β] {y z} {f : Map α β}

theorem le_map_add (h : ∀ a b, f (y a ⊓ z b) = f (y a) ⊓ f (z b)) : y.map f + z.map f ≤ (y + z).map f :=
  add_le_iff.2 fun a b => (h a b).ge.trans (f.mono (inf_le_add y z le_rfl))

theorem map_add_le (h : ∀ a b, f (y a ⊔ z b) = f (y a) ⊔ f (z b)) : (y + z).map f ≤ y.map f + z.map f :=
  le_add_iff.2 fun a b => (f.mono (add_le_sup y z le_rfl)).trans (h a b).le

theorem Map.Scales.map_add (h : f.Scales c) (e : ∀ a b, f (y a ⊓ z b) = f (y a) ⊓ f (z b)) : (y + z).map f = y.map f + z.map f :=
  (eq_of_le_of_mean_le (le_map_add e) (by simp [h.mean, mul_add])).symm

theorem Map.IsEmb.map_add (h : f.IsEmb) (y z : Flag α) : (y + z).map f = y.map f + z.map f := h.scales.map_add fun _ _ => h.inf ..

end

variable {y z}

theorem add_eq_zero_iff_ae : y + z = 0 ↔ ∀ᵐ p ∂joint y z, p.1 + p.2 = 0 := by
  rw [← Flag.norm_eq_zero, ← sq_eq_zero_iff, norm_sq, integral_law_add y z _,
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (memLp_add y z).integrable_sq]
  simp [EventuallyEq]

theorem add_eq_zero_iff_pair : y + z = 0 ↔ ‖y‖ ^ 2 + 2 * pair y z + ‖z‖ ^ 2 ≤ 0 := by simp [← Flag.norm_add_sq]

theorem add_nonpos_iff : y + z ≤ 0 ↔ ∀ a b, 0 < a + b → y a ⊓ z b = ⊥ :=
  add_le_iff.trans (forall₂_congr fun a b => by rw [Flag.zero_apply, ← not_le]; split_ifs <;> simp only [*] <;> simp)

theorem add_nonneg_iff : 0 ≤ y + z ↔ ∀ a b, a + b < 0 → y a ⊔ z b = ⊤ := by
  refine ⟨fun h a b l => by simpa [Flag.zero_apply, l.le] using le_add_iff.1 h a b, fun h => le_of_lt_steps fun s t l => ?_⟩
  rw [Flag.zero_apply]; split_ifs
  exacts [le_glb fun a => (h _ _ (by linarith)).ge, bot_le]

theorem add_eq_zero_iff_steps : y + z = 0 ↔ (∀ a b, 0 < a + b → y a ⊓ z b = ⊥) ∧ ∀ a b, a + b < 0 → y a ⊔ z b = ⊤ := by
  rw [le_antisymm_iff, add_nonpos_iff, add_nonneg_iff]

theorem law_opposite (h : y + z = 0) : z.law = y.law.map fun x => -x := by
  rw [← joint_snd y z, ← joint_fst y z, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_congr ((add_eq_zero_iff_ae.1 h).mono fun _ => eq_neg_of_add_eq_zero_right)

theorem integral_opposite (h : y + z = 0) (f : ℝ → ℝ) : ∫ x, f x ∂z.law = ∫ x, f (-x) ∂y.law := by
  rw [law_opposite h]; exact integral_map_equiv (.neg ℝ) f
theorem mean_opposite (h : y + z = 0) : z.mean = -y.mean := (integral_opposite h _).trans (integral_neg fun x : ℝ => x)
theorem norm_opposite (h : y + z = 0) : ‖z‖ = ‖y‖ := congrArg Real.sqrt (by simp [integral_opposite h])
theorem pair_opposite (h : y + z = 0) : pair y z = -‖y‖ ^ 2 := by
  have := y.norm_add_sq z; rw [h, Flag.norm_zero, norm_opposite h] at this; linarith

end GaussianFoundations.Flag
