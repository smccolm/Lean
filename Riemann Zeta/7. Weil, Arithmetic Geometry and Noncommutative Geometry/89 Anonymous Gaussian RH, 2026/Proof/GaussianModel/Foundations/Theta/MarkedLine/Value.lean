import GaussianModel.Foundations.Theta.MarkedLine.DifferentialOperators

noncomputable section
namespace GaussianFoundations.Theta.Jet
open Lin.Sub Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {f g : Pol 𝓜} {X X' : Line 𝓜} {j k m D E : ℕ} {a b c : K}

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : Big K κ ι) (W : L.Sub ι) (Y : L.Sub κ)

theorem excess_comap₃ (f : Mat ι κ) : exc W (Y.comap f) = exc (W.map f) Y := by
  have h := rk_exact f (W ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at h
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f W]

theorem excess_preimage : exc W (preimage 𝓜 A Y) = exc (image 𝓜 A W) Y := by
  have e : (plot 𝓜 A ⊓ W.comap .fst).map .fst = W :=
    le_antisymm (map_le_iff.2 inf_le_right) fun x h => ⟨Sum.elim x (op 𝓜 A x), by simpa using h, by simp⟩
  conv_lhs => rw [← e]
  rw [Theta.image, ← excess_comap₃, ← excess_comap₃, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; ext; simp +contextual

theorem rk_image : rk (image 𝓜 A W) = rk W - rk (W ⊓ preimage 𝓜 A ⊥) := by rw [← excess_eq_rank_sub_rank_inf₂, excess_preimage, excess_bot₂]

variable {A W} in
theorem rk_image_eq (h : ∀ x ∈ W, op 𝓜 A x = 0 → x = 0) : rk (image 𝓜 A W) = rk W := by
  rw [rk_image, show W ⊓ preimage 𝓜 A ⊥ = ⊥ from le_bot_iff.1 fun x e => h x e.1 (by simpa using e.2)]; simp

theorem excess_pow₂ (Y Z : L.Sub Unit) : exc (Y.pow ι) (Z.pow ι) = Fintype.card ι * exc Y Z := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, show Y.pow ι ⊓ Z.pow ι = (Y ⊓ Z).pow ι by ext; simp [forall_and]]; simp [mul_sub]

end

theorem poly_eq_zero {x : Fin D → L.M} (h : poly 𝓜 x = 0) : x = 0 := funext fun k => by simpa using congrArg (Pol.val · k) h

theorem rk_eq_of_smul {W : L.Sub (Fin D)} {W' : L.Sub (Fin E)} (P P' : Pol 𝓜 → Prop) (A : Ops K) (h : ∀ x, x ∈ W ↔ P (poly 𝓜 x))
    (h' : ∀ x, x ∈ W' ↔ P' (poly 𝓜 x)) (inj : ∀ f : Pol 𝓜, A • f ∈ below 0 → f ∈ below 0) (hD : ∀ f : Pol 𝓜, A • f ∈ below E ↔ f ∈ below D)
    (e : ∀ g, P' g ↔ ∃ f, P f ∧ A • f = g) : rk W' = rk W := by
  have z x : poly 𝓜 (op 𝓜 (mat (fun _ : Fin E => A) Fin.val D) x) = A • poly 𝓜 x := by
    obtain ⟨y, e⟩ := exists_poly ((hD _).2 (poly_below x))
    rw [← e]; congr 1; ext; simp [← e]
  rw [← rk_image_eq (W := W) fun x _ h => poly_eq_zero (below_zero.1 (inj _ (by rw [← z, show op 𝓜 (mat (fun _ : Fin E => A) Fin.val D) x = 0 from h]; simp)))]
  congr 1; ext y; rw [Theta.mem_image]; constructor
  · intro hy
    obtain ⟨f, hf, e⟩ := (e _).1 ((h' _).1 hy)
    obtain ⟨x, rfl⟩ := exists_poly ((hD f).1 (e ▸ poly_below y))
    exact ⟨x, (h x).2 hf, by ext; simp [e]⟩
  · rintro ⟨x, hx, rfl⟩; exact (h' _).2 ((e _).2 ⟨_, (h x).1 hx, (z x).symm⟩)

theorem mem_sections {x} : x ∈ X.sections m D ↔ poly 𝓜 x ∈ sols X m := by
  simp only [Line.sections, mem_finsetInf, mem_sols]
  refine forall_congr' fun b => ?_
  by_cases h : b ∈ X.pts
  exacts [by simp [h, obeys_iff_jet (X.off b) one_ne_zero, Fin.forall_iff], by simp [h, X.mark_eq_top h]]

theorem mem_step {v} : v ∈ X.step m a D ↔ ∃ f ∈ sols X m, f ∈ below (D + 1) ∧ (aff a 1 • f).val 0 = v () := by
  simp only [Line.step, Lin.Sub.mem_map, Theta.mem_image, mem_sections]; constructor
  · rintro ⟨_, ⟨x, h, rfl⟩, rfl⟩; exact ⟨_, h, poly_below x, by simp⟩
  · rintro ⟨f, h, d, e⟩
    obtain ⟨x, rfl⟩ := exists_poly d
    exact ⟨_, ⟨x, h, rfl⟩, by simp [e]⟩

theorem van_sols {S : Finset K} (h : ∀ a ∈ S, X.mark a = ⊤) : van S k • f ∈ sols X m ↔ f ∈ sols X m := by
  simp only [mem_sols]; refine forall_congr' fun b => ?_
  by_cases e : b ∈ S
  exacts [by simp [h b e], smul_obeys_iff (isCoprime_van e k)]

theorem T_sols (h : X.mark a = ⊤) : T a ^ k • f ∈ sols X m ↔ f ∈ sols X m := by
  simpa [van] using van_sols (S := {a}) (X := X) (f := f) (k := k) (m := m) (by simpa)

theorem aff_sols (h : ∀ b, X'.mark b = X.mark (a + c * b)) (hf : f ∈ sols X m) : aff a c • f ∈ sols X' m :=
  mem_sols.2 fun b => h b ▸ smul_obeys (fun _ => aff_mult rfl) (mem_sols.1 hf _)

theorem back_sols (hc : c ≠ 0) (h : ∀ b, X'.mark b = X.mark (a + c * b)) (hf : f ∈ sols X' m) : back a c • f ∈ sols X m :=
  aff_sols (fun b => by rw [h]; congr 1; field_simp; ring) hf

theorem step_mono (X : Line 𝓜) (m a) : Monotone (X.step m a) := fun _ _ l _ h =>
  mem_step.2 ((mem_step.1 h).imp fun _ h => ⟨h.1, below_mono h.2.1 (by omega), h.2.2⟩)

theorem valued_of_obeys {Y} (hY : On {𝓜.site}ᶜ Y) (h : f ∈ obeys Y b m) (d : f ∈ below m) : f ∈ valued Y :=
  back_aff one_ne_zero b f ▸ smul_valued ((mem_valued hY).2 fun k =>
    (lt_or_ge k m).elim ((obeys_iff_jet hY one_ne_zero).1 h k) fun e => by simp [aff_below d b 1 k e]) _

theorem step_le_mark (X : Line 𝓜) (a b) (l : D < m) : X.step m a D ≤ X.mark b := fun v h => by
  obtain ⟨f, h, d, e⟩ := mem_step.1 h
  simpa [e] using valued_of_obeys (X.off b) (mem_sols.1 h b) (below_mono d l) (aff a 1) 0

theorem mark_eq_top (h : b ∉ X.pts \ X.unmarkedPoints) : X.mark b = ⊤ := by
  by_cases e : b ∈ X.pts
  exacts [by simpa [e] using h, X.mark_eq_top e]

theorem step_eq_top (X : Line 𝓜) (h : X.mark a = ⊤) (l : m * (#X.pts - #X.unmarkedPoints) ≤ D) : X.step m a D = ⊤ := top_unique fun v _ => by
  rw [← card_sdiff_of_subset X.unmarkedPoints_subset] at l
  obtain ⟨f, d, e⟩ := exists_solve (isCoprime_van (S := X.pts \ X.unmarkedPoints) (a := a) (by simp [h]) m) 1 (back a 1 • poly 𝓜 fun _ : Fin 1 => v ())
  refine mem_step.2 ⟨van (X.pts \ X.unmarkedPoints) m • f, mem_sols.2 fun b => ?_, van_below.2 (below_mono d (by omega)), ?_⟩
  · by_cases e : b ∈ X.pts \ X.unmarkedPoints
    exacts [obeys_of_mult (van_mult e ..), by simp [mark_eq_top e]]
  · rw [(sub_mult_iff one_ne_zero).1 e 0 one_pos, aff_back one_ne_zero]; rfl

theorem step_translate (X X' : Line 𝓜) (m) (h : ∀ b, X'.mark b = X.mark (a + b)) : X'.step m 0 = X.step m a := by
  ext D v; simp only [mem_step, aff_id]
  exact ⟨fun ⟨f, hf, d, e⟩ => ⟨back a 1 • f, back_sols one_ne_zero (by simpa) hf, aff_below d _ _, by rwa [aff_back one_ne_zero]⟩,
    fun ⟨f, hf, d, e⟩ => ⟨aff a 1 • f, aff_sols (by simpa) hf, aff_below d _ _, e⟩⟩

theorem Reach.mem_step (h : Reach a f 0 g) (ha : a ∈ X.unmarkedPoints) (hf : f ∈ sols X m) (d : f ∈ below D) (hj : j < k) (l : D + k * #X.pts ≤ E + 1) :
    (fun _ => g.val j) ∈ X.step m a E := by
  obtain ⟨s, hs, d, e, -⟩ := exists_section ha hf d ((h.op (triangular_proj j)).back a 1) k
  simp only [sub_mult_iff one_ne_zero, aff_back one_ne_zero, proj_val] at e
  obtain ⟨s, rfl⟩ := mem_mult.1 ((mult_iff_jet (m := j) one_ne_zero).2 fun i h => (e i (h.trans hj)).trans (by simp [h.ne]))
  refine Jet.mem_step.2 ⟨s, (T_sols (X.mem_unmarkedPoints.1 ha).2).1 hs, below_mono (T_below.1 d) (by omega), ?_⟩
  simpa [aff_T (show a + 1 * 0 = a by simp), shift_val] using e j hj

theorem step_dilate (X X' : Line 𝓜) (m D) (hc : c ≠ 0) (h : ∀ b, X'.mark b = X.mark (c * b)) (h0 : 0 ∈ X.unmarkedPoints) :
    X'.step m 0 D ≤ X.step m 0 (D + #X.pts) := fun v hv => by
  obtain ⟨f, hf, d, e⟩ := mem_step.1 hv
  have := ((Reach.refl 0 (back 0 c • f)).aff c).mem_step (E := D + #X.pts) h0 (back_sols hc (by simpa) hf) (aff_below d _ _) one_pos (by omega)
  rw [aff_id] at e; rwa [aff_back hc, e] at this

theorem rk_sections_affine (X X' : Line 𝓜) (m D) (hc : c ≠ 0) (h : ∀ b, X'.mark b = X.mark (a + c * b)) :
    rk (X'.sections m D) = rk (X.sections m D) :=
  rk_eq_of_smul (· ∈ sols X m) (· ∈ sols X' m) (aff a c) (fun _ => mem_sections) (fun _ => mem_sections) (fun _ => (aff_below_iff hc a).1)
    (fun _ => aff_below_iff hc a) fun g => ⟨fun e => ⟨_, back_sols hc h e, aff_back hc a g⟩, fun ⟨_, hf, e⟩ => e ▸ aff_sols h hf⟩

theorem rk_sections (X : Line 𝓜) (l : m * (#X.pts - #X.unmarkedPoints) ≤ D) : rk (X.sections m D) = D - m * ∑ b ∈ X.pts, (1 - rk (X.mark b)) := by
  rw [← card_sdiff_of_subset X.unmarkedPoints_subset] at l
  rw [← sum_subset (sdiff_subset (t := X.unmarkedPoints)) fun b _ h => by simp [mark_eq_top h]]
  have top := @mark_eq_top (X := X)
  generalize X.pts \ X.unmarkedPoints = S at *
  let A := mat (fun p : S × Fin m => aff p.1.1 1) (·.2) D
  have e : X.sections m D = preimage 𝓜 A (Lin.Sub.pi fun b : S => (X.mark b).pow (Fin m)) := by
    ext x
    simp only [mem_sections, mem_sols, Theta.mem_preimage, Lin.Sub.mem_pi, Subtype.forall]
    refine forall_congr' fun b => ?_
    by_cases h : b ∈ S
    exacts [by simp [A, h, obeys_iff_jet (X.off b) one_ne_zero, Fin.forall_iff], by simp [h, top h]]
  have onto : image 𝓜 A ⊤ = ⊤ := top_unique fun y _ => by
    obtain ⟨h, d, e⟩ := hermite m fun b : S => back b.1 1 • poly 𝓜 fun k => y (b, k)
    obtain ⟨x, z⟩ := exists_poly (below_mono (numer_below d) l)
    refine Theta.mem_image.2 ⟨x, trivial, funext fun p => ?_⟩
    rw [op_mat, z, (sub_mult_iff one_ne_zero).1 (e p.1) _ p.2.2, aff_back one_ne_zero, poly_val]
  have := excess_preimage (𝓜 := 𝓜) A ⊤ (Lin.Sub.pi fun b : S => (X.mark b).pow (Fin m))
  rw [← sum_coe_sort S]
  simp [← e, onto, excess_eq_rank_sub_rank_inf₂, ← mul_sum] at this ⊢; linarith

theorem sum_rk_jets (W : ∀ D, L.Sub (Fin D)) (P : Pol 𝓜 → Prop) (h : ∀ D x, x ∈ W D ↔ P (poly 𝓜 x)) (hP : ∀ f, P (T a ^ 1 • f) ↔ P f) (D) :
    ∑ j ∈ range D, rk ((image 𝓜 (taylor a 1 (j + 1)) (W (j + 1))).map (.pull fun _ : Unit => 0)) = rk (W D) := by
  induction D with
  | zero => exact le_antisymm (by simp) (by simpa using rk_le_card (W 0))
  | succ D ih =>
    rw [sum_range_succ, ih, rk_map_eq (by simp +contextual [funext_iff]), rk_image,
      rk_eq_of_smul (W' := _ ⊓ _) P (fun f => P f ∧ f ∈ mult (T a ^ 1)) (times (T a ^ 1)) (h D) (fun x => ?_) (fun _ => T_below.1) (fun _ => T_below)]
    · ring
    · exact fun g => ⟨fun ⟨h, f, e⟩ => ⟨f, (hP f).1 (by rwa [← e] at h), e⟩, by rintro ⟨f, h, rfl⟩; exact ⟨(hP f).2 h, f, rfl⟩⟩
    · rw [mult_iff_jet one_ne_zero]; simp [h, funext_iff]

theorem sum_rk_step (X : Line 𝓜) (m D) (h : X.mark a = ⊤) : ∑ j ∈ range D, rk (X.step m a j) = rk (X.sections m D) :=
  sum_rk_jets (X.sections m) (· ∈ sols X m) (fun _ _ => mem_sections) (fun _ => T_sols h) D

theorem rk_le_sum (ha : X.mark a = ⊤) (W : ∀ D, L.Sub (Fin D)) (P : Pol 𝓜 → Prop) (V : ℕ → L.Sub Unit) (Z : K → L.Sub Unit)
    (h : ∀ D x, x ∈ W D ↔ P (poly 𝓜 x)) (hP : ∀ f, P (T a ^ 1 • f) ↔ P f)
    (hV : ∀ j f, P f → f ∈ below (j + 1) → (fun _ => (aff a 1 • f).val 0) ∈ V j)
    (hZ : ∀ b f, P f → ∀ k < m, (fun _ => (aff b 1 • f).val k) ∈ Z b) (D) :
    rk (W D) ≤ ∑ j ∈ range D, rk (V j ⊓ X.step m a j) + m * ∑ b ∈ X.pts, exc (Z b) (X.mark b) := by
  have e : exc (W D) (X.sections m D) ≤ m * ∑ b ∈ X.pts, exc (Z b) (X.mark b) := by
    rw [Line.sections]
    induction X.pts using Finset.cons_induction with
    | empty => simp [excess_eq_rank_sub_rank_inf₂]
    | cons b S _ ih =>
      rw [inf_cons, sum_cons, mul_add]; refine (excess_inf_le₂ ..).trans (add_le_add ?_ ih)
      rw [excess_preimage]; refine (excess_mono₃ (c := (Z b).pow (Fin m)) (fun y hy => ?_) le_rfl).trans (by simp [excess_pow₂])
      obtain ⟨x, hx, rfl⟩ := Theta.mem_image.1 hy
      simpa using fun k : Fin m => hZ b _ ((h D x).1 hx) k k.2
  suffices rk (W D ⊓ X.sections m D) ≤ ∑ j ∈ range D, rk (V j ⊓ X.step m a j) by rw [excess_eq_rank_sub_rank_inf₂] at e; linarith
  rw [← sum_rk_jets (a := a) (fun D => W D ⊓ X.sections m D) (fun f => P f ∧ f ∈ sols X m) (by simp [h, mem_sections]) fun f => (hP f).and (T_sols ha)]
  refine sum_le_sum fun j _ => rk_mono (map_le_iff.2 fun y hy => ?_)
  obtain ⟨x, hx, rfl⟩ := Theta.mem_image.1 hy
  exact ⟨by simpa using hV j _ ((h _ x).1 hx.1) (poly_below x), _, Theta.mem_image.2 ⟨x, hx.2, rfl⟩, rfl⟩

theorem sum_dist_step (X X' : Line 𝓜) (m D) (h : X.mark a = ⊤) (h' : X'.mark a = ⊤) :
    ∑ j ∈ range D, dist (X.step m a j) (X'.step m a j) ≤ m * ∑ b ∈ X.pts ∪ X'.pts, dist (X.mark b) (X'.mark b) := by
  have e {X X' : Line 𝓜} {S} (h : X.mark a = ⊤) (h' : X'.mark a = ⊤) (l : X'.pts ⊆ S) :
      ∑ j ∈ range D, exc (X.step m a j) (X'.step m a j) ≤ m * ∑ b ∈ S, exc (X.mark b) (X'.mark b) := by
    have := rk_le_sum h' (X.sections m) (· ∈ sols X m) (X.step m a) X.mark (fun _ _ => mem_sections) (fun _ => T_sols h)
      (fun j f h d => mem_step.2 ⟨f, h, d, rfl⟩) (fun b f h => (obeys_iff_jet (X.off b) one_ne_zero).1 (mem_sols.1 h b)) D
    rw [← sum_subset l fun b _ e => by simp [X'.mark_eq_top e]]
    simp only [excess_eq_rank_sub_rank_inf₂ (X.step ..), sum_sub_distrib, sum_rk_step X m D h]; linarith
  simpa only [dist_eq_excess_add_excess, sum_add_distrib, mul_add] using add_le_add (e h h' subset_union_right) (e h' h subset_union_left)

theorem sum_excess_step_le_sum_mark (X : Line 𝓜) {Z : L.Sub Unit} (m D) (h : X.mark a = ⊤) (hZ : On {𝓜.site}ᶜ Z) :
    ∑ j ∈ range D, exc Z (X.step m a j) ≤ m * ∑ b ∈ X.pts, exc Z (X.mark b) := by
  have e (f : Pol 𝓜) (h : T a ^ 1 • f ∈ valued Z) : f ∈ valued Z := back_aff one_ne_zero a f ▸ smul_valued ((mem_valued hZ).2 fun k => by
    have := h (aff a 1) (k + 1)
    rw [aff_T (b := 0) (by simp), shift_val] at this; simpa using this) _
  have := rk_le_sum (m := m) h (fun D => Z.pow (Fin D)) (· ∈ valued Z) (fun _ => Z) (fun _ => Z) (fun _ _ => (poly_valued hZ).symm)
    (fun f => ⟨e f, Submodule.smul_mem _ _⟩) (fun _ _ h _ => h _ _) (fun _ _ h _ _ => h _ _) D
  simp only [excess_eq_rank_sub_rank_inf₂ Z (X.step ..), sum_sub_distrib]
  simpa [add_comm] using this

end GaussianFoundations.Theta.Jet
