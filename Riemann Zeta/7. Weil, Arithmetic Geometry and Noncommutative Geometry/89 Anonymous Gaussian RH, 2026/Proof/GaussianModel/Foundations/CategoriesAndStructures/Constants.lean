-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.Codes

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {P ι : Type} [Finite ι] {A Q W : C} {L : Lin} (τ : Twists C P)

theorem exists_embedding {U : C} (h : IsConstant U) :
    ∃ (S W : C) (n : ℕ) (f : Fin n → (S ⊗ U ⟶ W)), Spectator S ∧ Spectator W ∧ Injective (ev f) := by
  obtain ⟨n, l⟩ := exists_nat_gt (rank U)
  have p := (Rules.rank_nonneg U).trans_lt l
  obtain ⟨Q, q, rQ⟩ := Rules.exists_constant (C := C) (inv_nonneg.2 p.le)
  obtain ⟨R, r, rR⟩ := Rules.exists_constant (C := C) (sub_nonneg.2 ((div_le_one p).2 l.le))
  have s := spectator_sum (ι := Fin n) q (by simp [rQ, p.ne'])
  rw [constant_iff] at h q r
  have := Rules.left_exact h.1
  let j : U ⊗ Q ⟶ (U ⊗ Q) ⊞ R := biprod.inl
  have a := isQuot_im (ev_unit_inj j)
  have b : IsQuot (im fun _ : Unit => j) ⊤ R := ⟨le_top, _, _, biprod.snd, ev_unit_inj (𝟙 _), im_epi _, inferInstance, fun x =>
    (elements_exact_of_exact (ShortComplex.Splitting.ofHasBinaryBiproduct (U ⊗ Q) R).exact x).trans (by simp [mem_im, funext_iff, j])⟩
  have e χ [Adds χ] : χ ((U ⊗ Q) ⊞ R) = χ (U ⊗ Q) + χ R := by rw [a.size χ, b.size χ, (isQuot_top _).size χ]; ring
  have w : Spectator ((U ⊗ Q) ⊞ R) := by
    refine ⟨constant_iff.2 ⟨(isQuot_top _).bundle_iff.2 ((a.bundle_iff.1 (Rules.bundle_tensor h.1 q.1)).trans (b.bundle_iff.1 r.1)),
      by simp [e, Rules.degree_tensor _ h.1, h, q, r], (isQuot_top _).near_iff.2 fun Z _ _ => ?_⟩, by simp [e, Rules.rank_tensor _ h.1, rQ, rR, div_eq_mul_inv]⟩
    linarith [a.near_iff.1 (h.2.2.tensor h.1 q.1 q.2.2) (Z ⊓ _) bot_le inf_le_right, b.near_iff.1 r.2.2 (Z ⊔ _) le_sup_right le_top,
      size_modular degree Z (im fun _ => j)]
  have i : Injective (ev fun i => U ◁ biproduct.π (fun _ : Fin n => Q) i ≫ j) := fun x y e =>
    ev_map_inj (tensorLeft U) ev_biproduct.1 (funext fun i => el_injective₂ j (by simpa using congrFun e i))
  exact ⟨_, _, n, _, s, w, ev_comp_inj (β_ _ U).hom i⟩

/-- Construction for constants used in `Bridge.along_im`, `Bridge.mem_along`. -/
def along (f : ι → (A ⟶ W)) (Y : SumSubobject A Unit) : SumSubobject W ι := ⟨Y.group.map ((ev f).comp (Pi.evalAddMonoidHom _ ())), by
  obtain ⟨_, B, g, rfl⟩ := Y
  exact ⟨B, fun i => g () ≫ f i, by rw [AddMonoidHom.map_range]; congr 1; ext; simp⟩⟩

variable {f : ι → (A ⟶ W)} {X Y : SumSubobject A Unit}

omit [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] [Finite ι] in
theorem mem_along {x} : x ∈ along f Y ↔ ∃ y ∈ Y, ev f (y ()) = x := .rfl
omit [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] [Finite ι] in
theorem along_im (g : Q ⟶ A) : along f (im fun _ => g) = im fun i => g ≫ f i := by ext; simp [mem_along, mem_im]

omit [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] in
theorem along_sup : along f (X ⊔ Y) = along f X ⊔ along f Y := Lin.Sub.ext fun x => SetLike.ext_iff.1 (AddSubgroup.map_sup X.group Y.group _) x

omit [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] in
theorem along_inf (i : Injective (ev f)) : along f (X ⊓ Y) = along f X ⊓ along f Y :=
  Lin.Sub.ext fun x => SetLike.ext_iff.1 (AddSubgroup.map_inf X.group Y.group ((ev f).comp (Pi.evalAddMonoidHom _ ())) fun _ _ h => funext fun _ => i h) x

theorem along_act (I : UnitSubobject C) : along f (act I Y) = act I (along f Y) := by
  obtain ⟨⟨_, _, rfl⟩, _, _, rfl⟩ := And.intro (exists_im_unit Y) (exists_im_unit I); simp [im_act, along_im]

omit [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] [Finite ι] in
theorem IsQuot.along (h : IsQuot X Y Q) (i : Injective (ev f)) : IsQuot (along f X) (along f Y) Q := by
  obtain ⟨l, B, g, q, hg, rfl, s, hq⟩ := h
  refine ⟨fun _ => .imp fun _ => .imp_left (@l _), B, _, q, fun a b e => hg (funext fun _ => i (by simpa using e)), (along_im (g ())).symm, s, fun a => ?_⟩
  rw [hq, ev_comp]; exact ⟨fun m => ⟨_, m, rfl⟩, fun ⟨y, m, e⟩ => (show y = ev g a from funext fun _ => i e) ▸ m⟩

/-- Conditions for constants with fields including `map_sup`, `map_inf`, `rk_eq`, `bdl`. See `Bridge.exists_embeds`. -/
structure Embeds [World L] (δ : PrimeDivisors L P) {U : C} (φ : Subobject U → L.Sub ι) : Prop where
  map_sup (Y Y' : Subobject U) : φ (Y ⊔ Y') = φ Y ⊔ φ Y'
  map_inf (Y Y' : Subobject U) : φ (Y ⊓ Y') = φ Y ⊓ φ Y'
  rk_eq (Y : Subobject U) : rk (φ Y) = rank (Y : C)
  bdl (Y : Subobject U) : Bdl (φ Y)
  ht_eq {Y : Subobject U} : IsSubbundle Y → ht (φ Y) = height Y
  distAt_eq {Y Y' : Subobject U} (p : P) {Δ : ℝ} : IsSubbundle Y → IsSubbundle Y' → 0 < Δ →
    distAt (Δ • δ.div p) (φ Y) (φ Y') = τ.distance p Δ Y Y'

variable {τ} [World L] {δ : PrimeDivisors L P} {U : C}

omit [SymmetricCategory C] [Rules C] in
theorem Embeds.dist_eq {φ : Subobject U → L.Sub ι} (h : Embeds τ δ φ) (Y Y') : dist (φ Y) (φ Y') = distance Y Y' := by
  rw [dist_eq_rk, ← h.map_sup, ← h.map_inf, h.rk_eq, h.rk_eq, distance]

theorem exists_embeds (all : ∀ {W : C}, Spectator W → ∃ c : Chart L W, Realizes τ δ c) (h : IsConstant U) :
    ∃ (n : ℕ) (φ : Subobject U → L.Sub (Fin n)), Embeds τ δ φ := by
  obtain ⟨S, W, n, f, s, w, i⟩ := exists_embedding h
  obtain ⟨c, r⟩ := all w
  let j (Y : SumSubobject U Unit) := along f (up S Y)
  have sup X Y : j (X ⊔ Y) = j X ⊔ j Y := (congrArg _ (times_sup ..)).trans along_sup
  have inf X Y : j (X ⊓ Y) = j X ⊓ j Y := (congrArg _ ((upHom s h.1).map_inf X Y)).trans (along_inf i)
  have e χ [Adds χ] Y : size χ (j Y) = size χ (up S Y) := by
    obtain ⟨B, g, k, e⟩ := exists_im (up S Y)
    simp only [j, ← e]; rw [along_im (g ()), size_im χ k, size_im χ fun a b e => k (funext fun _ => i (by simpa using e))]
  have d Y := (e degree Y).trans (degree_up₂ s h.1 Y)
  have top : Sat (j ⊤) ⊤ := ⟨le_top, fun Z _ _ _ => (dgr_nonpos_of_isConstant w.const Z).trans (by simp [d, (constant_iff.1 h).2.1])⟩
  have sat {Y : Subobject U} (b : IsSubbundle Y) : Sat (j (auxiliaryTransform Y)) ⊤ :=
    .trans ((((isQuot_top S).times s.bundle h.1 (isQuot_ofSubobject_cokernel Y)).along i).bundle_iff.1 (Rules.bundle_tensor s.bundle b)) top
  refine ⟨n, fun Y => c (j (auxiliaryTransform Y)), by simp [(auxiliaryTransform (W := U)).map_sup, sup], by simp [(auxiliaryTransform (W := U)).map_inf, inf], by simp [e, subobjectRank_up s h.1],
    fun _ => r.bdl _, fun b => by rw [r.ht_eq (sat b), d, size_ofSubobject, height], fun p Δ a b pos => ?_⟩
  rw [r.distAt_eq p (sat a) (sat b) pos, distance_eq_gap, ← ideal_prime τ p pos]
  have v : 0 ≤ Δ • prime p := fun q => mul_nonneg pos.le (Finsupp.single_nonneg.2 zero_le_one q)
  have t : j (act (ideal τ (Δ • prime p)) ⊤) = j ⊤ ⊓ act (ideal τ (Δ • prime p)) ⊤ := by
    refine ((congrArg _ (times_act ..)).trans (along_act _)).trans (le_antisymm (le_inf (act_le ..) (act_mono le_rfl le_top)) ?_)
    exact c.le_of_sat (top.act w.bundle _) inf_le_right ((c.mono inf_le_left).trans (c.map_act τ v).ge)
  generalize ideal τ (Δ • prime p) = I at t
  have k Y : dgr (j Y ⊔ act I ⊤) = dgr (Y ⊔ act I ⊤) + dgr (act I ⊤ : SumSubobject W (Fin n)) - dgr (act I ⊤ : SumSubobject U Unit) := by
    have := d (Y ⊓ act I ⊤)
    rw [inf, t, ← inf_assoc, ← inf, inf_top_eq] at this
    linarith [size_modular degree (j Y) (act I ⊤), size_modular degree Y (act I ⊤), d Y]
  simp only [gap_eq, ← sup, k]; ring

end GaussianFoundations.Bridge
