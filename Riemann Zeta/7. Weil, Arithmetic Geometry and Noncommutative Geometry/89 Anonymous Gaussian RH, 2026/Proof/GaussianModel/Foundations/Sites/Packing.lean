-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {Ψ : L.Sub (ι ⊕ κ)} {Φ : L.Sub (ι ⊕ Unit)}
  {X X' : L.Sub ι} {Y Y' : L.Sub κ} {Q R : L.Sub Unit}

/-- `(Ψ ⊓ X.comap .fst).map .snd`, as used in `mem_pack`, `pack_mono`. -/
def pack (Ψ : L.Sub (ι ⊕ κ)) (X : L.Sub ι) : L.Sub κ := (Ψ ⊓ X.comap .fst).map .snd
/-- `(Ψ ⊓ Y.comap .snd).map .fst`, as used in `mem_unpack`, `unpack_mono`. -/
def unpack (Ψ : L.Sub (ι ⊕ κ)) (Y : L.Sub κ) : L.Sub ι := (Ψ ⊓ Y.comap .snd).map .fst

/-- Construction for packing used in `Class.packBase`, `Hom.map_packBase`. -/
def packBase (Ψ : L.Sub (ι ⊕ κ)) : L.Sub Unit := (Ψ.map .fst).comap (.pull fun _ => ())

/-- Construction for packing used in `mem_packAlong`, `Class.packAlong`. -/
def packAlong (κ : Type) [Finite κ] (Φ : L.Sub (ι ⊕ Unit)) : L.Sub (κ × ι ⊕ κ) :=
  inter fun k : κ => Φ.comap (.pull (Sum.map (k, ·) fun _ => k))

omit [Finite ι] [Finite κ] in
private theorem exists_elim {M : Type} {p : (ι ⊕ κ → M) → Prop} : (∃ z, p z) ↔ ∃ x y, p (Sum.elim x y) :=
  ⟨fun ⟨z, h⟩ => ⟨z ∘ .inl, z ∘ .inr, by simpa⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

theorem mem_pack {y} : y ∈ pack Ψ X ↔ ∃ x ∈ X, Sum.elim x y ∈ Ψ := by simp [pack, exists_elim, and_comm]
theorem mem_unpack {x} : x ∈ unpack Ψ Y ↔ ∃ y ∈ Y, Sum.elim x y ∈ Ψ := by simp [unpack, exists_elim, and_comm]

theorem mem_packAlong {x y} : Sum.elim x y ∈ packAlong κ Φ ↔ ∀ k, Sum.elim (fun i => x (k, i)) (fun _ => y k) ∈ Φ := by
  simp [packAlong, Sum.elim_map, Function.comp_def]

@[gcongr] theorem pack_mono (h : X ≤ X') : pack Ψ X ≤ pack Ψ X' := by unfold pack; gcongr
@[gcongr] theorem unpack_mono (h : Y ≤ Y') : unpack Ψ Y ≤ unpack Ψ Y' := by unfold unpack; gcongr

protected theorem Class.pack (P : Class L) (h : P Ψ) (hX : P X) : P (pack Ψ X) := P.map (P.inf h (P.comap hX))
protected theorem Class.unpack (P : Class L) (h : P Ψ) (hY : P Y) : P (unpack Ψ Y) := P.map (P.inf h (P.comap hY))
protected theorem Class.packBase (P : Class L) (h : P Ψ) : P (packBase Ψ) := P.comap (P.map h)
protected theorem Class.packAlong (P : Class L) (h : P Φ) : P (packAlong κ Φ) := P.inter fun _ => P.comap h

@[simp] theorem Hom.map_pack (φ : Hom L L') : φ (pack Ψ X) = pack (φ Ψ) (φ X) := by simp [pack]
@[simp] theorem Hom.map_unpack (φ : Hom L L') : φ (unpack Ψ Y) = unpack (φ Ψ) (φ Y) := by simp [unpack]
@[simp] theorem Hom.map_packBase (φ : Hom L L') : φ (packBase Ψ) = packBase (φ Ψ) := by simp [packBase]
@[simp] theorem Hom.map_packAlong (φ : Hom L L') : φ (packAlong κ Φ) = packAlong κ (φ Φ) := by simp [packAlong]

@[fun_prop] theorem continuous_pack [Ranked L] : Continuous (pack Ψ) := (continuous_map _).comp (continuous_const.inf (continuous_comap _))
@[fun_prop] theorem continuous_unpack [Ranked L] : Continuous (unpack Ψ) := (continuous_map _).comp (continuous_const.inf (continuous_comap _))

/-- Conditions for packing with fields `source`, `target`, `zero_iff`. See `Packs.gc`. -/
structure Packs (Ψ : L.Sub (ι ⊕ κ)) (Q : L.Sub Unit) : Prop where
  source (x) : (∃ y, Sum.elim x y ∈ Ψ) ↔ x ∈ Q.pow ι
  target (y) : ∃ x, Sum.elim x y ∈ Ψ
  zero_iff {x y} : Sum.elim x y ∈ Ψ → (x = 0 ↔ y = 0)

namespace Packs
variable (h : Packs Ψ Q)
include h

omit [Finite κ] in
theorem eq_iff {x y x' y'} (m : Sum.elim x y ∈ Ψ) (m' : Sum.elim x' y' ∈ Ψ) : x = x' ↔ y = y' := by
  simpa only [sub_eq_zero] using h.zero_iff (x := x - x') (y := y - y') (by simpa only [Sum.elim_sub_sub] using sub_mem m m')

theorem mem_pack_iff {x y} (m : Sum.elim x y ∈ Ψ) : y ∈ pack Ψ X ↔ x ∈ X :=
  mem_pack.trans ⟨fun ⟨_, k, m'⟩ => (h.eq_iff m m').2 rfl ▸ k, fun k => ⟨x, k, m⟩⟩

theorem mem_unpack_iff {x y} (m : Sum.elim x y ∈ Ψ) : x ∈ unpack Ψ Y ↔ y ∈ Y :=
  mem_unpack.trans ⟨fun ⟨_, k, m'⟩ => (h.eq_iff m m').1 rfl ▸ k, fun k => ⟨y, k, m⟩⟩

theorem pack_eq (e : ∀ x y, Sum.elim x y ∈ Ψ → (x ∈ X ↔ y ∈ Y)) : pack Ψ X = Y :=
  Lin.Sub.ext fun y => let ⟨x, m⟩ := h.target y; (h.mem_pack_iff m).trans (e x y m)

theorem pack_top : pack Ψ ⊤ = ⊤ := h.pack_eq (by simp)
theorem pack_bot : pack Ψ ⊥ = ⊥ := h.pack_eq fun _ _ => h.zero_iff
theorem pack_inf (X X') : pack Ψ (X ⊓ X') = pack Ψ X ⊓ pack Ψ X' := h.pack_eq fun _ _ m => by simp [h.mem_pack_iff m]
theorem pack_unpack (Y) : pack Ψ (unpack Ψ Y) = Y := h.pack_eq fun _ _ => h.mem_unpack_iff
theorem unpack_top : unpack Ψ ⊤ = Q.pow ι := by ext; simp [mem_unpack, h.source]
theorem unpack_le (Y) : unpack Ψ Y ≤ Q.pow ι := h.unpack_top ▸ unpack_mono le_top

theorem unpack_pack (X) : unpack Ψ (pack Ψ X) = X ⊓ Q.pow ι := by
  ext x; rw [mem_unpack, mem_inf, ← h.source, ← exists_and_left]; exact exists_congr fun _ => and_congr_left h.mem_pack_iff

theorem pack_inf_base (X) : pack Ψ (X ⊓ Q.pow ι) = pack Ψ X := by rw [← h.unpack_pack, h.pack_unpack]

theorem gc : GaloisConnection (unpack Ψ) (pack Ψ) :=
  .monotone_intro (fun _ _ => pack_mono) (fun _ _ => unpack_mono) (fun Y => (h.pack_unpack Y).ge) (by simp [h.unpack_pack])

theorem unpack_bot : unpack Ψ ⊥ = ⊥ := h.gc.l_bot
theorem unpack_sup (Y Y') : unpack Ψ (Y ⊔ Y') = unpack Ψ Y ⊔ unpack Ψ Y' := h.gc.l_sup
theorem unpack_le_iff : unpack Ψ Y ≤ unpack Ψ Y' ↔ Y ≤ Y' := by rw [h.gc, h.pack_unpack]

theorem unpack_inf (Y Y') : unpack Ψ (Y ⊓ Y') = unpack Ψ Y ⊓ unpack Ψ Y' := by
  simpa [h.pack_inf, h.pack_unpack, inf_assoc, h.unpack_le] using h.unpack_pack (unpack Ψ Y ⊓ unpack Ψ Y')

theorem map_fst : Ψ.map .fst = Q.pow ι := by simpa [unpack] using h.unpack_top
theorem map_snd : Ψ.map .snd = ⊤ := by simpa [pack] using h.pack_top

section
variable [Ranked L] (Y Y')

theorem rk_unpack : rk (unpack Ψ Y) = rk Y := by
  have inj z (m : z ∈ Ψ) : (Mat.fst.app z = 0 → z = 0) ∧ (Mat.snd.app z = 0 → z = 0) := by
    have := h.zero_iff (x := z ∘ .inl) (y := z ∘ .inr) (by simpa)
    simp only [funext_iff, Sum.forall, Mat.pull_app] at this ⊢
    exact ⟨fun e => ⟨e, this.1 e⟩, fun e => ⟨this.2 e, e⟩⟩
  rw [unpack, rk_map_eq (X := Ψ ⊓ _) fun z m => (inj z m.1).1, ← rk_map_eq (X := Ψ ⊓ _) fun z m => (inj z m.1).2, map_inf_comap, h.map_snd, top_inf_eq]

theorem exc_unpack_unpack : exc (unpack Ψ Y) (unpack Ψ Y') = exc Y Y' := by simp only [exc, ← h.unpack_sup, h.rk_unpack]
theorem dist_unpack : dist (unpack Ψ Y) (unpack Ψ Y') = dist Y Y' := by simp only [dist_eq_excess_add_excess, h.exc_unpack_unpack]

end

variable [Tensor L]

theorem rk_pack (i : Indep X Q) : rk (pack Ψ X) = rk X * rk Q := by rw [← h.rk_unpack, h.unpack_pack, rk_inf_pow i]

theorem excess_pack_eq_mul_rank (i : Indep X Q) (i' : Indep X' Q) : exc (pack Ψ X) (pack Ψ X') = exc X X' * rk Q := by
  rw [← h.exc_unpack_unpack, h.unpack_pack, h.unpack_pack, excess_inf_pow₃ i i']

theorem dist_pack (i : Indep X Q) (i' : Indep X' Q) : dist (pack Ψ X) (pack Ψ X') = dist X X' * rk Q := by
  simp only [dist_eq_excess_add_excess, h.excess_pack_eq_mul_rank, i, i', add_mul]

theorem pack_sup (i : Indep X Q) (i' : Indep X' Q) : pack Ψ (X ⊔ X') = pack Ψ X ⊔ pack Ψ X' := by
  rw [← h.pack_inf_base, sup_inf_pow i i', ← h.unpack_pack, ← h.unpack_pack, ← h.unpack_sup, h.pack_unpack]

theorem pack_le_iff (i : Indep X Q) (i' : Indep X' Q) (n : Q ≠ ⊥) : pack Ψ X ≤ pack Ψ X' ↔ X ≤ X' := by
  rw [← h.gc, h.unpack_pack, inf_pow_le_iff i i' n]

theorem pack_pow (i : Indep Ψ R) : pack Ψ (R.pow ι) = R.pow κ := by
  refine le_antisymm ?_ ?_
  · rw [← h.pack_inf_base, ← h.pack_unpack (R.pow κ), inf_comm, ← h.map_fst, ← map_inf_pow i]
    exact pack_mono (map_mono _ (inf_le_inf_left _ (pow_le_comap ..)))
  · rw [← top_inf_eq (R.pow κ), ← h.map_snd, ← map_inf_pow i]; exact map_mono _ (inf_le_inf_left _ (pow_le_comap ..))

theorem pack_inf_pow (i : Indep Ψ R) (X) : pack Ψ (X ⊓ R.pow ι) = pack Ψ X ⊓ R.pow κ := by rw [h.pack_inf, h.pack_pow i]

theorem unpack_inf_pow (i : Indep Ψ R) (Y) : unpack Ψ (Y ⊓ R.pow κ) = unpack Ψ Y ⊓ R.pow ι := by
  rw [h.unpack_inf, ← h.pack_pow i, h.unpack_pack, ← inf_assoc, inf_right_comm, inf_eq_left.2 (h.unpack_le Y)]

end Packs

theorem Indep.base [Sited L] {X : L.Sub μ} (i : Indep X Ψ) : Indep X (packBase Ψ) := .symm ((Apart X).packBase i.symm)

theorem packAlong_natural (f : Mat κ μ) {x y} (m : Sum.elim x y ∈ packAlong κ Φ) : Sum.elim ((f.left ι).app x) (f.app y) ∈ packAlong μ Φ := by
  refine mem_packAlong.2 fun k => ?_
  convert fun_app_mem f (mem_packAlong.1 m) k using 1
  ext (i | i) <;> simp

namespace IsPacking
variable (h : IsPacking Φ)
include h

protected theorem hom (φ : Hom L L') : IsPacking (φ Φ) where
  source := let ⟨Q, e⟩ := h.source; ⟨φ Q, by simpa using congrArg (φ ·) e⟩
  target := by simpa using congrArg (φ ·) h.target
  functional := by simpa using congrArg (φ ·) h.functional
  injective := by simpa using congrArg (φ ·) h.injective

protected theorem perm [Sited L] (g) : IsPacking (perm g Φ) := h.hom (perm g).toHom

theorem packs : Packs Φ (packBase Φ) where
  source x := by
    obtain ⟨Q, e⟩ := h.source
    have : (packBase Φ).pow ι = Q.pow ι := by ext; simpa [packBase, e] using ⟨fun h i => h i i, fun h i _ => h i⟩
    rw [this, ← e]; simp [exists_elim]
  target y := by simpa [exists_elim] using h.target.ge (mem_top (x := y))
  zero_iff {x y} m :=
    ⟨fun e => congrArg (· ∘ Sum.inr) (mem_bot.1 (h.functional.le (mem_inf.2 ⟨m, by simpa⟩))),
      fun e => congrArg (· ∘ Sum.inl) (mem_bot.1 (h.injective.le (mem_inf.2 ⟨m, by simpa⟩)))⟩

theorem along (κ : Type) [Finite κ] : Packs (packAlong κ Φ) (packBase Φ) where
  source x := by
    simp only [mem_packAlong, ← pow_right, mem_right, ← h.packs.source, Classical.skolem]
    exact ⟨fun ⟨_, m⟩ => ⟨_, m⟩, fun ⟨y, m⟩ => ⟨(y · ()), m⟩⟩
  target y := by
    choose x m using fun k => h.packs.target fun _ => y k
    exact ⟨fun p => x p.1 p.2, mem_packAlong.2 m⟩
  zero_iff m := by simpa [funext_iff] using forall_congr' fun k => h.packs.zero_iff (mem_packAlong.1 m k)

theorem rk_base [Ranked L] : rk (packBase Φ) = (Nat.card ι : ℝ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by simpa [h.packs.unpack_top] using h.packs.rk_unpack ⊤)

theorem base_ne_bot [Ranked L] : packBase Φ ≠ ⊥ := fun e => by simpa [h.packs.unpack_top, e] using h.packs.rk_unpack ⊤

theorem nonempty [Ranked L] : Nonempty ι := not_isEmpty_iff.1 fun _ => h.base_ne_bot (by simpa using h.rk_base)

theorem pack_right (X : L.Sub ι) : pack (packAlong κ Φ) (X.right κ) = (pack Φ X).pow κ :=
  (h.along κ).pack_eq fun _ _ m => by simp [fun k => h.packs.mem_pack_iff (X := X) (mem_packAlong.1 m k)]

theorem pack_comap (f : Mat κ μ) (X : L.Sub (μ × ι)) : pack (packAlong κ Φ) (X.comap (f.left ι)) = (pack (packAlong μ Φ) X).comap f :=
  (h.along κ).pack_eq fun _ _ m => ((h.along μ).mem_pack_iff (packAlong_natural f m)).symm

theorem unpack_map (f : Mat κ μ) (Y : L.Sub κ) : unpack (packAlong μ Φ) (Y.map f) = (unpack (packAlong κ Φ) Y).map (f.left ι) :=
  eq_of_forall_ge_iff fun X => by rw [(h.along μ).gc, map_le_iff, map_le_iff, (h.along κ).gc, h.pack_comap]

variable [Tensor L]

theorem pack_map (f : Mat κ μ) {X : L.Sub (κ × ι)} (i : Indep X Φ) :
    pack (packAlong μ Φ) (X.map (f.left ι)) = (pack (packAlong κ Φ) X).map f := by
  rw [← (h.along μ).pack_inf_base, ← map_inf_pow i.base, ← (h.along κ).unpack_pack, ← h.unpack_map, (h.along μ).pack_unpack]

theorem rk_pack (i : Indep X Φ) : rk (pack Φ X) = rk X / Nat.card ι := by rw [h.packs.rk_pack i.base, h.rk_base, div_eq_mul_inv]

theorem excess_pack_eq_div_card (i : Indep X Φ) (i' : Indep X' Φ) : exc (pack Φ X) (pack Φ X') = exc X X' / Nat.card ι := by
  rw [h.packs.excess_pack_eq_mul_rank i.base i'.base, h.rk_base, div_eq_mul_inv]

theorem dist_pack (i : Indep X Φ) (i' : Indep X' Φ) : dist (pack Φ X) (pack Φ X') = dist X X' / Nat.card ι := by
  rw [h.packs.dist_pack i.base i'.base, h.rk_base, div_eq_mul_inv]

theorem rk_packAlong {X : L.Sub (κ × ι)} (i : Indep X Φ) : rk (pack (packAlong κ Φ) X) = rk X / Nat.card ι := by
  rw [(h.along κ).rk_pack i.base, h.rk_base, div_eq_mul_inv]

theorem pack_left (i : Indep Y Φ) : pack (packAlong κ Φ) (Y.left ι) = Y := by
  have := h.nonempty
  refine (eq_of_le_of_rk_le (fun y m => ?_) (by rw [h.rk_packAlong (by indep)]; simp [Nat.card_pos.ne'])).symm
  obtain ⟨z, m, e⟩ := mem_map.1 ((tens_map i .snd).le (show (fun p => y p.1) ∈ Y.tens (Φ.map .snd) by simpa [h.target]))
  rw [mem_tens] at m
  refine mem_pack.2 ⟨fun p => z (p.1, .inl p.2), mem_left.2 fun i => m.1 (.inl i), mem_packAlong.2 fun k => ?_⟩
  convert m.2 k using 1
  ext (i | i)
  · rfl
  · simpa using (congrFun e (k, i)).symm

theorem pack_tens (i : Indep Y Φ) (X : L.Sub ι) : pack (packAlong κ Φ) (Y.tens X) = Y ⊓ (pack Φ X).pow κ := by
  rw [tens, (h.along κ).pack_inf, h.pack_left i, h.pack_right]

end IsPacking

theorem exists_fresh_packing (L : Lin) [World L] (ι : Type) [Finite ι] [Nonempty ι] {A : Set Site} (hA : A.Countable) :
    ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0 ∧ On Aᶜ Φ := by
  obtain ⟨Φ, h, b, e⟩ := World.exists_packing (L := L) ι
  obtain ⟨g, o⟩ := exists_on_compl hA Φ
  exact ⟨_, h.perm g, Invariant.bdl_perm g b, (Invariant.ht_perm g b).trans e, o⟩

end GaussianFoundations
