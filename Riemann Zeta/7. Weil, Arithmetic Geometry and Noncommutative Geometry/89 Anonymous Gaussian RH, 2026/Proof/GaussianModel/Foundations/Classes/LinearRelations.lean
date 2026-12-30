-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.PartialEmbeddings

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' : Lin} {ι ι' κ κ' μ ν : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] [Finite μ] [Finite ν]

namespace Lin.Sub
variable {R S : L.Sub (ι ⊕ κ)} {x x' : ι → L.M} {y y' : κ → L.M}

/-- `Sum.elim x y ∈ R`, as used in `Lin.Sub.rel_ext`, `Lin.Sub.Rel.add`. -/
def Rel (R : L.Sub (ι ⊕ κ)) (x : ι → L.M) (y : κ → L.M) : Prop := Sum.elim x y ∈ R

omit [Finite ι] [Finite κ] in
theorem mem_iff_rel {v} : v ∈ R ↔ R.Rel (fun i => v (.inl i)) fun k => v (.inr k) := by rw [Rel]; congr!; ext (_ | _) <;> rfl
omit [Finite ι] [Finite κ] in
theorem rel_le_iff : R ≤ S ↔ ∀ x y, R.Rel x y → S.Rel x y := ⟨fun h _ _ r => h r, fun h _ m => mem_iff_rel.2 (h _ _ (mem_iff_rel.1 m))⟩
omit [Finite ι] [Finite κ] in
theorem rel_ext (h : ∀ x y, R.Rel x y ↔ S.Rel x y) : R = S := ext fun _ => by simp only [mem_iff_rel, h]
omit [Finite ι] [Finite κ] in
@[simp] theorem Rel.zero : R.Rel 0 0 := by simp [Rel]
omit [Finite ι] [Finite κ] in
theorem Rel.add (h : R.Rel x y) (h' : R.Rel x' y') : R.Rel (x + x') (y + y') := mem_iff_rel.1 (add_mem (s := R) h h')
omit [Finite ι] [Finite κ] in
theorem Rel.sub (h : R.Rel x y) (h' : R.Rel x' y') : R.Rel (x - x') (y - y') := mem_iff_rel.1 (sub_mem (H := R) h h')
omit [Finite ι] [Finite κ] in
theorem Rel.neg (h : R.Rel x y) : R.Rel (-x) (-y) := mem_iff_rel.1 (neg_mem (s := R) h)

theorem mem_map_fst : x ∈ R.map .fst ↔ ∃ y, R.Rel x y :=
  ⟨by rintro ⟨v, h, rfl⟩; exact ⟨_, by simpa using mem_iff_rel.1 h⟩, fun ⟨_, h⟩ => ⟨_, h, by simp⟩⟩
theorem mem_map_snd : y ∈ R.map .snd ↔ ∃ x, R.Rel x y :=
  ⟨by rintro ⟨v, h, rfl⟩; exact ⟨_, by simpa using mem_iff_rel.1 h⟩, fun ⟨_, h⟩ => ⟨_, h, by simp⟩⟩

/-- `(X.comap .fst ⊓ R).map .snd`, as used in `Lin.Sub.mem_relImage`, `Lin.Sub.relImage_top`. -/
def relImage (R : L.Sub (ι ⊕ κ)) (X : L.Sub ι) : L.Sub κ := (X.comap .fst ⊓ R).map .snd
/-- `(Y.comap .snd ⊓ R).map .fst`, as used in `Lin.Sub.mem_relPreimage`, `Lin.Sub.relPreimage_top`. -/
def relPreimage (R : L.Sub (ι ⊕ κ)) (Y : L.Sub κ) : L.Sub ι := (Y.comap .snd ⊓ R).map .fst
/-- `R.comap (.pair .snd .fst)`, as used in `Lin.Sub.rel_relSymm`, `Lin.Sub.relSymm_relSymm`. -/
def relSymm (R : L.Sub (ι ⊕ κ)) : L.Sub (κ ⊕ ι) := R.comap (.pair .snd .fst)

/-- Construction for linear relations used in `Lin.Sub.rel_relComp`, `Lin.Sub.relComp_assoc`. -/
def relComp (S : L.Sub (κ ⊕ μ)) (R : L.Sub (ι ⊕ κ)) : L.Sub (ι ⊕ μ) :=
  (R.comap (Mat.fst.prod 1) ⊓ S.relSymm.comap (Mat.snd.prod 1) : L.Sub ((ι ⊕ μ) ⊕ κ)).map .fst

/-- `R.comap (.prod .fst .fst) ⊓ S.comap (.prod .snd .snd)`, as used in `Lin.Sub.rel_relProd`, `Lin.Sub.relImage_relProd`. -/
def relProd (R : L.Sub (ι ⊕ κ)) (S : L.Sub (ι' ⊕ κ')) : L.Sub ((ι ⊕ ι') ⊕ (κ ⊕ κ')) := R.comap (.prod .fst .fst) ⊓ S.comap (.prod .snd .snd)

/-- `ker (f.comp .fst - .snd)`, as used in `Lin.Sub.rel_relOfMat`, `Lin.Sub.relImage_relOfMat`. -/
def relOfMat (f : Mat ι κ) : L.Sub (ι ⊕ κ) := ker (f.comp .fst - .snd)

@[simp] theorem rel_inf : (R ⊓ S).Rel x y ↔ R.Rel x y ∧ S.Rel x y := .rfl
@[simp] theorem rel_prod {X : L.Sub ι} {Y : L.Sub κ} : (X.prod Y).Rel x y ↔ x ∈ X ∧ y ∈ Y := by simp [Rel]
@[simp] theorem rel_comap_fst {X : L.Sub ι} : (X.comap .fst).Rel x y ↔ x ∈ X := by simp [Rel]
@[simp] theorem rel_comap_snd {Y : L.Sub κ} : (Y.comap .snd).Rel x y ↔ y ∈ Y := by simp [Rel]
@[simp] theorem rel_comap_prod {f : Mat ι' ι} {g : Mat κ' κ} {x y} : (R.comap (f.prod g)).Rel x y ↔ R.Rel (f.app x) (g.app y) := by simp [Rel]
@[simp] theorem rel_relSymm : R.relSymm.Rel y x ↔ R.Rel x y := by simp [Rel, relSymm]
@[simp] theorem rel_relOfMat {f : Mat ι κ} : (relOfMat f).Rel x y ↔ f.app x = y := by simp [Rel, relOfMat, sub_eq_zero]
@[simp] theorem rel_relComp {S : L.Sub (κ ⊕ μ)} {z} : (S.relComp R).Rel x z ↔ ∃ y, R.Rel x y ∧ S.Rel y z := mem_map_fst.trans (by simp)
@[simp] theorem rel_relProd {S : L.Sub (ι' ⊕ κ')} {x y} : (R.relProd S).Rel x y ↔
    R.Rel (fun i => x (.inl i)) (fun k => y (.inl k)) ∧ S.Rel (fun i => x (.inr i)) fun k => y (.inr k) := by simp [relProd]
@[simp] theorem mem_relImage {X : L.Sub ι} : y ∈ R.relImage X ↔ ∃ x ∈ X, R.Rel x y := mem_map_snd.trans (by simp)
@[simp] theorem mem_relPreimage {Y : L.Sub κ} : x ∈ R.relPreimage Y ↔ ∃ y ∈ Y, R.Rel x y := mem_map_fst.trans (by simp)

@[gcongr] theorem relImage_mono {X Y : L.Sub ι} (h : R ≤ S) (h' : X ≤ Y) : R.relImage X ≤ S.relImage Y := by unfold relImage; gcongr
@[gcongr] theorem relPreimage_mono {X Y : L.Sub κ} (h : R ≤ S) (h' : X ≤ Y) : R.relPreimage X ≤ S.relPreimage Y := by unfold relPreimage; gcongr

variable (R) (S : L.Sub (κ ⊕ μ)) (X : L.Sub ι) (Y : L.Sub κ)

@[simp] theorem relSymm_relSymm : R.relSymm.relSymm = R := rel_ext (by simp)
@[simp] theorem relImage_relSymm : R.relSymm.relImage Y = R.relPreimage Y := by ext; simp
@[simp] theorem relPreimage_relSymm : R.relSymm.relPreimage X = R.relImage X := by ext; simp
@[simp] theorem relImage_relOfMat (f : Mat ι κ) : (relOfMat f).relImage X = X.map f := by ext; simp
@[simp] theorem relPreimage_relOfMat (f : Mat ι κ) : (relOfMat f).relPreimage Y = Y.comap f := by ext; simp
@[simp] theorem relImage_relComp : (S.relComp R).relImage X = S.relImage (R.relImage X) := by ext; simp; grind
@[simp] theorem relPreimage_relComp (Z : L.Sub μ) : (S.relComp R).relPreimage Z = R.relPreimage (S.relPreimage Z) := by ext; simp; grind
theorem relSymm_relComp : (S.relComp R).relSymm = R.relSymm.relComp S.relSymm := rel_ext (by simp [and_comm])
theorem relComp_assoc (T : L.Sub (μ ⊕ ν)) : (T.relComp S).relComp R = T.relComp (S.relComp R) := rel_ext fun _ _ => by simp; grind
theorem relImage_top : R.relImage ⊤ = R.map .snd := by simp [relImage]
theorem relPreimage_top : R.relPreimage ⊤ = R.map .fst := by simp [relPreimage]
theorem relImage_bot : R.relImage ⊥ = R.comap .inr := by ext; simp [Rel]
theorem relPreimage_bot : R.relPreimage ⊥ = R.comap .inl := by ext; simp [Rel]
@[simp] theorem relImage_relProd (S : L.Sub (ι' ⊕ κ')) (Y : L.Sub ι') : (R.relProd S).relImage (X.prod Y) = (R.relImage X).prod (S.relImage Y) := by
  ext; simp only [mem_relImage, mem_prod, rel_relProd]
  exact ⟨fun ⟨a, h, h'⟩ => ⟨⟨_, h.1, h'.1⟩, _, h.2, h'.2⟩, fun ⟨⟨a, h, h'⟩, b, k, k'⟩ => ⟨Sum.elim a b, ⟨h, k⟩, h', k'⟩⟩

end Lin.Sub

section transport
variable {R : L.Sub (ι ⊕ κ)} {R' : L.Sub (ι' ⊕ κ')} {S : L.Sub (κ ⊕ μ)} {X : L.Sub ι} {Y : L.Sub κ} {f : Mat ι κ}

namespace Class
variable (P : Class L)
theorem relImage (h : P R) (h' : P X) : P (R.relImage X) := P.map (P.inf (P.comap h') h)
theorem relPreimage (h : P R) (h' : P Y) : P (R.relPreimage Y) := P.map (P.inf (P.comap h') h)
theorem relSymm (h : P R) : P R.relSymm := P.comap h
theorem relComp (h : P S) (h' : P R) : P (S.relComp R) := P.map (P.inf (P.comap h') (P.comap (P.comap h)))
theorem relProd (h : P R) (h' : P R') : P (R.relProd R') := P.inf (P.comap h) (P.comap h')
@[simp] theorem relOfMat : P (relOfMat f : L.Sub _) := P.comap P.bot
end Class

namespace PHom
variable {P : Class L} (φ : PHom P L')
@[simp] theorem map_relImage (h : P R) (h' : P X) : φ (R.relImage X) = (φ R).relImage (φ X) := by simp (disch := in_class) [relImage]
@[simp] theorem map_relPreimage (h : P R) (h' : P Y) : φ (R.relPreimage Y) = (φ R).relPreimage (φ Y) := by simp (disch := in_class) [relPreimage]
@[simp] theorem map_relSymm (h : P R) : φ R.relSymm = (φ R).relSymm := φ.map_comap _ h
@[simp] theorem map_relComp (h : P S) (h' : P R) : φ (S.relComp R) = (φ S).relComp (φ R) := by simp (disch := in_class) [relComp, relSymm]
@[simp] theorem map_relProd (h : P R) (h' : P R') : φ (R.relProd R') = (φ R).relProd (φ R') := by simp (disch := in_class) [relProd]
@[simp] theorem map_relOfMat : φ (relOfMat f) = relOfMat f := by simp [relOfMat]
end PHom

namespace Hom
variable (φ : Hom L L')
@[simp] theorem map_relImage : φ (R.relImage X) = (φ R).relImage (φ X) := by simp [relImage]
@[simp] theorem map_relPreimage : φ (R.relPreimage Y) = (φ R).relPreimage (φ Y) := by simp [relPreimage]
@[simp] theorem map_relSymm : φ R.relSymm = (φ R).relSymm := φ.map_comap ..
@[simp] theorem map_relComp : φ (S.relComp R) = (φ S).relComp (φ R) := by simp [relComp]
@[simp] theorem map_relProd : φ (R.relProd R') = (φ R).relProd (φ R') := by simp [relProd]
@[simp] theorem map_relOfMat : φ (relOfMat f) = relOfMat f := by simp [relOfMat]
end Hom

end transport

variable [Ranked L] (R R' : L.Sub (ι ⊕ κ)) (X X' : L.Sub ι) (Y Y' : L.Sub κ)

theorem rk_map_fst_add : rk (R.map .fst) + rk (R.comap .inr) = rk R := by
  rw [← rk_exact .fst R, add_comm, ← rk_map_eq (f := (.inr : Mat κ (ι ⊕ κ))) fun x _ h => by simpa [funext_iff] using h,
    map_comap_eq, map_inr, ker, comap_fst, inf_comm]

theorem rk_map_snd_add : rk (R.map .snd) + rk (R.comap .inl) = rk R := by
  rw [← rk_exact .snd R, add_comm, ← rk_map_eq (f := (.inl : Mat ι (ι ⊕ κ))) fun x _ h => by simpa [funext_iff] using h,
    map_comap_eq, map_inl, ker, comap_snd, inf_comm]

theorem rk_relImage : rk (R.relImage X) = rk (X ⊓ R.map .fst) - rk (X ⊓ R.comap .inl) + rk (R.comap .inr) := by
  have a := rk_map_fst_add (X.comap .fst ⊓ R)
  have b := rk_map_snd_add (X.comap .fst ⊓ R)
  rw [show (X.comap .fst ⊓ R).comap .inl = X ⊓ R.comap .inl by ext; simp] at b
  rw [show (X.comap .fst ⊓ R).comap .inr = R.comap .inr by ext; simp] at a
  rw [inf_comm X, ← map_inf_comap, inf_comm R, relImage]; linarith

@[simp] theorem rk_relSymm : rk R.relSymm = rk R := by
  rw [← rk_map_fst_add, ← rk_map_snd_add R, ← relPreimage_top, ← relImage_bot, relPreimage_relSymm, relImage_relSymm, relImage_top, relPreimage_bot]

theorem exc_relImage_le₂ : exc (R.relImage X) (R'.relImage X') ≤ exc R R' + exc X X' := by
  unfold relImage; grw [excess_map_le₃, excess_inf_inf, excess_comap_le₄, add_comm]
theorem excess_relPreimage_le : exc (R.relPreimage Y) (R'.relPreimage Y') ≤ exc R R' + exc Y Y' := by
  unfold relPreimage; grw [excess_map_le₃, excess_inf_inf, excess_comap_le₄, add_comm]
theorem dist_relImage : dist (R.relImage X) (R'.relImage X') ≤ dist R R' + dist X X' := by
  unfold relImage; grw [dist_map_le, dist_inf_inf, dist_comap_le, add_comm]
theorem dist_relPreimage : dist (R.relPreimage Y) (R'.relPreimage Y') ≤ dist R R' + dist Y Y' := by
  unfold relPreimage; grw [dist_map_le, dist_inf_inf, dist_comap_le, add_comm]

namespace Lin.Sub
variable {T : Type*} [TopologicalSpace T] {R : T → L.Sub (ι ⊕ κ)} {S : T → L.Sub (κ ⊕ μ)} {X : T → L.Sub ι} {Y : T → L.Sub κ}

@[fun_prop] theorem continuous_relSymm : Continuous (relSymm : L.Sub (ι ⊕ κ) → _) := continuous_comap _
@[fun_prop] theorem continuous_relImage (h : Continuous R) (h' : Continuous X) : Continuous fun t => (R t).relImage (X t) := by
  unfold relImage; fun_prop
@[fun_prop] theorem continuous_relPreimage (h : Continuous R) (h' : Continuous Y) : Continuous fun t => (R t).relPreimage (Y t) := by
  unfold relPreimage; fun_prop
@[fun_prop] theorem continuous_relComp (h : Continuous S) (h' : Continuous R) : Continuous fun t => (S t).relComp (R t) := by
  unfold relComp; fun_prop

end Lin.Sub
end GaussianFoundations
