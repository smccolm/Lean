-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice

/-- Structure for zero one arrays with fields `L`, `r`, `ex`. See `Cost.MonotoneAdditiveFunctionalsPrice.st_le`. -/
structure Rel (P : Type) where
  /-- Field of `Rel` used by `Cost.MonotoneAdditiveFunctionalsPrice.st_le`, `Cost.MonotoneAdditiveFunctionalsPrice.st_eq`. -/
  L : Type
  [fin : Fintype L]
  [inh : Nonempty L]
  /-- Field of `Rel` used by `Cost.MonotoneAdditiveFunctionalsPrice.st_le`, `Cost.MonotoneAdditiveFunctionalsPrice.st_eq`. -/
  r : (P → L) → Prop
  ex : ∃ x, r x

attribute [instance] Rel.fin Rel.inh

variable {P Q : Type}

namespace Rel

instance : Preorder (Rel P) where
  le T R := ∃ (m : P → T.L → Prop) (f : P → T.L → R.L),
    ∀ x, T.r x ↔ (∀ p, m p (x p)) ∧ R.r fun p => f p (x p)
  le_refl T := ⟨fun _ _ => True, fun _ x => x, by simp⟩
  le_trans := fun _ _ _ ⟨m, f, h⟩ ⟨n, g, k⟩ => ⟨fun p x => m p x ∧ n p (f p x), fun p x => g p (f p x),
    fun x => by simp only [h, k, forall_and, and_assoc]⟩

/-- Construction for zero one arrays used in `Cost.MonotoneAdditiveFunctionalsPrice.st_one`. -/
abbrev one : Rel P := ⟨Unit, fun _ => True, ⟨fun _ => (), trivial⟩⟩

/-- Construction for zero one arrays used in `Cost.MonotoneAdditiveFunctionalsPrice.Rel.mul_le`, `Cost.MonotoneAdditiveFunctionalsPrice.st_mul`. -/
abbrev mul (T R : Rel P) : Rel P := ⟨T.L × R.L, fun x => T.r (fun p => (x p).1) ∧ R.r fun p => (x p).2,
  let ⟨x, h⟩ := T.ex; let ⟨y, k⟩ := R.ex; ⟨fun p => (x p, y p), h, k⟩⟩

/-- Construction for zero one arrays used in `Cost.MonotoneAdditiveFunctionalsPrice.st_pow`, `Cost.MonotoneAdditiveFunctionalsPrice.st_prod`. -/
abbrev pi {ι : Type} [Fintype ι] [DecidableEq ι] (T : ι → Rel P) : Rel P :=
  ⟨∀ i, (T i).L, fun x => ∀ i, (T i).r fun p => x p i,
    ⟨fun p i => (T i).ex.choose p, fun i => (T i).ex.choose_spec⟩⟩

/-- Construction for zero one arrays used in `Cost.MonotoneAdditiveFunctionalsPrice.Rel.push_le`, `Cost.MonotoneAdditiveFunctionalsPrice.push_st`. -/
abbrev push [Fintype P] [DecidableEq P] (g : P → Q) (T : Rel P) : Rel Q :=
  ⟨P → T.L, fun x => T.r fun p => x (g p) p, let ⟨x, h⟩ := T.ex; ⟨fun _ => x, h⟩⟩

/-- Construction for zero one arrays used in `Cost.MonotoneAdditiveFunctionalsPrice.Res.cyc`, `Cost.MonotoneAdditiveFunctionalsPrice.Cyc.res`. -/
abbrev equalityWire (a b : P) (X : Type) [Fintype X] [Nonempty X] : Rel P :=
  ⟨X, fun x => x a = x b, ⟨fun _ => Classical.arbitrary X, rfl⟩⟩

lemma mul_le {T T' R R' : Rel P} : T ≤ T' → R ≤ R' → T.mul R ≤ T'.mul R' :=
  fun ⟨m, f, h⟩ ⟨n, g, k⟩ => ⟨fun p x => m p x.1 ∧ n p x.2, fun p x => (f p x.1, g p x.2), fun _ => by
    simp only [h, k, forall_and]; tauto⟩

lemma push_le [Fintype P] [DecidableEq P] (g : P → Q) {T R : Rel P} : T ≤ R → T.push g ≤ R.push g :=
  fun ⟨m, f, h⟩ => ⟨fun q x => ∀ p, g p = q → m p (x p), fun _ x p => f p (x p), fun _ =>
    (h _).trans (and_congr_left' ⟨fun k _ p e => e ▸ k p, fun k p => k _ p rfl⟩)⟩

end Rel

/-- `Antisymmetrization (Rel P) (· ≤ ·)`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.st_le`, `Cost.MonotoneAdditiveFunctionalsPrice.st_eq`. -/
def Stock (P : Type) := Antisymmetrization (Rel P) (· ≤ ·)

instance : PartialOrder (Stock P) := inferInstanceAs (PartialOrder (Antisymmetrization _ _))

/-- `Quotient.mk _ T`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.st_le`, `Cost.MonotoneAdditiveFunctionalsPrice.st_eq`. -/
def Rel.st (T : Rel P) : Stock P := Quotient.mk _ T

lemma st_surj (t : Stock P) : ∃ T : Rel P, T.st = t := Quotient.exists_rep t

lemma st_le {T R : Rel P} (f : P → T.L → R.L) (h : ∀ x, T.r x ↔ R.r fun p => f p (x p)) :
    T.st ≤ R.st := ⟨fun _ _ => True, f, by simpa using h⟩

lemma st_eq {T R : Rel P} (f : T.L → R.L) (hf : f.Surjective) (h : ∀ x, T.r x ↔ R.r fun p => f (x p)) :
    T.st = R.st :=
  le_antisymm (st_le (fun _ => f) h)
    (st_le (fun _ => Function.surjInv hf) fun x => by simp [h, Function.surjInv_eq])

instance : Mul (Stock P) :=
  ⟨Quotient.map₂ Rel.mul fun _ _ h _ _ k => ⟨Rel.mul_le h.1 k.1, Rel.mul_le h.2 k.2⟩⟩

instance : One (Stock P) := ⟨Rel.one.st⟩

lemma st_mul (T R : Rel P) : T.st * R.st = (T.mul R).st := rfl

lemma st_one : (1 : Stock P) = Rel.one.st := rfl

instance : CommMonoid (Stock P) where
  mul_assoc := by
    rintro ⟨T⟩ ⟨R⟩ ⟨S⟩
    exact st_eq (T := (T.mul R).mul S) (R := T.mul (R.mul S)) _ (Equiv.prodAssoc _ _ _).surjective
      fun _ => and_assoc
  one_mul := by
    rintro ⟨T⟩; exact st_eq (T := Rel.one.mul T) (R := T) _ Prod.snd_surjective fun _ => by simp
  mul_one := by
    rintro ⟨T⟩; exact st_eq (T := T.mul Rel.one) (R := T) _ Prod.fst_surjective fun _ => by simp
  mul_comm := by
    rintro ⟨T⟩ ⟨R⟩; exact st_eq (T := T.mul R) (R := R.mul T) _ Prod.swap_surjective fun _ => and_comm

instance : IsOrderedMonoid (Stock P) where
  mul_le_mul_left := by rintro ⟨T⟩ ⟨R⟩ h ⟨S⟩; exact Rel.mul_le h le_rfl

lemma Stock.one_le (t : Stock P) : 1 ≤ t := by
  obtain ⟨T, rfl⟩ := st_surj t
  obtain ⟨x, h⟩ := T.ex
  exact st_le (T := Rel.one) (fun p _ => x p) fun _ => by simpa using h

lemma Stock.pow_le (t : Stock P) {m n : ℕ} (h : m ≤ n) : t ^ m ≤ t ^ n := pow_le_pow_right' t.one_le h

lemma st_prod {ι : Type} [Fintype ι] [DecidableEq ι] (T : ι → Rel P) :
    ∏ i, (T i).st = (Rel.pi T).st := by
  let R (s : Finset ι) : Rel P := ⟨∀ i, (T i).L, fun x => ∀ i ∈ s, (T i).r fun p => x p i,
    let ⟨x, h⟩ := (Rel.pi T).ex; ⟨x, fun i _ => h i⟩⟩
  have (s : Finset ι) : ∏ i ∈ s, (T i).st = (R s).st := by
    induction s using Finset.induction with
    | empty => exact le_antisymm (Stock.one_le _) (st_le (R := Rel.one) (fun _ _ => ()) (by simp [R]))
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, st_mul]
      refine st_eq (fun x : (T a).L × ∀ i, (T i).L => Function.update x.2 a x.1)
        (fun (x : ∀ i, (T i).L) => ⟨(x a, x), Function.update_eq_self a x⟩) fun x => ?_
      simp only [R, Finset.forall_mem_insert, Function.update_self]
      exact and_congr_right' (forall₂_congr fun i hi => by
        simp [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)])
  rw [this]
  exact st_eq id Function.surjective_id (by simp [R])

lemma st_pow (T : Rel P) (k : ℕ) : T.st ^ k = (Rel.pi fun _ : Fin k => T).st := by
  simp [← st_prod]

/-- Construction for zero one arrays used in `Cost.MonotoneAdditiveFunctionalsPrice.push_st`, `Cost.MonotoneAdditiveFunctionalsPrice.push_link`. -/
def push [Fintype P] [DecidableEq P] (g : P → Q) : Stock P →* Stock Q where
  toFun := Quotient.map (Rel.push g) fun _ _ h => ⟨Rel.push_le g h.1, Rel.push_le g h.2⟩
  map_one' := st_eq (T := Rel.one.push g) (R := Rel.one) (fun _ => ()) (fun _ => ⟨fun _ => (), rfl⟩)
    fun _ => Iff.rfl
  map_mul' := by
    rintro ⟨T⟩ ⟨R⟩
    exact st_eq (T := (T.mul R).push g) (R := (T.push g).mul (R.push g)) _
      (Equiv.arrowProdEquivProdArrow _ _ _).surjective fun _ => Iff.rfl

lemma push_st [Fintype P] [DecidableEq P] (g : P → Q) (T : Rel P) : push g T.st = (T.push g).st := rfl

variable (a b : P) (X Y : Type) [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

/-- `(Rel.equalityWire a b X).st`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.link_le`, `Cost.MonotoneAdditiveFunctionalsPrice.link_pow`. -/
def link : Stock P := (Rel.equalityWire a b X).st

/-- `link a b Bool`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.link_le_bitWire_pow`, `Cost.MonotoneAdditiveFunctionalsPrice.bitWire_pow_le_link`. -/
abbrev bitWire : Stock P := link a b Bool

@[simp] lemma push_link [Fintype P] [DecidableEq P] (g : P → Q) :
    push g (link a b X) = link (g a) (g b) X := by
  classical
  refine le_antisymm (show (Rel.equalityWire a b X).push g ≤ Rel.equalityWire (g a) (g b) X from ?_)
    (st_le (T := Rel.equalityWire _ _ X) (R := (Rel.equalityWire a b X).push g) (fun _ x _ => x) fun _ => Iff.rfl)
  refine ⟨fun q x => q = g a → q = g b → x a = x b, fun q x => if q = g a then x a else x b, fun x => ?_⟩
  by_cases h : g a = g b
  · simp [h]
  · simp [h, Ne.symm h]

@[simp] lemma link_self : link a a X = 1 :=
  le_antisymm (st_le (T := Rel.equalityWire a a X) (R := Rel.one) (fun _ _ => ()) (by simp)) (Stock.one_le _)

lemma link_comm : link a b X = link b a X := st_eq id Function.surjective_id fun _ => eq_comm

lemma link_le (h : Fintype.card X ≤ Fintype.card Y) : link a b X ≤ link a b Y :=
  let ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  st_le (T := Rel.equalityWire a b X) (R := Rel.equalityWire a b Y) (fun _ => f) (by simp)

lemma link_pow (k : ℕ) : link a b X ^ k = link a b (Fin k → X) := by
  rw [link, st_pow]
  exact st_eq id Function.surjective_id fun _ => funext_iff.symm

lemma link_le_bitWire_pow {k : ℕ} (h : Fintype.card X ≤ 2 ^ k) : link a b X ≤ bitWire a b ^ k := by
  rw [link_pow]; exact link_le _ _ _ _ (by simpa)

lemma bitWire_pow_le_link {k : ℕ} (h : 2 ^ k ≤ Fintype.card X) : bitWire a b ^ k ≤ link a b X := by
  rw [link_pow]; exact link_le _ _ _ _ (by simpa)

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
