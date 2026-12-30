-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.MonoidAction

noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X Y X' Y' U : L.Sheaf Unit} {F : L.Sheaf ι}
  {G : L.Sheaf κ} {H : L.Sheaf μ}

/-- Reduce site avoidance to the corresponding conditions on the inputs. -/
macro (name := tacticOffSites) "off_sites" : tactic => `(tactic| ((repeat' with_reducible first
  | assumption | (apply Sheaf.Apart.symm; assumption)
  | apply Sheaf.Apart.sup_left | apply Sheaf.Apart.inf_left | apply Sheaf.Apart.mul_left | apply Sheaf.Apart.smul_left
  | apply Sheaf.Apart.sup_right | apply Sheaf.Apart.inf_right | apply Sheaf.Apart.mul_right | apply Sheaf.Apart.smul_right
  | exact Sheaf.Apart.top_left | exact Sheaf.Apart.top_right | exact Sheaf.Apart.bot_left | exact Sheaf.Apart.bot_right); done))

theorem prod_fst {L : Lin} (X : L.Sub ι) (Y : L.Sub κ) : (X.prod Y).comap .inl = X := by ext; simp
theorem prod_snd {L : Lin} (X : L.Sub ι) (Y : L.Sub κ) : (X.prod Y).comap .inr = Y := by ext; simp

theorem apart_prod : Sheaf.Apart F (G.prod H) ↔ Sheaf.Apart F G ∧ Sheaf.Apart F H := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => Sheaf.Apart.symm ((ApartFrom F).prod h.1.symm h.2.symm)⟩
  exacts [prod_fst G H ▸ Sheaf.Apart.symm ((ApartFrom F).comap h.symm), prod_snd G H ▸ Sheaf.Apart.symm ((ApartFrom F).comap h.symm)]

theorem prod_apart : Sheaf.Apart (G.prod H) F ↔ Sheaf.Apart G F ∧ Sheaf.Apart H F := by simp only [apart_comm (G := F), apart_prod]
theorem apart_sat (h : Sheaf.Apart F G) : Sheaf.Apart F (sheaf (sat G)) := h.imp fun _ h => ⟨h.1, lies_sheaf (Lies.on_sat h.2)⟩
theorem apart_map (f : Mat κ μ) (h : Sheaf.Apart F G) : Sheaf.Apart F (G.map f) := .symm ((ApartFrom F).map h.symm)
theorem apart_comap (f : Mat μ κ) (h : Sheaf.Apart F G) : Sheaf.Apart F (G.comap f) := .symm ((ApartFrom F).comap h.symm)

theorem exists_move_both (h : Sheaf.Apart F G) {g g'} (k : Sheaf.Apart (move g F) (move g' G)) : ∃ e, move e F = move g F ∧ move e G = move g' G := by
  suffices ∀ g, Sheaf.Apart F (move g G) → ∃ e, move e F = F ∧ move e G = move g G by
    obtain ⟨e, a, b⟩ := this (g⁻¹ * g') (by simpa [move_mul] using k.move g⁻¹)
    exact ⟨g * e, by simp [move_mul, a, b]⟩
  intro g ⟨S', a', b'⟩
  obtain ⟨S, T, c, c', d, a, b⟩ := h.exists_countable
  have b' : Lies (g ⁻¹' S'ᶜ) G := by simpa [Equiv.image_symm_eq_preimage] using Lies.image b' g⁻¹
  classical
  let A := S ∩ S'
  let B := T ∩ g ⁻¹' S'ᶜ
  have d : Disjoint A B := d.mono Set.inter_subset_left Set.inter_subset_left
  have : Countable ↥(A ∪ B) := ((c.mono Set.inter_subset_left).union (c'.mono Set.inter_subset_left)).to_subtype
  obtain ⟨e, he⟩ := Cardinal.extend_function_of_lt (s := A ∪ B) ⟨fun s => if s.1 ∈ A then s.1 else g s, fun ⟨s, hs⟩ ⟨t, ht⟩ e => by
    have := g.injective (a₁ := s) (a₂ := t)
    simp only [A, B] at *; grind⟩ (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_mk) ⟨.refl _⟩
  exact ⟨e, Lies.fixed (Lies.inter a a') fun s h => (he ⟨s, .inl h⟩).trans (ite_eq_left h),
    Lies.congr (Lies.inter b b') fun s h => (he ⟨s, .inr h⟩).trans (ite_eq_right (d.notMem_of_mem_right h))⟩

/-- Conditions for pairs with fields `le`, `sat_eq`, `pos`. See `Places.lat_add`. -/
structure IsLat (Y X : L.Sheaf Unit) : Prop where
  le : Y ≤ X
  sat_eq : sat Y = sat X
  pos : 0 < rk (sat X)

namespace IsLat

theorem top : IsLat (⊤ : L.Sheaf Unit) ⊤ := ⟨le_rfl, rfl, by simp⟩
theorem hi (h : IsLat Y X) : IsLat X X := ⟨le_rfl, rfl, h.pos⟩
theorem lo (h : IsLat Y X) : IsLat Y Y := ⟨le_rfl, rfl, h.sat_eq ▸ h.pos⟩
theorem move (h : IsLat Y X) (g) : IsLat (move g Y) (move g X) := ⟨by simp [h.le], by simp [h.sat_eq], by simp [h.pos]⟩
theorem sup (h : IsLat Y X) (k : IsLat Y' X) : IsLat (Y ⊔ Y') X := ⟨sup_le h.le k.le, by simp [h.sat_eq, k.sat_eq], h.pos⟩
theorem inf (h : IsLat Y X) (k : IsLat Y' X) : IsLat (Y ⊓ Y') X := ⟨inf_le_left.trans h.le, by simp [h.sat_eq, k.sat_eq], h.pos⟩
theorem upper (h : IsLat Y X) (l : Y ≤ U) (k : U ≤ X) : IsLat U X := ⟨k, (sat.mono k).antisymm (h.sat_eq ▸ sat.mono l), h.pos⟩

theorem lower (h : IsLat Y X) (l : Y ≤ U) (k : U ≤ X) : IsLat Y U :=
  ⟨l, h.sat_eq.trans (h.upper l k).sat_eq.symm, (h.upper l k).lo.pos⟩

theorem sub (h : IsLat Y X) (k : IsLat Y' X) : IsLat (Y ⊓ Y') Y' := (h.inf k).lower inf_le_right k.le

theorem mul (h : IsLat Y X) (k : IsLat Y' X') (a : Sheaf.Apart Y Y' := by off_sites) (b : Sheaf.Apart X Y' := by off_sites)
    (c : Sheaf.Apart X X' := by off_sites) : IsLat (Y * Y') (X * X') :=
  ⟨(b.mul_le_mul_left h.le).trans (c.mul_le_mul_right k.le), by rw [sat_mul a, sat_mul c, h.sat_eq, k.sat_eq], rk_mul c ▸ mul_pos h.pos k.pos⟩

end IsLat

variable (L) in
/-- Construction for pairs used in `Places.Lat`, `Places.Lat.col`. -/
def copies : Setoid {p : L.Sheaf Unit × L.Sheaf Unit // IsLat p.1 p.2} where
  r p q := ∃ g, move g p.1.1 = q.1.1 ∧ move g p.1.2 = q.1.2
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨g, a, b⟩ => ⟨g⁻¹, by simp [← a, ← b]⟩, fun ⟨g, a⟩ ⟨h, b⟩ => ⟨h * g, by simp [move_mul, a, b]⟩⟩

variable (L) in
/-- `Quotient (copies L)`, as used in `Places.lat_add`, `Places.lat_inf`. -/
def Lat : Type := Quotient (copies L)

/-- `⟦⟨(Y, X), h⟩⟧`, as used in `Places.lat`. -/
def IsLat.toLat (h : IsLat Y X) : Lat L := ⟦⟨(Y, X), h⟩⟧

open Classical in
/-- `if h : IsLat Y X then h.toLat else IsLat.top.toLat`, as used in `Places.lat_add`, `Places.lat_inf`. -/
def lat (Y X : L.Sheaf Unit) : Lat L := if h : IsLat Y X then h.toLat else IsLat.top.toLat

theorem lat_eq_iff (h : IsLat Y X) (k : IsLat Y' X') : lat Y X = lat Y' X' ↔ ∃ g, move g Y = Y' ∧ move g X = X' := by
  simp only [lat, h, k, dite_true]; exact Quotient.eq (r := copies L)

theorem lat_move (g) (Y X : L.Sheaf Unit) : lat (move g Y) (move g X) = lat Y X := by
  by_cases h : IsLat Y X
  · exact ((lat_eq_iff h (h.move g)).2 ⟨g, rfl, rfl⟩).symm
  · have : ¬IsLat (move g Y) (move g X) := fun k => h (by simpa using k.move g⁻¹)
    simp [lat, h, this]

theorem Lat.exists_off {α : Type} [Countable α] (x : Lat L) (F : α → L.Sheaf ι) :
    ∃ Y X, lat Y X = x ∧ IsLat Y X ∧ ∀ a, Sheaf.Apart Y (F a) ∧ Sheaf.Apart X (F a) := by
  obtain ⟨⟨Y, X⟩, h⟩ := x
  obtain ⟨S, c, l⟩ := exists_lies_family F
  obtain ⟨T, d, k⟩ := exists_lies (Y.prod X)
  obtain ⟨g, -, e⟩ := Lies.exists_move (F := (⊤ : L.Sheaf Unit)) (S := ∅) (by simp) c (by simp) d
  exact ⟨_, _, (lat_move g Y X).trans (dite_eq_left h), h.move g, fun a => by simpa [prod_apart] using (Lies.apart (l a) (Lies.image k g) e).symm⟩

theorem Lat.exists_rep (x : Lat L) (F : L.Sheaf ι) : ∃ Y X, lat Y X = x ∧ IsLat Y X ∧ Sheaf.Apart Y F ∧ Sheaf.Apart X F := by
  simpa using x.exists_off fun _ : Unit => F

/-- Choose fresh site data and introduce the corresponding avoidance evidence. -/
macro "fresh " x:term:max Y:ident X:ident h:ident F:term:max : tactic => `(tactic|
  (obtain ⟨$Y, $X, e, $h, k⟩ := Lat.exists_rep $x $F; subst e; try simp only [apart_prod] at k
   casesm* _ ∧ _))

theorem exists_lift {α : Sort*} (F : L.Sheaf ι) (f : L.Sheaf Unit → L.Sheaf Unit → α) (e : ∀ g Y X, move g F = F → f (move g Y) (move g X) = f Y X) :
    ∃ φ : Lat L → α, ∀ Y X, IsLat Y X → Sheaf.Apart Y F → Sheaf.Apart X F → φ (lat Y X) = f Y X := by
  choose Y X k l a using fun x : Lat L => x.exists_rep F
  refine ⟨fun x => f (Y x) (X x), fun Y' X' h b c => ?_⟩
  obtain ⟨g, p, q⟩ := (lat_eq_iff (l _) h).1 (k _)
  obtain ⟨g', r, s⟩ := exists_move_both (prod_apart.2 (a (lat Y' X'))) (g := g) (g' := 1) (by simp [prod_apart, p, q, b, c])
  have u := congrArg (comap .inl) r
  have v := congrArg (comap .inr) r
  simp only [Lax.map_prod, prod_fst, prod_snd, p, q] at u v
  exact (e g' _ _ (by simpa using s)).symm.trans (by rw [u, v])

theorem move_prod_eq {g} (h : move g (F.prod G) = F.prod G) : move g F = F ∧ move g G = G :=
  ⟨by simpa [prod_fst] using congrArg (comap .inl) h, by simpa [prod_snd] using congrArg (comap .inr) h⟩

theorem exists_lift₂ (f f' : L.Sheaf Unit → L.Sheaf Unit → L.Sheaf Unit → L.Sheaf Unit → L.Sheaf Unit)
    (e : ∀ g a b c d, f (move g a) (move g b) (move g c) (move g d) = move g (f a b c d) ∧
      f' (move g a) (move g b) (move g c) (move g d) = move g (f' a b c d) := by simp) :
    ∃ φ : Lat L → Lat L → Lat L, ∀ {Y X Y' X'}, IsLat Y X → IsLat Y' X' → Sheaf.Apart Y Y' → Sheaf.Apart X Y' → Sheaf.Apart Y X' →
      Sheaf.Apart X X' → φ (lat Y X) (lat Y' X') = lat (f Y X Y' X') (f' Y X Y' X') := by
  choose φ h using fun Y X : L.Sheaf Unit => exists_lift (Y.prod X) (fun Y' X' => lat (f Y X Y' X') (f' Y X Y' X')) fun g Y' X' h => by
    conv_lhs => rw [← (move_prod_eq h).1, ← (move_prod_eq h).2]
    simp only [e, lat_move]
  choose Y X k l _ using fun x : Lat L => x.exists_rep (⊤ : L.Sheaf Unit)
  refine ⟨fun x => φ (Y x) (X x), fun {A B Y' X'} p q a b c d => ?_⟩
  obtain ⟨g, u, v⟩ := (lat_eq_iff p (l _)).1 (k _).symm
  dsimp only
  rw [← u, ← v, ← lat_move g Y', h _ _ _ _ (q.move g) (by simp [apart_prod, a.symm, b.symm]) (by simp [apart_prod, c.symm, d.symm])]
  simp only [e, lat_move]

instance : Zero (Lat L) := ⟨lat ⊤ ⊤⟩
instance : Add (Lat L) := ⟨(exists_lift₂ (fun Y _ Y' _ => Y * Y') fun _ X _ X' => X * X').choose⟩
instance : Min (Lat L) := ⟨(exists_lift₂ (fun Y X Y' X' => Y * X' ⊔ X * Y') fun _ X _ X' => X * X').choose⟩
instance : Max (Lat L) := ⟨(exists_lift₂ (fun Y X Y' X' => Y * X' ⊓ X * Y') fun _ X _ X' => X * X').choose⟩
instance : Sub (Lat L) := ⟨(exists_lift₂ (fun Y X Y' X' => Y * X' ⊓ X * Y') fun _ X Y' _ => X * Y').choose⟩

section
variable (h : IsLat Y X) (k : IsLat Y' X') (a : Sheaf.Apart Y Y' := by off_sites) (b : Sheaf.Apart X Y' := by off_sites)
  (c : Sheaf.Apart Y X' := by off_sites) (d : Sheaf.Apart X X' := by off_sites)
include h k a b c d

theorem lat_add : lat Y X + lat Y' X' = lat (Y * Y') (X * X') :=
  (exists_lift₂ (fun Y _ Y' _ => Y * Y') fun _ X _ X' => X * X').choose_spec h k a b c d
theorem lat_inf : lat Y X ⊓ lat Y' X' = lat (Y * X' ⊔ X * Y') (X * X') :=
  (exists_lift₂ (fun Y X Y' X' => Y * X' ⊔ X * Y') fun _ X _ X' => X * X').choose_spec h k a b c d
theorem lat_sup : lat Y X ⊔ lat Y' X' = lat (Y * X' ⊓ X * Y') (X * X') :=
  (exists_lift₂ (fun Y X Y' X' => Y * X' ⊓ X * Y') fun _ X _ X' => X * X').choose_spec h k a b c d
theorem lat_sub : lat Y X - lat Y' X' = lat (Y * X' ⊓ X * Y') (X * Y') :=
  (exists_lift₂ (fun Y X Y' X' => Y * X' ⊓ X * Y') fun _ X Y' _ => X * Y').choose_spec h k a b c d

omit a
theorem IsLat.min : IsLat (Y * X' ⊔ X * Y') (X * X') := (h.mul k.hi).sup (h.hi.mul k)
theorem IsLat.max : IsLat (Y * X' ⊓ X * Y') (X * X') := (h.mul k.hi).inf (h.hi.mul k)
theorem IsLat.diff : IsLat (Y * X' ⊓ X * Y') (X * Y') := (h.mul k.hi).sub (h.hi.mul k)

end

/-- Construction for pairs used in `Places.IsLat.col`, `Places.Lat.col_sub`. -/
def Lat.col : Lat L → ℝ := Quotient.lift (fun p => (height p.1.1 - height p.1.2) / rk (sat p.1.2)) fun _ _ ⟨_, a, b⟩ => by simp [← a, ← b]

theorem IsLat.col (h : IsLat Y X) : (lat Y X).col = (height Y - height X) / rk (sat X) := by simp only [lat, h, dite_true]; rfl

end GaussianFoundations.Places
