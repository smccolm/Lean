-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.FactorExchange

noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology
variable {L : Lin} {ι κ κ' : Type} [Finite ι] [Finite κ] [Finite κ']

theorem map_prod_sup (X : L.Sub κ) (X' : L.Sub κ') (f : Mat κ ι) (f' : Mat κ' ι) :
    (X.prod X' ⊓ ker (0 : Mat _ ι)).map (f.comp .fst + f'.comp .snd) = X.map f ⊔ X'.map f' := by
  ext x; simp only [Lin.Sub.mem_sup, Lin.Sub.mem_map]; constructor
  · rintro ⟨u, m, rfl⟩; exact ⟨_, ⟨_, (Lin.Sub.mem_prod.1 m.1).1, rfl⟩, _, ⟨_, (Lin.Sub.mem_prod.1 m.1).2, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨a, m, rfl⟩, _, ⟨b, m', rfl⟩, rfl⟩; exact ⟨Sum.elim a b, by simp [m, m']⟩

theorem map_prod_inf (X : L.Sub κ) (X' : L.Sub κ') (f : Mat κ ι) (f' : Mat κ' ι) :
    (X.prod X' ⊓ ker (f.comp .fst - f'.comp .snd)).map (f.comp .fst) = X.map f ⊓ X'.map f' := by
  ext x; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_map, Lin.Sub.mem_prod]; constructor
  · rintro ⟨u, m, rfl⟩; exact ⟨⟨_, m.1.1, by simp⟩, _, m.1.2, .symm (by simpa [sub_eq_zero] using m.2)⟩
  · rintro ⟨⟨a, m, e⟩, b, m', e'⟩; exact ⟨Sum.elim a b, by simp [*]⟩

variable [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {F F' H H' : c.Point → L.Sheaf Unit} {G K : ∀ k, L.Sheaf (Fin k)}

variable (c) in
/-- `c.Expr ⊓ On c.σ.sitesᶜ`, as used in `Boxes.gens_le`, `Boxes.Letter.dom`. -/
def Letter : Class L := c.Expr ⊓ On c.σ.sitesᶜ

theorem Letter.dom {X : L.Sub ι} (h : Letter c X) : c.σ.Dom (sheaf X) := c.σ.dom_sheaf (c.reg_of_alg (c.alg_of_expr h.1)) h.2
theorem Letter.isBundle_of_letter {X : L.Sub ι} (h : Letter c X) : Bdl X := c.isBundle_of_expr h.1

theorem gens_le {Y B : L.Sub κ} {Y' B' : L.Sub κ'} (hY : Letter c Y) (hY' : Letter c Y') (b : Bdl B') {p : Mat κ κ'} (l : Y ≤ Y'.comap p) (l' : B ≤ B'.comap p) (k) :
    sheaf (c.σ.Γ k (sheaf Y) ⊓ B.right (Fin k)) ≤ (sheaf (c.σ.Γ k (sheaf Y') ⊓ B'.right (Fin k))).comap (p.right (Fin k)) := by
  have b := Bdl.inf (c.finiteHeight_of_const (c.σ.const_Γ k (sheaf Y'))) (Bdl.right b)
  rw [← sheaf_comap _ b]
  refine sheaf_mono (Bdl.comap b) ?_
  rw [Lin.Sub.comap_inf, ← c.σ.Γ_comap k p (Letter.dom hY'), ← right_comap, ← sheaf_comap _ (Letter.isBundle_of_letter hY')]
  have h := (Letter c).comap (f := p) hY'
  exact inf_le_inf (c.σ.Γ_mono (Letter.dom hY) (Letter.dom h) (sheaf_mono (Letter.isBundle_of_letter h) l)) (by gcongr)

/-- Predicate for slice formulas used in `Boxes.Presents.term`, `Boxes.Presents.first`. -/
def Presents (F F' : c.Point → L.Sheaf Unit) (G : ∀ k, L.Sheaf (Fin k)) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : Mat κ Unit) (Y B : L.Sub κ), Letter c Y ∧ Letter c B ∧
    (∀ᶠ y in c.generic, F y = (sheaf (Y ⊓ y B)).map f ∧ F' y = (sheaf (B ⊓ y Y)).map f) ∧
    ∀ k, (sheaf (c.σ.Γ k (sheaf Y) ⊓ B.right (Fin k))).map (out k f) ≤ G k

namespace Presents

theorem term {Y B : L.Sub Unit} (h : Letter c Y) (h' : Letter c B) : Presents (c := c) (fun y => sheaf (Y ⊓ y B)) (fun y => sheaf (B ⊓ y Y))
    fun k => (sheaf (c.σ.Γ k (sheaf Y) ⊓ B.right (Fin k))).map (out k 1) := ⟨Unit, inferInstance, 1, Y, B, h, h', by simp⟩

theorem first {X : L.Sub Unit} (h : Letter c X) : Presents (c := c) (fun y => sheaf (y X)) (fun _ => sheaf X) fun k => (sheaf X).pow (Fin k) :=
  ⟨Unit, inferInstance, 1, ⊤, X, (Letter c).top, h, by simp, fun k => map_le_iff.2 fun x m => by
    have := sheaf_mono (Bdl.right (Letter.isBundle_of_letter h)) inf_le_right m
    simpa [sheaf_right (Letter.isBundle_of_letter h), out] using this⟩

theorem second {X : L.Sub Unit} (h : Letter c X) :
    Presents (c := c) (fun _ => sheaf X) (fun y => sheaf (y X)) fun k => sheaf ((c.σ.Γ k (sheaf X)).map (out k 1)) :=
  ⟨Unit, inferInstance, 1, X, ⊤, h, (Letter c).top, by simp, fun k => by simp [sheaf_map _ (c.C.neutral (c.σ.const_Γ k (sheaf X)))]⟩

theorem sup_inf : Presents F F' G → Presents H H' K → Presents (F ⊔ H) (F' ⊔ H') (G ⊔ K) ∧ Presents (F ⊓ H) (F' ⊓ H') (G ⊓ K) := by
  rintro ⟨κ, _, f, Y, B, hY, hB, e, l⟩ ⟨κ', _, f', Y', B', hY', hB', e', l'⟩
  have hP (p : Mat _ Unit) : Letter c (Y.prod Y' ⊓ ker p) := by in_class
  have main (p o : Mat (κ ⊕ κ') Unit) (op : L.Sheaf Unit → L.Sheaf Unit → L.Sheaf Unit) (M : ∀ k, L.Sheaf (Fin k))
      (E : ∀ X X', (Lin.Sub.prod X X' ⊓ ker p).map o = op (X.map f) (X'.map f'))
      (h : ∀ k x, (out k f).app ((Mat.fst.right _).app x) ∈ G k → (out k f').app ((Mat.snd.right _).app x) ∈ K k → (p.right _).app x = 0 → (out k o).app x ∈ M k) :
      Presents (fun y => op (F y) (H y)) (fun y => op (F' y) (H' y)) M := by
    refine ⟨_, inferInstance, o, _, _, hP p, (Letter c).prod hB hB', ?_, fun k => map_le_iff.2 fun x m => h k x
      (map_le_iff.1 (l k) (gens_le (hP p) hY (Letter.isBundle_of_letter hB) (inf_le_of_left_le inf_le_left) inf_le_left k m))
      (map_le_iff.1 (l' k) (gens_le (hP p) hY' (Letter.isBundle_of_letter hB') (inf_le_of_left_le inf_le_right) inf_le_right k m))
      (by simpa using gens_le (hP p) (Letter c).bot Bdl.top inf_le_right le_top k m)⟩
    have d {ι : Type} [Finite ι] {X : L.Sub ι} (h : Letter c X) := c.eventually_dom (c.alg_of_expr h.1)
    have S {X X'} (b : Bdl X) (b' : Bdl X') : op ((sheaf X).map f) ((sheaf X').map f') = (sheaf (Lin.Sub.prod X X' ⊓ ker p : L.Sub _)).map o := by
      rw [sheaf_inf (Bdl.prod b b') (Bdl.comap Bdl.bot), sheaf_prod b b', sheaf_ker, E]
    filter_upwards [e, e', d hY, d hB, d hY', d hB'] with y e e' dY dB dY' dB'
    rw [e.1, e'.1, e.2, e'.2, S (Bdl.inf (Letter.isBundle_of_letter hY) (y.isBundle_point_apply _)) (Bdl.inf (Letter.isBundle_of_letter hY') (y.isBundle_point_apply _)),
      S (Bdl.inf (Letter.isBundle_of_letter hB) (y.isBundle_point_apply _)) (Bdl.inf (Letter.isBundle_of_letter hB') (y.isBundle_point_apply _)), y.emb.map_inf (y.Dom.prod dY dY') (y.Dom.comap y.Dom.bot),
      y.emb.map_prod dY dY', y.emb.map_prod dB dB', y.emb.map_comap _ y.Dom.bot, y.emb.map_bot, Lin.Sub.prod_inf, Lin.Sub.prod_inf]
    exact ⟨by rw [inf_right_comm], by rw [inf_assoc]⟩
  refine ⟨main _ _ (· ⊔ ·) _ (map_prod_sup · · f f') fun k x m m' _ => Lin.Sub.mem_sup.2 ⟨_, m, _, m', by ext; simp [out]⟩,
    main _ _ (· ⊓ ·) _ (map_prod_inf · · f f') fun k x m m' z => Lin.Sub.mem_inf.2 ⟨by simpa [out] using m, ?_⟩⟩
  convert m' using 1; ext a; simpa [out, sub_eq_zero] using congrFun z (a, ())

theorem finsetSup {α : Type*} {s : Finset α} {F F' : α → c.Point → L.Sheaf Unit} {G : α → ∀ k, L.Sheaf (Fin k)} (h : ∀ i ∈ s, Presents (F i) (F' i) (G i)) :
    Presents (fun y => s.sup (F · y)) (fun y => s.sup (F' · y)) fun k => s.sup (G · k) := by
  induction s using Finset.cons_induction with
  | empty => simpa using first (Letter c).bot
  | cons i s _ ih => simp only [Finset.sup_cons]; exact ((h i (by simp)).sup_inf (ih fun j m => h j (by simp [m]))).1

protected theorem sorted {F F' : ℕ → c.Point → L.Sheaf Unit} {G : ℕ → ∀ k, L.Sheaf (Fin k)} (h : ∀ i, Presents (F i) (F' i) (G i)) :
    ∀ m r, Presents (fun y => sorted (F · y) m r) (fun y => sorted (F' · y) m r) fun k => sorted (G · k) m r
  | _, 0 => by simpa using first (Letter c).top
  | 0, _ + 1 => by simpa using first (Letter c).bot
  | m + 1, r + 1 => ((Presents.sorted h m (r + 1)).sup_inf ((Presents.sorted h m r).sup_inf (h m)).2).1

variable [RegularDivisors L] [MovingDivisors c] {I I' : ℕ → c.Point → L.Sheaf Unit} {G : ℕ → ∀ k, L.Sheaf (Fin k)} {D D' : c.Div}
  (h : ∀ n, Presents (I n) (I' n) (G n)) (t : ∀ᶠ y in c.generic, TendsTo (I · y) (D y))

omit h t in
omit [RegularDivisors L] [MovingDivisors c] in
theorem exists_square {G} : Presents F F' G → ∃ (P : Square c) (a : c.Alg P.Y) (b : Bdl P.B), (∀ᶠ y in c.generic, F y = P.slice y ∧ F' y = (P.swap a b).slice y) ∧
    ∀ k, (sheaf (P.gens k)).map (out k P.f) ≤ G k := fun ⟨κ, _, f, Y, B, hY, hB, e⟩ =>
  ⟨⟨κ, f, Y, B, c.reg_of_alg (c.alg_of_expr hY.1), Letter.isBundle_of_letter hY, c.alg_of_expr hB.1, hY.2, hB.2⟩, c.alg_of_expr hY.1, Letter.isBundle_of_letter hB, e⟩

theorem lower {α : Type*} [Countable α] {I I' : α → c.Point → L.Sheaf Unit} {G : α → ∀ k, L.Sheaf (Fin k)} (h : ∀ n, Presents (I n) (I' n) (G n)) :
    ∀ᶠ y : c.Point in c.generic, ∀ (i : ℕ → α) (D : c.Div), (∀ᶠ y in c.generic, TendsTo (fun n => I (i n) y) (D y)) → ∀ J' J, c.Regular J' → IsPure y J' →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ k in atTop, boxLen D J' J ≤ lenMod J' (G (i n) k ⊔ sheaf (c.σ.van k J)) - rk (c.σ.van k J) * (∫ v, J' v) + ε := by
  choose P a b e l using fun n => (h n).exists_square
  filter_upwards [eventually_countable_forall.2 fun n => (P n).excessMod_sections_le (b n)] with y s i D t J' J r p ε hε
  have : Approach (fun n => P (i n)) D := (t.and (eventually_countable_forall.2 e)).mono fun y h => by simpa only [h.2] using h.1
  refine (this.lower r hε J).mono fun n h => h.mono fun k h => ?_
  linarith [s (i n) J' r p k _ (neutral_van (c := c) k J).1, lenMod_mono r.integrable (sup_le_sup_right (l (i n) k) (sheaf (c.σ.van k J)))]

include h t in
theorem exchange (t' : ∀ᶠ y in c.generic, TendsTo (I' · y) (D' y)) :
    ∀ᶠ y : c.Point in c.generic, ∀ J' J, c.Regular J' → c.Regular J → IsPure y J' → boxLen D J' J ≤ boxLen D' J J' := by
  choose P a b e _ using fun n => (h n).exists_square
  refine Approach.exchange (P := P) ?_ a b ?_ <;> filter_upwards [t, t', eventually_countable_forall.2 e] with y t t' e
  exacts [by simpa only [e] using t, by simpa only [e] using t']

end Presents
end GaussianFoundations.Boxes
