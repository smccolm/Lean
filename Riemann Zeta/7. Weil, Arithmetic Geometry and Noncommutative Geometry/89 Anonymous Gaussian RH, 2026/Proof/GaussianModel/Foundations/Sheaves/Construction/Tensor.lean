-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Supports

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]

namespace Build
variable {X X' : L.Sub ι} {Y Y' : L.Sub κ}

theorem map_tens_map (h : Indep X Y) (f : Mat ι μ) (g : Mat κ ν) : (X.tens Y).map (f.tens g) = (X.map f).tens (Y.map g) := by
  rw [GaussianFoundations.map_tens (by indep), tens_map h, Lin.Sub.map_map, Mat.tens]

theorem tens_inf_ker (h : Indep X Y) (f : Mat ι μ) (g : Mat κ ν) : X.tens Y ⊓ ker (f.tens g) = (X ⊓ ker f).tens Y ⊔ X.tens (Y ⊓ ker g) := by
  refine (eq_of_le_of_rk_le (le_inf (sup_le (tens_mono inf_le_left le_rfl) (tens_mono le_rfl inf_le_left)) ?_) ?_).symm
  · rw [← map_le_iff, Lin.Sub.map_sup, map_tens_map (by indep), map_tens_map (by indep)]; simp [map_inf_comap]
  have := rk_exact (f.tens g) (X.tens Y)
  rw [map_tens_map h, rk_tens h, rk_tens (by indep), eq_sub_of_add_eq' (rk_exact f X), eq_sub_of_add_eq' (rk_exact g Y)] at this
  rw [rk_tens_sup_tens (by indep) (by indep) (by indep) inf_le_left inf_le_left]; linarith

end Build
open Build

namespace Pres
variable (p p' : Pres L ι) (q : Pres L κ) (r : Pres L μ)

/-- Construction for tensor used in `Sheaf.Pres.val_tens_le`, `Sheaf.Pres.val_map_tens`. -/
@[reducible] def tens : Pres L (ι × κ) :=
  ⟨p.κ × q.κ, fun k => p.V k.1 + q.V k.2, p.X.tens q.X, p.f.tens q.f, fun _ => add_nonneg (p.nonneg _) (q.nonneg _), Bdl.tens p.bdl q.bdl⟩

variable [Moves L]

theorem val_tens_comm : (p.tens q).val = (q.tens p).val.reindex (.prodComm κ ι) := by
  have : (sheaf (p.tens q).X ⊓ ideals (p.tens q).V) = (sheaf (q.tens p).X ⊓ ideals (q.tens p).V).reindex (.prodComm ..) := by
    ext; simp [sheaf_tens, p.bdl, q.bdl, add_comm]; tauto
  rw [val, this, map_reindex_eq, val, reindex_eq_map, Lin.Sub.map_map]; congr 1; ext; simp; exact Mat.app_comm ..

theorem val_tens_assoc : (p.tens (q.tens r)).val = ((p.tens q).tens r).val.reindex (.prodAssoc ι κ μ) := by
  have : sheaf (p.tens (q.tens r)).X ⊓ ideals (p.tens (q.tens r)).V =
      (sheaf ((p.tens q).tens r).X ⊓ ideals ((p.tens q).tens r).V).reindex (.prodAssoc ..) := by
    rw [reindex_inf, ← sheaf_reindex _ ((p.tens q).tens r).bdl, tens_assoc]; congr 1; ext; simp [add_assoc]
  rw [val, this, map_reindex_eq, val, reindex_eq_map, Lin.Sub.map_map]; congr 1; ext; simp

theorem val_map_tens (f : Mat ι μ) : ((p.map f).tens q).val = (p.tens q).val.map (f.left κ) := by
  simp only [val, Lin.Sub.map_map]; congr 1; ext; simp

theorem val_sup_tens : ((p.sup p').tens q).val = (p.tens q).val ⊔ (p'.tens q).val := by
  have : sheaf ((p.sup p').tens q).X ⊓ ideals ((p.sup p').tens q).V =
      ((sheaf (p.tens q).X ⊓ ideals (p.tens q).V).prod (sheaf (p'.tens q).X ⊓ ideals (p'.tens q).V)).reindex (Equiv.sumProdDistrib ..).symm := by
    ext; simp [sheaf_tens, sheaf_prod, p.bdl, p'.bdl, q.bdl, Bdl.prod p.bdl p'.bdl, forall_and]; tauto
  rw [val, this, map_reindex_eq, val, val, ← map_copair_prod]; congr 1; ext; simp

variable {p p' q}

theorem sat_val_tens (h : Indep p.X q.X) : sat (p.tens q).val = (sat p.val).tens (sat q.val) := by simp only [sat_val, map_tens_map h]

theorem height_val_tens (h : Indep p.X q.X) : height (p.tens q).val = rk (sat q.val) * height p.val + rk (sat p.val) * height q.val := by
  have ⟨S, a, b⟩ := h
  have a' : On S p.K := (On _).inf a (by in_class)
  have b' : On Sᶜ q.K := (On _).inf b (by in_class)
  have d {X Y} := World.deg_tens (S := S) (X := X) (Y := Y) (fun k => -p.V k) fun k => -q.V k
  simp only [height_val, sat_val, show (p.tens q).K = p.K.tens q.X ⊔ p.X.tens q.K from Build.tens_inf_ker h .., neg_add]
  rw [(World.slopes_tens (fun k => -p.V k) (fun k => -q.V k) a' a b' b p.bundle_presentation_subspace p.bdl q.bundle_presentation_subspace q.bdl inf_le_left inf_le_left).1,
    d a b p.bdl q.bdl, d a' b p.bundle_presentation_subspace q.bdl, d a b' p.bdl q.bundle_presentation_subspace, d a' b' p.bundle_presentation_subspace q.bundle_presentation_subspace, ← rk_exact p.f p.X, ← rk_exact q.f q.X]
  unfold K; ring

theorem val_tens_le (h : Indep p.X q.X) (h' : Indep p'.X q.X) : (p.tens q).val ≤ (p'.tens q).val ↔ p.val ≤ p'.val ∨ q.val = ⊥ := by
  by_cases n : q.val = ⊥
  · have : (p.tens q).val = ⊥ := by rw [← sat_eq_bot, sat_val_tens h, n]; simp
    simp [this, n]
  have n' := sat_eq_bot.not.2 n
  rw [or_iff_left n, le_iff_len, le_iff_len (F := p.val), sat_val_tens h, sat_val_tens h', tens_le_iff_left (apart h).indep (apart h').indep n']
  refine and_congr_right fun s => ?_
  rw [len, len, ← val_sup_tens, height_val_tens h', height_val_tens (p := p.sup p') ((GaussianFoundations.Apart _).prod h h'), val_sup, Hom.map_sup,
    sup_eq_right.2 s, add_sub_add_right_eq_sub, ← mul_sub, mul_eq_zero, rk_eq_zero, or_iff_right n']

theorem val_sheaf_tens {X : L.Sub ι} (b : Bdl X) (h : Indep X q.X) : (tens ⟨ι, fun _ => 0, X, 1, fun _ => le_rfl, b⟩ q).val = (sheaf X).tens q.val := by
  have Z : q.X.right ι ⊓ (X.left κ).comap (q.f.right ι) = X.tens q.X ⊔ (⊤ : L.Sub ι).tens q.K := by
    have l : q.X.right ι ≤ ((q.X.map q.f).right ι).comap (q.f.right ι) := map_le_iff.1 (right_map ..).ge
    rw [top_tens, right_inf, right_comap, right_bot, inf_comm _ (ker _), ← sup_inf_assoc_of_le _ (show X.tens q.X ≤ _ from inf_le_right),
      ← comap_map, ← tens_map h, Lin.Sub.tens, comap_inf]; order
  let r : Pres L (ι × κ) := ⟨ι × q.κ, fun k => q.V k.2, q.X.right ι ⊓ (X.left κ).comap (q.f.right ι), q.f.right ι, fun _ => q.nonneg _,
    Bdl.inf (Bdl.right q.bdl) (by in_class)⟩
  have e : r.val = (sheaf X).tens q.val := by
    simp only [val, r]
    rw [sheaf_inf (Bdl.right q.bdl) (by in_class), sheaf_comap _ (Bdl.left b), inf_right_comm, map_inf_comap, Lin.Sub.tens, right_map, right_inf,
      sheaf_left b, sheaf_right q.bdl, inf_comm]
    congr 3; ext; simp
  have k : r.K = (⊤ : L.Sub ι).tens q.K := by
    rw [top_tens, right_inf, right_comap, right_bot]
    exact (inf_assoc ..).trans (congrArg _ (inf_eq_right.2 (comap_mono _ bot_le)))
  refine eq_of_le ?_ (by rw [sat_val_tens h]; simp [Lin.Sub.tens, b]) ?_
  · rw [← e]; simp only [val, r, zero_add, show (1 : Mat ι ι).tens q.f = q.f.right ι by ext; simp]
    exact map_mono _ (inf_le_inf_right _ (sheaf_mono r.bdl (le_sup_left.trans Z.ge)))
  have ⟨S, o, o'⟩ := h
  have oK : On Sᶜ q.K := (On _).inf o' (by in_class)
  have d {Y} := World.deg_tens (Y := Y) (fun _ => 0) (fun k => -q.V k) o
  have := (World.slopes_tens (fun _ => 0) (fun k => -q.V k) o (On _).top oK o' b Bdl.top q.bundle_presentation_subspace q.bdl le_top inf_le_left).1
  rw [d o' b q.bdl, d oK b q.bundle_presentation_subspace, ← Z, ← rk_exact q.f q.X] at this
  simp only [zero_add, show deg (fun _ => 0) X = -ht X by simp [deg, Degrees.vol_zero]] at this
  rw [height_val_tens h, ← e, r.height_val, k, q.height_val, q.sat_val]
  simp only [r, this]; simp [val, b]; linarith

end Pres

namespace Build
variable [Moves L] {F F' : L.Sheaf ι} {G : L.Sheaf κ} {H : L.Sheaf μ} {p : Pres L ι} {q : Pres L κ} {S : Set Site}

theorem exists_pres_indep {X : L.Sub κ} (b : Bdl X) (h : Apart F (sheaf X)) : ∃ p : Pres L ι, p.val = F ∧ Indep p.X X :=
  h.exists_pres_left.imp fun p => .imp_right (apart_sheaf_iff p.bdl b).1

omit [Moves L] in
theorem indep_prod {X : L.Sub ι} {Y : L.Sub κ} {Z : L.Sub μ} (h : Indep X (Y.prod Z)) : Indep X Y ∧ Indep X Z :=
  ⟨map_fst_prod Y Z ▸ Indep.symm ((GaussianFoundations.Apart X).map h.symm), map_snd_prod Y Z ▸ Indep.symm ((GaussianFoundations.Apart X).map h.symm)⟩

theorem apart_prod (h : Apart H (F.prod G)) : Apart F H ∧ Apart G H :=
  ⟨map_fst_prod F G ▸ (ApartFrom H).map h.symm, map_snd_prod F G ▸ (ApartFrom H).map h.symm⟩

theorem exists_pres_two (h : Apart F H) (h' : Apart G H) :
    ∃ (p : Pres L ι) (q : Pres L κ) (r : Pres L μ), p.val = F ∧ q.val = G ∧ r.val = H ∧ Indep p.X r.X ∧ Indep q.X r.X := by
  obtain ⟨r, e, a⟩ := Apart.exists_pres_left (F := H) (G := F.prod G) (by apart)
  obtain ⟨p, e', i⟩ := exists_pres_indep r.bdl (apart_prod a).1
  obtain ⟨q, e'', j⟩ := exists_pres_indep r.bdl (apart_prod a).2
  exact ⟨p, q, r, e', e'', e, i, j⟩

open Classical in
/-- Construction for tensor used in `Sheaf.Build.mul_le`, `Sheaf.Build.mul_val`. -/
def mul (F : L.Sheaf ι) (G : L.Sheaf κ) : L.Sheaf (ι × κ) :=
  if h : Apart F G then (h.exists_pres.choose.tens h.exists_pres.choose_spec.choose).val else ⊥

theorem mul_of_not (h : ¬Apart F G) : mul F G = ⊥ := by simp [mul, h]

theorem mul_val (i : Indep p.X q.X) : mul p.val q.val = (p.tens q).val := by
  have left {ι κ : Type} [Finite ι] [Finite κ] {p p' : Pres L ι} {q : Pres L κ} (i : Indep p.X q.X) (i' : Indep p'.X q.X) (e : p.val = p'.val) :=
    ((Pres.val_tens_le i i').2 (.inl e.le)).antisymm ((Pres.val_tens_le i' i).2 (.inl e.ge))
  suffices ∀ (p' : Pres L ι) (q' : Pres L κ), p'.val = p.val ∧ q'.val = q.val ∧ Indep p'.X q'.X → (p'.tens q').val = (p.tens q).val from
    (dite_eq_left (Pres.apart i)).trans (this _ _ (Pres.apart i).exists_pres.choose_spec.choose_spec)
  rintro p' q' ⟨e, e', i'⟩
  have a := (apart_sheaf i).val_left
  have a' := e ▸ (apart_sheaf i').val_left
  obtain ⟨r, er, j⟩ := exists_pres_indep (F := p.val) (Bdl.prod q.bdl q'.bdl) (by rw [sheaf_prod q.bdl q'.bdl]; apart)
  obtain ⟨j, j'⟩ := indep_prod j
  rw [left i' j' (e.trans er.symm), r.val_tens_comm, left j'.symm j.symm e', ← r.val_tens_comm, left j i er]

theorem mul_swap (F : L.Sheaf ι) (G : L.Sheaf κ) : mul F G = (mul G F).reindex (.prodComm κ ι) := by
  by_cases h : Apart F G
  · obtain ⟨p, q, rfl, rfl, i⟩ := h.exists_pres; rw [mul_val i, mul_val i.symm, p.val_tens_comm]
  · rw [mul_of_not h, mul_of_not (mt .symm h), reindex_bot]

theorem move_mul_eq (g) (F : L.Sheaf ι) (G : L.Sheaf κ) : move g (mul F G) = mul (move g F) (move g G) := by
  by_cases h : Apart F G
  · obtain ⟨p, q, rfl, rfl, i⟩ := h.exists_pres
    rw [mul_val i, ← p.val_copy, ← q.val_copy, mul_val (i.perm g)]; simp [Pres.val]
  · simp [mul_of_not, h]

theorem mul_le (h : Apart F G) (h' : Apart F' G) : mul F G ≤ mul F' G ↔ F ≤ F' ∨ G = ⊥ := by
  obtain ⟨p, p', q, rfl, rfl, rfl, i, i'⟩ := exists_pres_two h h'
  rw [mul_val i, mul_val i', Pres.val_tens_le i i']

theorem sat_mul (h : Apart F G) : sat (mul F G) = (sat F).tens (sat G) := by
  obtain ⟨p, q, rfl, rfl, i⟩ := h.exists_pres; rw [mul_val i, Pres.sat_val_tens i]

theorem of_ne_bot (n : mul F G ≠ ⊥) : Apart F G ∧ F ≠ ⊥ ∧ G ≠ ⊥ := by
  have h : Apart F G := not_imp_comm.1 mul_of_not n
  refine ⟨h, ?_, ?_⟩ <;> rintro rfl <;> exact n (sat_eq_bot.1 (by simp [-sat_eq_bot, sat_mul h]))

theorem apart_of_mul (n : mul F G ≠ ⊥) (a : Apart (mul F G) H) : Apart F H := by
  obtain ⟨h, -, nG⟩ := of_ne_bot n
  obtain ⟨A, B, -, cB, d, oF, oG⟩ := h.exists_countable
  obtain ⟨C, D, cC, -, d', o, oH⟩ := a.exists_countable
  have : Lies (B ∪ C) F := (lies_iff (cB.union cC)).2 fun g hg => by
    have fix := Lies.fixed oG fun s m => hg s (.inl m)
    have e := Lies.fixed o fun s m => hg s (.inr m)
    have h' := fix ▸ h.move g
    rw [move_mul_eq, fix] at e
    simpa only [le_antisymm_iff (a := mul ..), mul_le, h, h', nG, or_false, ← le_antisymm_iff (b := F)] using e
  exact Lies.apart (Lies.inter oF this) oH (by rw [Set.inter_union_distrib_left, d.inter_eq]; exact d'.mono_left (by simp))

theorem apart_three (n : mul (mul F G) H ≠ ⊥) : Apart F G ∧ Apart F H ∧ Apart G H := by
  obtain ⟨a, n, -⟩ := of_ne_bot n
  refine ⟨(of_ne_bot n).1, apart_of_mul n a, apart_of_mul (G := F) (fun e => n (by simp [mul_swap F, e])) ?_⟩
  rw [mul_swap]; apart

theorem mul_mul (F : L.Sheaf ι) (G : L.Sheaf κ) (H : L.Sheaf μ) : mul F (mul G H) = (mul (mul F G) H).reindex (.prodAssoc ι κ μ) := by
  by_cases h : Apart F G ∧ Apart F H ∧ Apart G H
  swap
  · rw [not_imp_comm.1 apart_three h, mul_swap, not_imp_comm.1 apart_three fun k => h ⟨k.2.1.symm, k.2.2.symm, k.1⟩]; simp
  obtain ⟨a, b, c⟩ := h
  obtain ⟨r, rfl, d⟩ := Apart.exists_pres_left (F := H) (G := F.prod G) (by apart)
  obtain ⟨b, c⟩ := apart_prod d
  obtain ⟨q, rfl, d'⟩ := Apart.exists_pres_left (F := G) (G := F.prod (sheaf r.X)) (by apart)
  obtain ⟨a, c⟩ := apart_prod d'
  rw [apart_sheaf_iff r.bdl q.bdl, indep_comm] at c
  obtain ⟨p, rfl, i⟩ := exists_pres_indep (F := F) (Bdl.prod q.bdl r.bdl) (by rw [sheaf_prod q.bdl r.bdl]; apart)
  obtain ⟨i, j⟩ := indep_prod i
  rw [mul_val i, mul_val c, mul_val (by dsimp only; indep), mul_val (by dsimp only; indep), Pres.val_tens_assoc]

variable (L) in
/-- Construction for tensor in terms of `Lin`, `World`. -/
@[reducible] def sheaves : Sheaves L where
  product := mul
  product_of_not_apart := mul_of_not
  product_comm := mul_swap
  product_assoc := mul_mul
  move_product := move_mul_eq
  sat_product := sat_mul
  height_product h := by obtain ⟨p, q, rfl, rfl, i⟩ := h.exists_pres; rw [mul_val i, Pres.height_val_tens i]
  product_mono_left {_ _ _ _ F _ G} h' l := by
    by_cases h : Apart F G
    exacts [(mul_le h h').2 (.inl l), (mul_of_not h).trans_le bot_le]
  map_product f _ _ h := by
    obtain ⟨p, q, rfl, rfl, i⟩ := h.exists_pres; rw [mul_val i, ← p.val_map, mul_val (p := p.map f) i, p.val_map_tens]
  sheaf_product {ι _ _ _ X G} h := by
    by_cases b : Bdl X
    · obtain ⟨q, rfl, i⟩ := exists_pres_indep b h.symm
      rw [← Pres.val_sheaf_tens b i.symm, ← mul_val i.symm]; simp [Pres.val]
    · rw [sheaf_of_not_isBundle b, bot_tens]; exact by_contra fun n => (of_ne_bot n).2.1 rfl
  ideal_product {V V'} n n' := by
    have := mul_val (ι := Unit) (κ := Unit) (p := ⟨Unit, fun _ => V, ⊤, 1, fun _ => n, Bdl.top⟩) (q := ⟨Unit, fun _ => V', ⊤, 1, fun _ => n', Bdl.top⟩) .top_left
    simpa [Pres.val, show (1 : Mat Unit Unit).tens (1 : Mat Unit Unit) = 1 by ext; simp] using this

end Build
end GaussianFoundations.Sheaf
