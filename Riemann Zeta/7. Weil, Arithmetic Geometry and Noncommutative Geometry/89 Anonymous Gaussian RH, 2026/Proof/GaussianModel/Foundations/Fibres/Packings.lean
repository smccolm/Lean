import GaussianModel.Foundations.Fibres.Point
import GaussianModel.Foundations.Sites.Packing
import GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations.PPoint
open Lin.Sub
variable {L F : Lin} [Tensor L] [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {C P : Class L} (x : PPoint C P F) {X : L.Sub ι}
  {Φ : L.Sub (ι ⊕ Unit)} {Ψ : L.Sub (ι ⊕ κ)}

theorem isPacking (m : C Φ) (h : IsPacking Φ) : IsPacking (x Φ) where
  source := ⟨x (packBase Φ), by rw [← x.map_map _ m, h.packs.map_fst, x.map_pow (x.le (C.packBase m))]⟩
  target := by rw [← x.map_map _ m, h.target, map_top]
  functional := by rw [ker, ← x.map_bot, ← x.map_comap _ C.bot, ← x.map_inf m (by in_class), h.functional, map_bot]
  injective := by rw [ker, ← x.map_bot, ← x.map_comap _ C.bot, ← x.map_inf m (by in_class), h.injective, map_bot]

theorem map_packAlong (m : C Φ) : x (packAlong κ Φ) = packAlong κ (x Φ) :=
  (x.const.map_inter fun _ => C.comap m).trans (by simp [packAlong, x.map_comap _ m])

theorem map_pack_const (m : C Ψ) (h : C X) : x (pack Ψ X) = pack (x Ψ) (x X) := by
  rw [pack, x.map_map _ (by in_class), x.map_inf m (C.comap h), x.map_comap _ h, pack]

theorem map_pack (m : C Φ) (h : IsPacking Φ) (hX : P X) (i : Indep X Φ) : x (pack Φ X) = pack (x Φ) (x X) := by
  have m' := x.le m
  have p := P.pack m' hX
  have h' := x.isPacking m h
  have r {L : Lin} [Tensor L] {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking Φ) {G} (l : G ≤ Φ) : rk (G.map .snd) = rk G :=
    rk_map_eq fun y hy e => h.injective.le ⟨l hy, e⟩
  have l : x (Φ ⊓ X.comap .fst) ≤ x Φ ⊓ (x X).comap .fst := (x.inf_le m' (P.comap hX)).trans (inf_le_inf_left _ (x.comap_le _ hX))
  have e : (x (Φ ⊓ X.comap .fst)).map .snd = x (pack Φ X) := eq_of_le_of_rk_le (x.map_le _ (by in_class))
    (by rw [r h' (l.trans inf_le_left), x.rk_eq p, x.rk_eq (by in_class), pack, r h inf_le_left])
  exact eq_of_le_of_rk_le (e ▸ map_mono _ l) (by rw [h'.rk_pack (x.indep hX m' i), x.rk_eq p, h.rk_pack i, x.rk_eq hX])

theorem map_sorted {X : ℕ → L.Sub ι} (h : ∀ i, C (X i)) (j r) : x (sorted X j r) = sorted (fun i => x (X i)) j r :=
  (sorted_rel (X := X) (fun a b => C a ∧ x a = b) (by simp) (by simp) (fun h h' => ⟨C.sup h.1 h'.1, by rw [x.map_sup h.1 h'.1, h.2, h'.2]⟩)
    (fun h h' => ⟨C.inf h.1 h'.1, by rw [x.map_inf h.1 h'.1, h.2, h'.2]⟩) (fun i _ => ⟨h i, rfl⟩) r).2

theorem map_finsetInf {β : Type} {B : β → L.Sub Unit} (h : ∀ i, P (B i)) (I : Pairwise fun i j => Indep (B i) (B j)) (s : Finset β) :
    x (s.inf B) = s.inf fun i => x (B i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    rw [Finset.inf_cons, x.map_inf_of_indep (h i) (by in_class) (Indep.finsetInf fun j m => I (ne_of_mem_of_not_mem m n)).symm, ih,
      Finset.inf_cons]

end GaussianFoundations.PPoint
