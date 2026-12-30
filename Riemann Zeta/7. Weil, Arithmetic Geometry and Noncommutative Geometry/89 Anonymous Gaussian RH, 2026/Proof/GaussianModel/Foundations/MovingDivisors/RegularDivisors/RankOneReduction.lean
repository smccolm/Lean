import GaussianModel.Foundations.Places.Basic
import GaussianModel.Foundations.Sites.Packing

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {Φ : L.Sub (ι ⊕ Unit)} {F : L.Sheaf ι}

theorem sheaf_packBase (n : Neutral Φ) : sheaf (packBase Φ) = packBase (sheaf Φ) := by
  rw [packBase, sheaf_comap _ (Bdl.map n.1), sheaf_map _ n]; rfl

namespace IsPacking
variable (h : IsPacking Φ) (n : Neutral Φ)
include h n

protected theorem sheaf : IsPacking (sheaf Φ) where
  source := ⟨_, by rw [← sheaf_map _ n, h.packs.map_fst, sheaf_pow (Bdl.packBase n.1)]⟩
  target := by rw [← sheaf_map _ n, h.target, sheaf_top]
  functional := by rw [← sheaf_ker, ← sheaf_inf n.1 (by in_class), h.functional, sheaf_bot]
  injective := by rw [← sheaf_ker, ← sheaf_inf n.1 (by in_class), h.injective, sheaf_bot]

variable (s : Sheaf.Apart F (sheaf Φ))
include s

omit h in
private theorem apart_base : Sheaf.Apart (sheaf (packBase Φ)) F := by
  rw [sheaf_packBase n]; exact (ApartFrom F).packBase s.symm

private theorem graph : (sheaf Φ ⊓ F.comap .fst).map .fst = sheaf (packBase Φ) • F := by
  rw [map_inf_comap, sheaf_smul (apart_base n s), (h.sheaf n).packs.map_fst, sheaf_packBase n, inf_comm]

theorem rk_sat_pack : rk (sat (pack (sheaf Φ) F)) = rk (sat F) / Nat.card ι := by
  rw [Hom.map_pack, sat_sheaf n.1, h.rk_pack (by simpa [n.1] using s.indep)]

theorem corank_pack_sheaf : sheafCorank (pack (sheaf Φ) F) = sheafCorank F / Nat.card ι := by
  have := h.nonempty
  have : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  rw [sheafCorank_unit, h.rk_sat_pack n s, sheafCorank]; field_simp

theorem height_pack : height (pack (sheaf Φ) F) = height F / Nat.card ι := by
  have e := congrArg height (graph h n s)
  rw [height_map_eq fun x m e => (h.sheaf n).functional.le ⟨(mem_inf.1 m).1, e⟩, height_smul (apart_base n s), height_neutral (Neutral.packBase n),
    sat_sheaf (Bdl.packBase n.1), h.rk_base] at e
  rw [pack, height_map_eq fun x m e => (h.sheaf n).injective.le ⟨(mem_inf.1 m).1, e⟩, e]; ring

variable [Places L]

theorem tail_pack (v a) : tail (pack (sheaf Φ) F) v a = tail F v a / Nat.card ι := by
  have e := tail_map_of_neutral (F := sheaf Φ ⊓ F.comap .fst) .snd n inf_le_left ((h.sheaf n).injective.trans_le bot_le) v a
  rw [← tail_map_of_neutral .fst n inf_le_left ((h.sheaf n).functional.trans_le bot_le), graph h n s, ← pack, h.corank_pack_sheaf n s] at e
  have t := tail_sheaf_smul (Bdl.packBase n.1) (apart_base n s) v a
  simp only [sheafCorank, rk_smul (apart_base n s), sat_sheaf (Bdl.packBase n.1), h.rk_base] at e t
  linear_combination e - t

theorem quantile_pack (t : ℝ) : quantile (pack (sheaf Φ) F) (t / Nat.card ι) = quantile F t := by
  have := h.nonempty
  have p : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  ext v; simp only [quantile, h.tail_pack n s, div_le_div_iff_of_pos_right p]

theorem lenMod_pack (J) : lenMod J (pack (sheaf Φ) F) = lenMod J F / Nat.card ι := by
  have := h.nonempty
  have p : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  simp only [lenMod, lenTo, h.tail_pack n s, ← integral_div, sub_div, div_self p.ne', Nat.card_unique, Nat.cast_one]

theorem hiddenPart_pack_sheaf : hid (pack (sheaf Φ) F) = hid F / Nat.card ι := by
  simp only [hid, locLen, h.tail_pack n s, h.corank_pack_sheaf n s, h.height_pack n s, ← sub_div, integral_div]

end IsPacking
end GaussianFoundations
