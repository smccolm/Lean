-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Lattice.CutFunction
import GaussianModel.Foundations.Sites.Packing

noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {Ψ : L.Sheaf (ι ⊕ κ)} {Φ : L.Sheaf (ι ⊕ Unit)}
  {Q I : L.Sheaf Unit} {F G : L.Sheaf ι}

theorem rk_sat_map_eq {f : Mat ι κ} (h : ∀ x ∈ F, f.app x = 0 → x = 0) : rk (sat (F.map f)) = rk (sat F) := by
  have e : sat F ⊓ ker f = ⊥ := by simpa using congrArg (sat ·) (le_bot_iff.1 fun x k => h x k.1 k.2 : F ⊓ ker f = ⊥)
  simpa [e] using rk_exact f (sat F)

theorem apart_pack {H : L.Sheaf μ} (h : Sheaf.Apart H Ψ) (k : Sheaf.Apart H F) : Sheaf.Apart H (pack Ψ F) := .symm ((ApartFrom H).pack h.symm k.symm)

/-- Structure for packing with fields `height_eq`, `apart`. See `Places.exists_packer`. -/
structure IsConstantBasePacking (Ψ : L.Sheaf (ι ⊕ κ)) (Q : L.Sheaf Unit) : Prop extends Packs Ψ Q where
  height_eq : height Q = 0
  apart {μ : Type} [Finite μ] {F : L.Sheaf μ} : Sheaf.Apart F Ψ → Sheaf.Apart Q F

namespace IsConstantBasePacking
variable (h : IsConstantBasePacking Ψ Q)
include h

theorem smul_eq (a : Sheaf.Apart Q F) : Q • F = F ⊓ Q.pow ι := by
  rw [← sheaf_sat_of_height h.height_eq.le] at a ⊢; exact sheaf_smul a

theorem graph (a : Sheaf.Apart F Ψ) : (Ψ ⊓ F.comap .fst).map .fst = Q • F := by rw [map_inf_comap, h.map_fst, h.smul_eq (h.apart a), inf_comm]

theorem eq_map (a : Sheaf.Apart F Ψ) {K : L.Sheaf μ} {f : Mat μ ι} {g : Mat μ κ} (m : ∀ z ∈ K, Sum.elim (f.app z) (g.app z) ∈ Ψ)
    (e : K.map f = Q • F) : pack Ψ F = K.map g := by
  rw [← h.pack_inf_base, ← h.smul_eq (h.apart a), ← e]
  exact h.pack_eq fun x y k => exists_congr fun z => and_congr_right fun hz => h.eq_iff (m z hz) k

theorem eq_snd (a : Sheaf.Apart F Ψ) {K} (l : K ≤ Ψ) (e : K.map .fst = Q • F) : pack Ψ F = K.map .snd :=
  h.eq_map a (fun z k => by convert l k; ext (_ | _) <;> simp) e

theorem height_rk (a : Sheaf.Apart F Ψ) : height (pack Ψ F) = rk (sat Q) * height F ∧ rk (sat (pack Ψ F)) = rk (sat Q) * rk (sat F) := by
  have z x (k : x ∈ Ψ) : Mat.fst.app x = 0 ↔ Mat.snd.app x = 0 := h.zero_iff (by convert k; ext (_ | _) <;> simp)
  have i x (k : x ∈ Ψ ⊓ F.comap .fst) (e : Mat.fst.app x = 0) : x = 0 := by simpa [funext_iff] using And.intro e ((z x k.1).1 e)
  have j x (k : x ∈ Ψ ⊓ F.comap .fst) e := i x k ((z x k.1).2 e)
  rw [pack, height_map_eq j, ← height_map_eq i, rk_sat_map_eq j, ← rk_sat_map_eq i, h.graph a, height_smul (h.apart a), rk_smul (h.apart a), h.height_eq]
  simp

theorem sup (a : Sheaf.Apart F Ψ) (b : Sheaf.Apart G Ψ) : pack Ψ (F ⊔ G) = pack Ψ F ⊔ pack Ψ G :=
  (h.eq_snd (a.sup_left b) (K := Ψ ⊓ F.comap .fst ⊔ Ψ ⊓ G.comap .fst) (by simp)
    (by rw [Lin.Sub.map_sup, h.graph a, h.graph b, (h.apart a).smul_sup (h.apart b)])).trans (Lin.Sub.map_sup ..)

theorem smul (a : Sheaf.Apart F Ψ) (b : Sheaf.Apart I Ψ) (c : Sheaf.Apart I F) : pack Ψ (I • F) = I • pack Ψ F :=
  have d := b.inf_right (apart_comap .fst c)
  (h.eq_snd (b.smul_left a) (K := I • (Ψ ⊓ F.comap .fst)) ((smul_le_self ..).trans inf_le_left)
    (by rw [← smul_map _ d, h.graph a, smul_comm])).trans (smul_map _ d).symm

theorem cut (a : Sheaf.Apart F Ψ) (b : Sheaf.Apart G Ψ) (z : Lat L) : cut (pack Ψ F) (pack Ψ G) z = rk (sat Q) * cut F G z := by
  fresh z Y X k (((pack Ψ F).prod (pack Ψ G)).prod (Ψ.prod (F.prod G)))
  simp (disch := off_sites) only [k.cut, len, ← h.smul, ← h.sup, h.height_rk]; ring

end IsConstantBasePacking

theorem exists_packer (ι κ : Type) [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ] (H : L.Sheaf μ) : ∃ (Φ : L.Sheaf (ι ⊕ Unit)) (Q : L.Sheaf Unit),
    IsConstantBasePacking Φ Q ∧ IsConstantBasePacking (packAlong κ Φ) Q ∧ rk (sat Q) = (Nat.card ι : ℝ)⁻¹ ∧ Sheaf.Apart H Φ := by
  obtain ⟨S, c, l⟩ := exists_lies H
  obtain ⟨Φ, p, b, z, o⟩ := exists_fresh_packing L ι c
  have n : Neutral Φ := ⟨b, z⟩
  have q : IsPacking (sheaf Φ) := ⟨⟨sheaf (packBase Φ), by rw [← sheaf_map _ n, p.packs.map_fst, sheaf_pow (Bdl.packBase b)]⟩,
    by rw [← sheaf_map _ n, p.target, sheaf_top], by rw [← sheaf_ker, ← sheaf_inf b (by in_class), p.functional, sheaf_bot],
    by rw [← sheaf_ker, ← sheaf_inf b (by in_class), p.injective, sheaf_bot]⟩
  have z : height (packBase (sheaf Φ)) = 0 := le_antisymm ((height_comap_le ..).trans ((height_map_le ..).trans (height_neutral n).le)) (by simp)
  refine ⟨_, _, ⟨q.packs, z, fun a => (ApartFrom _).packBase a.symm⟩, ⟨q.along κ, z, fun a => ?_⟩, by simpa [b] using p.rk_base,
    Lies.apart_compl l (lies_sheaf o)⟩
  convert Sheaf.Apart.of_mem ((ApartFrom _).packBase a.symm.mem) using 1
  rw [packBase.eq_1 (packAlong ..), (q.along κ).map_fst]; ext; simp

theorem apart_along {H : L.Sheaf μ} (h : Sheaf.Apart H Φ) : Sheaf.Apart H (packAlong κ Φ) := .symm ((ApartFrom H).packAlong h.symm)

theorem IsConstantBasePacking.product (h : IsConstantBasePacking Φ Q) (k : IsConstantBasePacking (packAlong κ Φ) Q) {G : L.Sheaf κ} (a : Sheaf.Apart F Φ) (b : Sheaf.Apart G Φ)
    (c : Sheaf.Apart G F) : pack (packAlong κ Φ) (G ⊠ F) = pack Φ F • G := by
  have d := b.inf_right (apart_comap .fst c)
  conv_rhs => rw [smul_eq_reindex, pack, product_map _ d, reindex_eq_map, map_map]
  refine k.eq_map (apart_along (b.product_left a)) (f := Mat.fst.right κ) (fun z m => mem_packAlong.2 fun i => ?_)
    (by rw [← product_map _ d, h.graph a, product_smul])
  convert (mem_inf.1 (mem_right.1 (product_le_right _ _ m) i)).1 with (_ | _) <;> simp

theorem exists_lat (l : F ≤ G) (s : sat G ≤ sat F) :
    ∃ x : Lat L, height F - height G = rk (sat G) * x.col ∧ ∀ z, cut F G z = rk (sat G) * (x ⊓ z).col := by
  obtain rfl | n := eq_or_ne G ⊥
  · obtain rfl := le_bot_iff.1 l; exact ⟨0, by simp⟩
  have p : 0 < rk (sat G) := (rk_nonneg _).lt_of_ne' (by simpa)
  have q := p.trans_le (rk_le_card _)
  have : Nonempty ι := (Nat.card_pos_iff.1 (mod_cast q)).1
  obtain ⟨Φ, Q, h, -, r, a⟩ := exists_packer ι Unit (F.prod G)
  obtain ⟨a, b⟩ := prod_apart.1 a
  have k : IsLat (pack Φ F) (pack Φ G) := ⟨pack_mono l, by simp [(sat.mono l).antisymm s], by rw [(h.height_rk b).2, r]; positivity⟩
  refine ⟨lat (pack Φ F) (pack Φ G), ?_, fun z => ?_⟩ <;> simp only [k.col, k.col_inf, h.height_rk a, h.height_rk b, h.cut a b, r] <;> field_simp

end GaussianFoundations.Places
