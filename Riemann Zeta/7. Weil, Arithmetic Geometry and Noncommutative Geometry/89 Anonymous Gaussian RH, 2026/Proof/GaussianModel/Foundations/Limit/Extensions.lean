-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.OptimalRepresentatives
import GaussianModel.Foundations.Limit.TiltedDegreeBounds
import GaussianModel.Foundations.Sites.Supports
import GaussianModel.Foundations.Slopes.SubquotientSlopes

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Limit
variable {L L' L'' : Lin} [Sited L] [Degrees L] [Sited L'] [Degrees L'] [Sited L''] [Degrees L''] {ι κ : Type} [Finite ι] [Finite κ]
  {X Y Y' : L.Sub ι}

namespace Ext
variable (φ : Ext L L') {U V : L.Div}

variable (L) in
/-- Construction for extensions used in `Ext.id_div`, `Ext.id_apply`. -/
protected def id : Ext L L := ⟨.id L, .rfl, fun _ => rfl, .id, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Construction for extensions used in `Ext.comp_div`, `Ext.comp_apply`. -/
def comp (ψ : Ext L' L'') (φ : Ext L L') : Ext L L'' where
  toEmb := ψ.toEmb.comp φ.toEmb
  bdl_iff := ψ.bdl_iff.trans φ.bdl_iff
  ht_eq h := (ψ.ht_eq (φ.bdl_iff.2 h)).trans (φ.ht_eq h)
  div := ψ.div ∘ₗ φ.div
  div_sup := by simp [div_sup]
  divisorDegree_div := by simp [divisorDegree_div]
  vol_eq := by simp [vol_eq]
  map_perm := by simp [map_perm]

@[simp] theorem id_apply : Ext.id L X = X := rfl
@[simp] theorem id_div : (Ext.id L).div V = V := rfl
@[simp] theorem comp_apply (ψ : Ext L' L'') : ψ.comp φ X = ψ (φ X) := rfl
@[simp] theorem comp_div (ψ : Ext L' L'') : (ψ.comp φ).div V = ψ.div (φ.div V) := rfl

@[simp] theorem neutral_iff : Neutral (φ X) ↔ Neutral X := by simp +contextual [GaussianFoundations.neutral_iff, bdl_iff, ht_eq]
@[simp] theorem on_iff {S : Set Site} : On S (φ X) ↔ On S X := by simp [On, ← map_perm]
theorem div_inf (U V : L.Div) : φ.div (U ⊓ V) = φ.div U ⊓ φ.div V := by rw [← neg_inj, ← map_neg, neg_inf, neg_inf, div_sup, map_neg, map_neg]
theorem div_mono (h : U ≤ V) : φ.div U ≤ φ.div V := by rw [← sup_eq_right, ← div_sup, sup_eq_right.2 h]
protected theorem div_nonneg (h : 0 ≤ V) : 0 ≤ φ.div V := by simpa using φ.div_mono h
theorem deg_eq (D : ι → L.Div) (h : Bdl X) : deg (fun i => φ.div (D i)) (φ X) = deg D X := by simp [deg, vol_eq, φ.ht_eq h]

theorem lenAt_eq (V : L.Div) (f : Mat ι κ) (X : L.Sub ι) : lenAt (φ.div V) f (φ X) = lenAt V f X := by
  rw [lenAt, lenAt, ← φ.vol_eq, φ.map_map]; congr 2; ext1 (_ | _) <;> simp

theorem distAt_eq (V : L.Div) (X Y : L.Sub ι) : distAt (φ.div V) (φ X) (φ Y) = distAt V X Y := by
  simp [distAt, ← φ.lenAt_eq, divisorDegree_div]

variable {φ} {ψ : Ext L' L''}

theorem Keeps.comp (k : ψ.Keeps) (h : φ.Keeps) : (ψ.comp φ).Keeps := fun _ _ _ _ _ _ _ _ p b => k p (h p b)

theorem Natural.comp (k : ψ.Natural) (h : φ.Natural) : (ψ.comp φ).Natural := fun K _ θ c =>
  let ⟨K, _, χ, θ, p, s, c, e⟩ := h K θ c
  let ⟨K, _, χ', θ, p', s', c, e'⟩ := k K θ c
  ⟨K, _, χ'.comp χ, θ, p'.comp p, fun h => s' (s h), c, by simp [e, e']⟩

theorem Keeps.conservative [Complete L] (k : φ.Keeps) (n : φ.Natural) : φ.Conservative where
  keeps := k
  natural := n
  slopes b' b l h X x l' l'' := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨a, p, h⟩ := exists_bound b' b l h e
    simpa [excess_eq_zero₂.2 l', excess_eq_zero₂.2 l''] using k p h X x
  hull {ι _ R a m} p h X x := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨t, q, h⟩ := exists_bound_neutral p h e
    have := @k ι _ 0 (1 / t) (a / t) ((m + ε) / t) ⊥ R (by positivity) (fun X x => by
      rw [deg_zero, excess_eq_zero₂.2 bot_le]; field_simp; linarith [h X x]) X x.1
    simp [excess_eq_zero₂.2 bot_le, x.2] at this; field_simp at this; linarith

theorem Conservative.comp (k : ψ.Conservative) (h : φ.Conservative) : (ψ.comp φ).Conservative :=
  ⟨fun b' b l s => k.slopes (φ.bdl_iff.2 b') (φ.bdl_iff.2 b) (φ.mono l) (h.slopes b' b l s), fun p s => k.hull p (h.hull p s),
    k.keeps.comp h.keeps, k.natural.comp h.natural⟩

variable (φ) in
theorem isSubbundlePair_map (h : IsSubbundlePair Y' Y) : IsSubbundlePair (φ Y') (φ Y) := ⟨φ.bdl_iff.2 h.1, φ.bdl_iff.2 h.2, φ.mono h.3⟩

theorem Conservative.harderNarasimhan_h0_div (k : φ.Conservative) (D : ι → L.Div) (h : IsSubbundlePair Y' Y) (w : ℝ) :
    (hn fun i => φ.div (D i)).h0 (φ Y') (φ Y) w = (hn D).h0 Y' Y w := by
  refine le_antisymm (HarderNarasimhanLattice.h0_le _ (φ.isSubbundlePair_map h) fun X x l l' => ?_) (HarderNarasimhanLattice.h0_le _ h fun X x l l' => ?_)
  · have := k.slopes (D := D) (w := w) (m := (hn D).h0 Y' Y w + deg D Y' + w * rk Y') h.1 h.2 h.3
      (fun X x l l' => by linarith [(hn D).le_h0 h x l l' w]) X x l l'
    rw [φ.deg_eq D h.1, φ.rk_eq]; linarith
  · simpa [φ.deg_eq D h.1, φ.deg_eq D x] using (hn fun i => φ.div (D i)).le_h0 (φ.isSubbundlePair_map h) (φ.bdl_iff.2 x) (φ.mono l) (φ.mono l') w

theorem Conservative.h0_eq (k : φ.Conservative) (h : IsSubbundlePair Y' Y) (w : ℝ) : h0 (φ Y') (φ Y) w = h0 Y' Y w := by
  simpa only [h0, HarderNarasimhanLattice.h0, Pi.zero_def, map_zero] using k.harderNarasimhan_h0_div 0 h w

theorem Conservative.slopesLe_iff (k : φ.Conservative) (h : IsSubbundlePair Y' Y) {a : ℝ} : SlopesLe 0 (φ Y') (φ Y) a ↔ SlopesLe 0 Y' Y a := by
  rw [← hn_le, ← hn_le, HarderNarasimhanLattice.le_iff _ h, HarderNarasimhanLattice.le_iff _ (φ.isSubbundlePair_map h), hn_zero_h0_eq_h0, hn_zero_h0_eq_h0, k.h0_eq h]

end Ext

theorem EquivariantLimit.exists_ext {I : Type} {𝒰 : Ultrafilter I} (Λ : EquivariantLimit 𝒰 (fun _ => L) (fun _ => 1) L') [Λ.Diagonal] :
    ∃ φ : Ext L L', φ.Keeps ∧ (∀ n V, Λ.term n (φ.div V) = V) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ.To (fun _ => X) (φ X) := by
  have ex (ι : Type) [Finite ι] (X : L.Sub ι) : ∃ Y, Λ.To (fun _ => X) Y := by
    obtain ⟨S, s, o⟩ := exists_on X
    refine Λ.exists_lim_of_on s (fun _ => o) fun ε e => ?_
    obtain ⟨Z, b, d⟩ := (Degrees.dense (L := L)).exists_dist_lt X e
    exact ⟨_, .of_forall fun _ => ⟨Z, b, dist_comm X Z ▸ d.le, le_rfl⟩⟩
  choose φ t using ex
  choose d e using fun V => Λ.exists_div (fun _ => V) (.of_forall fun _ => le_rfl)
  have key {ι : Type} [Finite ι] {X : L.Sub ι} {C} : Bdl (φ _ X) ∧ ht (φ _ X) ≤ C ↔ Bdl X ∧ ht X ≤ C :=
    ⟨fun h => bdl_and_height_le_of_approximation (by simpa using (Λ.ht_le_iff (t _ X)).1 h), fun h => (t _ X).ht_le (by simp [h])⟩
  let ψ : Ext L L' :=
    { toHom := .mk' (φ _) (fun X Y => (t ..).unique ((t _ X).inf (t _ Y))) (fun f X => (t ..).unique ((t _ X).map f))
        fun f X => (t ..).unique ((t _ X).comap f)
      rk_eq X := tendsto_nhds_unique (t _ X).tendsto_rk tendsto_const_nhds
      bdl_iff := ⟨fun h => (key.1 ⟨h, le_rfl⟩).1, fun h => (key.2 ⟨h, le_rfl⟩).1⟩
      ht_eq h := have k := key.2 ⟨h, le_rfl⟩; k.2.antisymm (key.1 ⟨k.1, le_rfl⟩).2
      div := ⟨⟨d, fun _ _ => Λ.div_ext (by simp [e])⟩, fun _ _ => Λ.div_ext (by simp [e])⟩
      div_sup _ _ := Λ.div_ext (by simp [e])
      divisorDegree_div V := tendsto_nhds_unique (Λ.tendsto_divisorDegree _) (by simp [e])
      vol_eq D X := tendsto_nhds_unique ((t _ X).tendsto_vol _) (by simp [e])
      map_perm g X := (t ..).unique (Λ.to_perm g (t _ X)) }
  refine ⟨ψ, fun ι _ D w a m R' R _ h Y b => ?_, fun n V => e V n, t _⟩
  obtain ⟨X, x⟩ := Λ.exists_best b
  exact le_of_tendsto_of_tendsto' ((x.tendsto_deg fun i => d (D i)).add (x.lim.tendsto_rk.const_mul w))
    ((((x.lim.tendsto_excess₂ (t _ R)).add ((t _ R').tendsto_excess₂ x.lim)).const_mul a).const_add m) fun n => by simpa [e] using h _ (x.bdl n)

end GaussianFoundations
