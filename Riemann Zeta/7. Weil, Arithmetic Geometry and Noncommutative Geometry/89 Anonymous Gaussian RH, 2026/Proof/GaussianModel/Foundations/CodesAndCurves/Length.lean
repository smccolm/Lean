-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Reduction.Length
import GaussianModel.Foundations.Sheaves.Reduction.Main
import GaussianModel.Foundations.Sheaves.Main

noncomputable section
namespace GaussianFoundations.Probe
open Lin.Sub
variable {L : Lin} [World L] {ι α β : Type} [Finite ι] {V V' : L.Div} {X Y B : L.Sub ι} {s t : ℝ}

instance : IsOrderedModule ℝ L.Div where
  smul_le_smul_of_nonneg_left _ h _ _ l := Lin.Div.le_def.2 fun x => mul_le_mul_of_nonneg_left (Lin.Div.le_def.1 l x) h
  smul_le_smul_of_nonneg_right _ h _ _ l := Lin.Div.le_def.2 fun x => mul_le_mul_of_nonneg_right l (Lin.Div.le_def.1 h x)

/-- `ddeg V * distAt V X Y`, as used in `Probe.lenDist_eq`, `Probe.lenDist_le`. -/
def lenDist (V : L.Div) (X Y : L.Sub ι) : ℝ := ddeg V * distAt V X Y

/-- `ddeg V * dist X Y - lenDist V X Y`, as used in `Probe.loss_le`, `Probe.loss_nonneg`. -/
def loss (V : L.Div) (X Y : L.Sub ι) : ℝ := ddeg V * dist X Y - lenDist V X Y

/-- Conditions for length with fields `nonneg`, `inf`. See `Probe.Separate.comp`. -/
structure Separate (V : α → L.Div) : Prop where
  nonneg (i) : 0 ≤ V i
  inf : Pairwise fun i j => ddeg (V i ⊓ V j) = 0

theorem smul_inf (p : 0 ≤ t) (V V' : L.Div) : t • V ⊓ t • V' = t • (V ⊓ V') := by ext; simp [mul_min_of_nonneg _ _ p]

theorem smul_inf_le (hs : 0 ≤ s) (ht : 0 ≤ t) (h : 0 ≤ V) (h' : 0 ≤ V') : s • V ⊓ t • V' ≤ (s + t) • (V ⊓ V') := by
  rw [← smul_inf (add_nonneg hs ht)]
  exact inf_le_inf (smul_le_smul_of_nonneg_right (by simpa) h) (smul_le_smul_of_nonneg_right (by simpa) h')

theorem smul_inf_smul (hs : 0 ≤ s) (ht : 0 ≤ t) (h : V ⊓ V' = 0) : s • V ⊓ t • V' = 0 :=
  have ⟨a, b⟩ := le_inf_iff.1 h.ge
  ((smul_inf_le hs ht a b).trans (by simp [h])).antisymm (le_inf (smul_nonneg hs a) (smul_nonneg ht b))

theorem sum_inf_sum {s : Finset α} {t : Finset β} {V : α → L.Div} {V' : β → L.Div} (h : ∀ i, 0 ≤ V i) (h' : ∀ j, 0 ≤ V' j)
    (d : ∀ i ∈ s, ∀ j ∈ t, V i ⊓ V' j = 0) : (∑ i ∈ s, V i) ⊓ ∑ j ∈ t, V' j = 0 :=
  Reduction.inf_sum_eq_zero (Finset.sum_nonneg fun i _ => h i) fun j hj => (inf_comm ..).trans <|
    Reduction.inf_sum_eq_zero (h' j) fun i hi => (inf_comm ..).trans (d i hi j hj)

theorem distAt_congr (l : V ≤ V') (e : ddeg V = ddeg V') (X Y : L.Sub ι) : distAt V X Y = distAt V' X Y := by
  have := lenAt_sub_le (.fst + .snd) (X.prod Y) l
  rw [distAt, e, (lenAt_mono _ _ l).antisymm (by simpa [e] using this), distAt]

theorem lenDist_eq (h : 0 ≤ V) (X Y : L.Sub ι) : lenDist V X Y = ddeg V * dist (red V X) (red V Y) := by
  obtain e | e := (divisor_degree_nonneg h).eq_or_lt
  · simp [lenDist, ← e]
  · rw [lenDist, distAt_eq ⟨h, e⟩]

theorem lenDist_comm (h : 0 ≤ V) (X Y : L.Sub ι) : lenDist V X Y = lenDist V Y X := by simp only [lenDist_eq h, dist_comm]
theorem lenDist_nonneg (h : 0 ≤ V) (X Y : L.Sub ι) : 0 ≤ lenDist V X Y := lenDist_eq h X Y ▸ mul_nonneg (divisor_degree_nonneg h) dist_nonneg
theorem lenDist_le (h : 0 ≤ V) (X Y : L.Sub ι) : lenDist V X Y ≤ ddeg V * dist X Y := mul_distAt_le X Y h

theorem lenDist_triangle (h : 0 ≤ V) (X Y B : L.Sub ι) : lenDist V X B ≤ lenDist V X Y + lenDist V Y B := by
  simp only [lenDist_eq h, ← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle ..) (divisor_degree_nonneg h)

theorem lenDist_le_add (h : 0 ≤ V) (X Y B : L.Sub ι) : lenDist V X B ≤ lenDist V X Y + ddeg V * dist Y B := by
  linarith [lenDist_triangle h X Y B, lenDist_le h Y B]

theorem distAt_pi_perm [Fintype α] (h : PosDiv V) (g : α → Equiv.Perm Site) (X Y : α → L.Sub ι) :
    distAt V (pi fun a => perm (g a) (X a)) (pi fun a => perm (g a) (Y a)) = ∑ a, distAt V (X a) (Y a) := by simp [distAt_pi h]

theorem loss_nonneg (h : 0 ≤ V) (X Y : L.Sub ι) : 0 ≤ loss V X Y := sub_nonneg.2 (lenDist_le h X Y)

theorem loss_le (h : 0 ≤ V) (hX : Bdl X) (hY : Bdl Y) : loss V X Y ≤ 2 * (ht X + ht Y) := by
  unfold loss lenDist; linarith [distAt_liouville h hX hY]

theorem abs_dist_sub_le_loss (h : 0 ≤ V) (B Y X : L.Sub ι) :
    ddeg V * |dist B X - dist Y X| ≤ lenDist V B Y + loss V B X + loss V Y X := by
  have := lenDist_triangle h B Y X
  have := lenDist_triangle h Y B X
  have := lenDist_comm h B Y
  have := lenDist_le h B X
  have := lenDist_le h Y X
  unfold loss
  rcases abs_choice (dist B X - dist Y X) with e | e <;> rw [e] <;> linarith

namespace Separate
variable {V V' : α → L.Div}

theorem comp (h : Separate V) {f : β → α} (inj : f.Injective) : Separate fun j => V (f j) := ⟨fun _ => h.nonneg _, h.inf.comp_of_injective inj⟩

theorem mono (h : Separate V) (p : ∀ i, 0 ≤ V' i) (l : ∀ i, V' i ≤ V i) : Separate V' :=
  ⟨p, fun i j e => ((divisor_degree_mono (inf_le_inf (l i) (l j))).trans (h.inf e).le).antisymm (divisor_degree_nonneg (le_inf (p i) (p j)))⟩

theorem smul (h : Separate V) {t : α → ℝ} (p : ∀ i, 0 ≤ t i) : Separate fun i => t i • V i :=
  have q i := smul_nonneg (p i) (h.nonneg i)
  ⟨q, fun i j e => ((divisor_degree_mono (smul_inf_le (p i) (p j) (h.nonneg i) (h.nonneg j))).trans (by simp [h.inf e])).antisymm
    (divisor_degree_nonneg (le_inf (q i) (q j)))⟩

theorem exists_le [Finite α] (h : Separate V) :
    ∃ V' : α → L.Div, Pairwise (fun i j => V' i ⊓ V' j = 0) ∧ ∀ i, 0 ≤ V' i ∧ V' i ≤ V i ∧ ddeg (V' i) = ddeg (V i) := by
  have := Fintype.ofFinite {p : α × α // p.1 ≠ p.2}
  let U (p : {p : α × α // p.1 ≠ p.2}) := V p.1.1 ⊓ V p.1.2
  have u p (_ : p ∈ Finset.univ) : 0 ≤ U p := le_inf (h.nonneg _) (h.nonneg _)
  have null : ddeg (∑ p, U p) = 0 := (map_sum ..).trans (Finset.sum_eq_zero fun p _ => h.inf p.2)
  have l i : (V i - ∑ p, U p) ⊔ 0 ≤ V i := sup_le (sub_le_self _ (Finset.sum_nonneg u)) (h.nonneg i)
  refine ⟨fun i => (V i - ∑ p, U p) ⊔ 0, fun i j e => ?_, fun i => ⟨le_sup_right, l i, (divisor_degree_mono (l i)).antisymm ?_⟩⟩
  · have : V i ⊓ V j ≤ _ := Finset.single_le_sum u (Finset.mem_univ ⟨(i, j), e⟩)
    generalize ∑ p, U p = N at this
    ext x; have := Lin.Div.le_def.1 this x
    simp at this ⊢; grind
  · exact le_trans (by rw [map_sub, null, sub_zero]) (divisor_degree_mono le_sup_left)

theorem exists_disjoint [Finite α] (h : Separate V) : ∃ V' : α → L.Div, Pairwise (fun i j => V' i ⊓ V' j = 0) ∧
    ∀ i, 0 ≤ V' i ∧ ddeg (V' i) = ddeg (V i) ∧ ∀ t ≥ (0 : ℝ), ∀ X Y : L.Sub ι, distAt (t • V' i) X Y = distAt (t • V i) X Y :=
  h.exists_le.imp fun _ h => ⟨h.1, fun i => have ⟨p, l, e⟩ := h.2 i
    ⟨p, e, fun _ t => distAt_congr (smul_le_smul_of_nonneg_left l t) (by simp [e])⟩⟩

theorem sum_loss_le (h : Separate V) (hX : Bdl X) (hY : Bdl Y) (s : Finset α) : ∑ i ∈ s, loss (V i) X Y ≤ 2 * (ht X + ht Y) := by
  obtain ⟨V', d, H⟩ := (h.comp (Subtype.val_injective (p := (· ∈ s)))).exists_le
  have := sum_distAt_liouville (s := .univ) (fun i _ => (H i).1) (d.set_pairwise _) hX hY
  simp only [distAt_congr (H _).2.1 (H _).2.2, (H _).2.2, mul_sub] at this
  rwa [← Finset.sum_coe_sort, mul_add]

theorem summable (h : Separate V) (hX : Bdl X) (hY : Bdl Y) : Summable fun i => loss (V i) X Y :=
  summable_of_sum_le (fun i => loss_nonneg (h.nonneg i) X Y) (h.sum_loss_le hX hY)

end Separate
end GaussianFoundations.Probe
