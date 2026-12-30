-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.DirectLimit

noncomputable section
namespace GaussianFoundations.Limit.Constant
open Filter Topology Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {F G : Finset Site} {E : Constant L}
  {Y Y' Z : E.Direct.Sub ι} {D : ι → L.Div} {w a m C : ℝ}

private theorem exists_value (Y : E.Direct.Sub ι) (p : L.Sub ι → Prop) (f : Finset Site → L.Sub ι → ℝ)
    (e : ∀ {F G X}, F ⊆ G → On (dom F) X → p X → f G (ind (E.lo G) (E.hi G) X) = E.mass (G \ F) * f F (ind (E.lo F) (E.hi F) X)) :
    ∃ v, ∀ {F X}, E.At F X Y → p X → E.mass F * v = f F X := by
  by_cases n : ∃ F X, E.At F X Y ∧ p X
  swap; exact ⟨0, fun h x => (n ⟨_, _, h, x⟩).elim⟩
  obtain ⟨G, Z, k, z⟩ := n
  have key {F G X} (l : F ⊆ G) (h : E.At F X Y) (x : p X) : f F X / E.mass F = f G (ind (E.lo G) (E.hi G) X) / E.mass G := by
    rw [e l h.mem x, h.ind_eq, E.mass_sdiff l, mul_comm, mul_div_mul_right _ _ (E.mass_pos _).ne']
  refine ⟨f G Z / E.mass G, fun {F X} h x => ?_⟩
  rw [key (G := F ∪ G) (by simp) k z, ((k.up (G := F ∪ G) (by simp)).eq_iff (h.up (by simp))).2 rfl, ← key (by simp) h x, mul_div_cancel₀ _ (E.mass_pos _).ne']

private theorem exists_height (Y : E.Direct.Sub ι) : ∃ v, ∀ {F X}, E.At F X Y → Bdl X → E.mass F * v = ht X :=
  exists_value Y _ (fun _ => ht) fun l => (E.times_sdiff l).ht_ind

private theorem exists_volume (D : ι → L.Div) (Y : E.Direct.Sub ι) :
    ∃ v, ∀ {F X}, E.At F X Y → True → E.mass F * v = vol D X - vol D ((E.lo F).pow ι) :=
  exists_value Y _ (fun F X => vol D X - vol D ((E.lo F).pow ι)) fun l x _ => (E.times_sdiff l).vol_ind (uncountable_dom _) D x

/-- `(exists_height Y).choose`, as used in `Limit.Constant.At.height_eq`. -/
def height (Y : E.Direct.Sub ι) : ℝ := (exists_height Y).choose
/-- `(exists_volume D Y).choose`, as used in `Limit.Constant.At.volume_eq`. -/
def volume (D : ι → L.Div) (Y : E.Direct.Sub ι) : ℝ := (exists_volume D Y).choose

theorem At.height_eq (h : E.At F X Y) (b : Bdl X) : height Y = ht X / E.mass F := by
  rw [← (exists_height Y).choose_spec h b, mul_div_cancel_left₀ _ (E.mass_pos F).ne']; rfl

theorem At.volume_eq (h : E.At F X Y) (D : ι → L.Div) : volume D Y = (vol D X - vol D ((E.lo F).pow ι)) / E.mass F := by
  rw [← (exists_volume D Y).choose_spec h trivial, mul_div_cancel_left₀ _ (E.mass_pos F).ne']; rfl

variable (E)

theorem finiteHeight_ind (b : Bdl X) : Bdl (ind (E.lo F) (E.hi F) X) := mem_ind (E.neutral_lo F).1 (E.neutral_hi F).1 b
theorem ht_ind_le (b : Bdl X) : ht (ind (E.lo F) (E.hi F) X) ≤ ht X := by
  have n := Neutral.pow (κ := ι) (E.neutral_hi F)
  rw [ind, sup_comm]; exact (ht_sup_neutral (Bdl.inf b n.1) (Neutral.pow (E.neutral_lo _))).trans (ht_inf_neutral b n)
theorem finiteHeight_lo_pow : Bdl ((E.lo F).pow ι) := Bdl.pow (E.neutral_lo F).1
@[simp] theorem ht_lo : ht ((E.lo F).pow ι) = 0 := (Neutral.pow (E.neutral_lo F)).2

/-- Construction for direct limit degrees used in `Limit.Constant.At.bundles`. -/
def bundles : Class E.Direct where
  Mem Y := ∀ᶠ F in atTop, ∃ X, E.At F X Y ∧ Bdl X
  top {ι} _ := .of_forall fun F => ⟨_, by simpa using E.at_ind (ι := ι) (On (dom F)).top, E.finiteHeight_ind (F := F) Bdl.top⟩
  inf h k := (h.and k).mono fun _ ⟨⟨_, h, a⟩, _, k, b⟩ => ⟨_, h.inf k, Bdl.inf a b⟩
  map h := h.mono fun _ ⟨_, h, b⟩ => ⟨_, h.map _, Bdl.sup (Bdl.map b) E.finiteHeight_lo_pow⟩
  comap {_ _ _ _ f _} h := h.mono fun F ⟨_, h, b⟩ =>
    ⟨_, by simpa using (E.at_ind (On (dom F)).top).fibre f h, Bdl.inf (E.finiteHeight_ind (F := F) Bdl.top) (Bdl.comap (f := f) b)⟩

variable {E}

theorem At.bundles (h : E.At F X Y) (b : Bdl X) : E.bundles Y := (eventually_ge_atTop F).mono fun _ l => ⟨_, h.up l, E.finiteHeight_ind b⟩

private theorem At.bound_aux (h' : E.At F X' Y') (h : E.At F X Y) (p : 0 ≤ a)
    (k : Bound D w a X' X (E.mass F * m + deg D ((E.lo F).pow ι) + w * rk ((E.lo F).pow ι))) (z : E.bundles Z) :
    volume D Z - height Z + w * rk Z ≤ m + a * (exc Z Y + exc Y' Z) := by
  obtain ⟨G, l, U, u, b⟩ := ((eventually_ge_atTop F).and z).exists
  have := (E.times_sdiff l).bound k p h'.mem h.mem h'.le h.ge b u.ge u.le
  rw [u.exc_eq_mass_mul (h.up l), (h'.up l).exc_eq_mass_mul u, ← u.rk_eq, ← mass, deg, deg, ht_lo] at this
  have := E.mass_pos G
  rw [u.volume_eq, u.height_eq b]; field_simp
  rename_i e; linear_combination e - m * E.mass_sdiff l

private theorem At.closed (h : E.At F X Y) (c : Y ∈ closure {Z | E.bundles Z ∧ height Z ≤ C}) : Bdl X ∧ ht X / E.mass F ≤ C := by
  suffices k : ∀ C' > C, Bdl X ∧ ht X ≤ E.mass F * C' from
    ⟨(k _ (lt_add_one C)).1, le_of_forall_gt_imp_ge_of_dense fun _ l => (div_le_iff₀' (E.mass_pos F)).2 (k _ l).2⟩
  intro C' l; by_contra n
  obtain ⟨a, p, k⟩ := ((eventually_ge_atTop 0).and (eventually_le_ht n)).exists
  have := closure_minimal (t := {Z | C' ≤ C + a * dist Z Y}) (fun Z z => ?_) (isClosed_le (by fun_prop) (by fun_prop)) c
  · exact l.not_ge (by simpa using this)
  obtain ⟨_, _, u⟩ := E.exists_at Z
  have := h.bound_aux (D := 0) (w := 0) (m := -C') h p (fun U b => by simp [← dist_eq_excess_add_excess]; linarith [k U b]) z.1
  simp [u.volume_eq, ← dist_eq_excess_add_excess] at this ⊢; linarith [z.2]

instance : Degrees E.Direct where
  divisors := Degrees.divisors L
  Bdl := E.bundles
  ht := height
  vol := volume
  dense := Metric.dense_iff.2 fun Y ε e => by
    obtain ⟨F, X, h⟩ := E.exists_at Y
    obtain ⟨_, ⟨Z, z, rfl⟩, d⟩ := Metric.mem_closure_iff.1 (mem_closure_image (continuous_ind (B := E.lo F) (T := E.hi F)).continuousAt
      (mem_closure_on (uncountable_dom F) h.mem)) _ (mul_pos (E.mass_pos F) e)
    rw [h.ind_eq, h.dist_eq (E.at_ind z.2), dist_comm] at d
    exact ⟨_, lt_of_mul_lt_mul_left d (E.mass_pos F).le, (E.at_ind z.2).bundles (E.finiteHeight_ind z.1)⟩
  closed C := isClosed_of_closure_subset fun Y c => let ⟨_, _, h⟩ := E.exists_at Y
    ⟨h.bundles (h.closed c).1, (h.height_eq (h.closed c).1).trans_le (h.closed c).2⟩
  ht_nonneg b := let ⟨F, _, h, b⟩ := Eventually.exists b; h.height_eq b ▸ div_nonneg (ht_nonneg b) (E.mass_pos F).le
  ht_top {ι} _ := by simpa using (E.at_empty (ι := ι) (On _).top).height_eq Bdl.top
  ht_prod a b := by
    obtain ⟨F, ⟨X, h, a⟩, X', k, b⟩ := (Eventually.and a b).exists
    rw [(h.prod k).height_eq (Bdl.prod a b), h.height_eq a, k.height_eq b, ht_prod a b, add_div]
  continuous_vol D := by
    obtain ⟨V, -, v⟩ := exists_abs_le D
    refine (LipschitzWith.of_le_add_mul' (ddeg V) fun Y Y' => ?_).continuous
    obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'
    have := E.mass_pos F
    rw [h.volume_eq, k.volume_eq]; field_simp; linear_combination le_of_abs_le (abs_vol_sub_le v X X') + ddeg V * h.dist_eq k
  vol_zero Y := by obtain ⟨_, _, h⟩ := E.exists_at Y; simp [h.volume_eq]
  vol_bot D := by simp [(E.at_bot ∅).volume_eq]
  vol_add D V Y := by
    obtain ⟨F, _, h⟩ := E.exists_at Y
    have := E.mass_pos F
    simp only [h.volume_eq, vol_add]; field_simp; linear_combination -(Degrees.divisors L).degree V * h.rk_eq
  vol_prod D V Y Y' := by
    obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'
    rw [(h.prod k).volume_eq, h.volume_eq, k.volume_eq, Lin.Sub.pow_sum, vol_prod, vol_prod]; ring
  vol_diagonal D V := by
    simpa [Degrees.vol_diagonal, vol_bot] using
      ((E.at_empty (ι := Unit ⊕ Unit) (On _).top).fibre (.fst - .snd) (E.at_bot ∅)).volume_eq (Sum.elim (fun _ => D) fun _ => V)
  exact {ι κ _ _ f D V Y} i b := by
    obtain ⟨F, X, h, b⟩ := Eventually.exists b
    have k := h.fibre f (E.at_bot F)
    have := div_le_div_of_nonneg_right (deg_fibre i b (E.finiteHeight_lo_pow (F := F))) (E.mass_pos F).le
    rw [h.volume_eq, h.height_eq b, k.volume_eq, k.height_eq (Bdl.inf b (Bdl.comap E.finiteHeight_lo_pow)), (h.map f).volume_eq,
      (h.map f).height_eq (Bdl.sup (Bdl.map b) E.finiteHeight_lo_pow)]
    simp only [deg, ht_lo] at this; linear_combination this

namespace At
variable (h' : E.At F X' Y') (h : E.At F X Y)
include h

theorem bundle_iff_bundle : Bdl Y ↔ Bdl X := ⟨fun b => (h.closed (subset_closure ⟨b, le_rfl⟩)).1, h.bundles⟩
theorem ht_eq (b : Bdl X) : ht Y = ht X / E.mass F := h.height_eq b
theorem neutral (n : Neutral X) : Neutral Y := ⟨h.bundle_iff_bundle.2 n.1, by simp [h.ht_eq n.1, n.2]⟩

theorem deg_eq (D : ι → L.Div) (b : Bdl X) : E.mass F * deg (L := E.Direct) D Y = deg D X - deg D ((E.lo F).pow ι) := by
  have := E.mass_pos F
  change _ * (volume D Y - height Y) = _
  simp only [h.volume_eq, h.height_eq b, deg, ht_lo]; field_simp; ring

include h'

theorem bound (p : 0 ≤ a) (k : Bound D w a X' X (E.mass F * m + deg D ((E.lo F).pow ι) + w * rk ((E.lo F).pow ι))) :
    Bound (L := E.Direct) D w a Y' Y m := fun _ => h'.bound_aux h p k

theorem slopesNear_iff (q : IsSubbundlePair X' X) : SlopesNear (L := E.Direct) D Y' Y a m ↔ SlopesNear D X' X a (E.mass F * m) := by
  refine ⟨fun s Z z l l' => ?_, fun s Z z l l' => le_of_forall_pos_le_add fun ε e => ?_⟩
  · obtain ⟨g, f, o⟩ := exists_perm_on (uncountable_dom F) ((On _).prod h'.mem h.mem) Z
    rw [Lax.map_prod, Lin.Sub.prod_inj] at f
    replace l := f.1.ge.trans ((perm g).mono l); replace l' := ((perm g).mono l').trans f.2.le
    have k : E.At F _ _ := ⟨o, h'.ge.trans l, l'.trans h.le, rfl⟩
    have := mul_le_mul_of_nonneg_left (s _ (k.bundle_iff_bundle.2 (by simpa)) ((h'.le_iff k).1 l) ((k.le_iff h).1 l')) (E.mass_pos F).le
    linear_combination this - k.deg_eq D (by simpa) + h'.deg_eq D q.1 - deg_perm g D z + a * (k.rk_eq - h'.rk_eq + (perm g).rk_eq Z)
  obtain ⟨b, p, k⟩ := exists_bound (D := D) (w := -a) (m := E.mass F * m + deg D X' - a * rk X') q.1 q.2 q.3
    (fun Z z l l' => by linarith [s Z z l l']) (mul_pos (E.mass_pos F) e)
  have := h'.bound h (D := D) (w := -a) (m := m + ε + deg (L := E.Direct) D Y' - a * rk Y') p
    (by convert k using 1; linear_combination h'.deg_eq D q.1 - a * h'.rk_eq) Z z
  rw [excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] at this; linarith

end At
end GaussianFoundations.Limit.Constant
