-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Centre.LocalModules
import GaussianModel.Foundations.Cube.Centre.LatticeBuilding

noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Topology Matrix GaussianFoundations.Cost CubeVolumes Space.Order
open scoped symmDiff

section
variable {Λ V κ : Type} [Ring Λ] [AddCommGroup V] [Module Λ V]

/-- `.pi .univ X`, as used in `Cube.Space.box_le`, `Cube.Space.mem_box`. -/
def box (X : κ → AddSubgroup V) : AddSubgroup (κ → V) := .pi .univ X
@[simp] theorem mem_box {X : κ → AddSubgroup V} {x} : x ∈ box X ↔ ∀ k, x k ∈ X k := by simp [box, AddSubgroup.mem_pi]

/-- `X.map (DistribSMul.toAddMonoidHom V r)`, as used in `Cube.Space.mem_mulBy`, `Cube.Space.mulBy_one`. -/
def mulBy (r : Λ) (X : AddSubgroup V) : AddSubgroup V := X.map (DistribSMul.toAddMonoidHom V r)
theorem mem_mulBy {r : Λ} {X : AddSubgroup V} {y} : y ∈ mulBy r X ↔ ∃ x ∈ X, r • x = y := .rfl
@[simp] theorem mulBy_mulBy (r r' : Λ) (X : AddSubgroup V) : mulBy r (mulBy r' X) = mulBy (r * r') X := by ext; simp [mem_mulBy, mul_smul]
@[simp] theorem mulBy_one (X : AddSubgroup V) : mulBy (1 : Λ) X = X := by ext; simp [mem_mulBy]
@[simp] theorem mulBy_sup (r : Λ) (X Y : AddSubgroup V) : mulBy r (X ⊔ Y) = mulBy r X ⊔ mulBy r Y := AddSubgroup.map_sup ..
theorem mulBy_inf (r : Λ) (X Y : AddSubgroup V) : mulBy r (X ⊓ Y) ≤ mulBy r X ⊓ mulBy r Y := AddSubgroup.map_inf_le ..
theorem mulBy_mono (r : Λ) {X Y : AddSubgroup V} (h : X ≤ Y) : mulBy r X ≤ mulBy r Y := AddSubgroup.map_mono h

theorem box_inf (X Y : κ → AddSubgroup V) : (box fun k => X k ⊓ Y k) = box X ⊓ box Y := by ext; simp [forall_and]
theorem box_sup (X Y : κ → AddSubgroup V) : (box fun k => X k ⊔ Y k) = box X ⊔ box Y := by
  ext; simp [AddSubgroup.mem_sup, Classical.skolem, forall_and, funext_iff]
theorem box_mulBy [Fintype κ] [DecidableEq κ] (r : Λ) (X : κ → AddSubgroup V) :
    (box fun k => mulBy r (X k)) = (box X).map (act (r • (1 : Matrix κ κ Λ))) := by
  ext; simp [mem_mulBy, Classical.skolem, forall_and, funext_iff]

/-- Construction for short lattices used in `Cube.Space.act_incl`, `Cube.Space.comap_incl`. -/
def incl (Λ : Type) [Ring Λ] [DecidableEq κ] (k : κ) : Matrix κ Unit Λ := .of fun i _ => if i = k then 1 else 0
theorem act_incl [DecidableEq κ] (k : κ) (x : Unit → V) : act (incl Λ k) x = Pi.single k (x ()) := by
  ext; simp [act_apply, incl, Pi.single_apply]
theorem comap_incl [DecidableEq κ] (k : κ) (X : κ → AddSubgroup V) : (box X).comap (act (incl Λ k)) = box fun _ => X k := by
  ext; simp only [AddSubgroup.mem_comap, act_incl, box, AddSubgroup.single_mem_pi]; simp [AddSubgroup.mem_pi, Unique.forall_iff]

theorem box_le [Fintype κ] [DecidableEq κ] {X : κ → AddSubgroup V} {Y} : box X ≤ Y ↔ ∀ k, (box fun _ => X k).map (act (incl Λ k)) ≤ Y :=
  ⟨fun h k => (AddSubgroup.map_le_iff_le_comap.2 (comap_incl ..).ge).trans h, fun h x hx =>
    Finset.univ_sum_single x ▸ sum_mem fun k _ => h k ⟨fun _ => x k, by simp [mem_box.1 hx], act_incl ..⟩⟩

end

variable {K A s P : Type} [Field K] [Ring A] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {G : Volumes s Φ v C D}

/-- Conditions for short lattices with fields `df`, `thick`, `stable`. See `Cube.Space.Lat.is`. -/
structure IsShort (X : Spot Φ → AddSubgroup (Univ (Lam A s))) : Prop where
  df : Def (Spot.order s) (shorts A s) fun ω => box fun _ : Unit => X ω
  thick (ω : Spot Φ) : ∀ᶠ e in atTop, mulBy (shift A s e) (ω.order s).unit ≤ X ω
  stable (ω : Spot Φ) (a e) : Φ.Small ω.w a (e / ω.ε) → mulBy (term a 1 e : Lam A s) (X ω) ≤ X ω

theorem IsShort.tw {X : Spot Φ → AddSubgroup (Univ (Lam A s))} (h : IsShort X) (c : ℝ) : IsShort fun ω => mulBy (shift A s c) (X ω) where
  df := by simpa only [box_mulBy] using h.df.map (f := shift A s c • 1) (by simp [shift, term_short])
  thick ω := ((tendsto_atTop_add_const_left _ (-c) tendsto_id).eventually (h.thick ω)).mono fun e h => by
    simpa [← shift_add] using mulBy_mono (shift A s c) h
  stable ω a e k := by simpa [shift, add_comm] using mulBy_mono (shift A s c) (h.stable ω a e k)

/-- `{X : Spot Φ → AddSubgroup (Univ (Lam A s)) // IsShort X}`, as used in `Cube.Space.Lat.isLat`, `Cube.Space.Lat.is`. -/
def Lat (_ : Volumes s Φ v C D) : Type := {X : Spot Φ → AddSubgroup (Univ (Lam A s)) // IsShort X}

instance : Lattice (Lat G) :=
  Subtype.lattice
    (fun X Y h h' => ⟨by simpa only [Pi.sup_apply, box_sup] using h.df.sup h'.df, fun ω => (h.thick ω).mono fun _ => le_sup_of_le_left,
      fun ω a e k => (mulBy_sup ..).le.trans (sup_le_sup (h.stable ω a e k) (h'.stable ω a e k))⟩)
    fun X Y h h' => ⟨by
      simpa only [Pi.inf_apply, box_inf] using h.df.inf h'.df fun ω =>
        let ⟨e, h0, l⟩ := ((eventually_ge_atTop 0).and (h'.thick ω)).exists
        ⟨_, ⟨e, h0, rfl⟩, fun y hy => mem_box.2 fun k => l ⟨_, hy k, rfl⟩⟩,
      fun ω => ((h.thick ω).and (h'.thick ω)).mono fun _ => le_inf_iff.2,
      fun ω a e k => (mulBy_inf ..).trans (inf_le_inf (h.stable ω a e k) (h'.stable ω a e k))⟩

namespace Lat

/-- `X.1 ω`, as used in `Cube.Space.Lat.on_tw`, `Cube.Space.Lat.on_sup`. -/
def on (X : Lat G) (ω : Spot Φ) : AddSubgroup (Univ (Lam A s)) := X.1 ω
theorem is (X : Lat G) : IsShort X.on := X.2
theorem ext {X Y : Lat G} (h : ∀ ω, X.on ω = Y.on ω) : X = Y := Subtype.ext (funext h)
theorem le_def {X Y : Lat G} : X ≤ Y ↔ ∀ ω, X.on ω ≤ Y.on ω := .rfl
@[simp] theorem on_sup (X Y : Lat G) (ω) : (X ⊔ Y).on ω = X.on ω ⊔ Y.on ω := rfl
@[simp] theorem on_inf (X Y : Lat G) (ω) : (X ⊓ Y).on ω = X.on ω ⊓ Y.on ω := rfl

/-- Construction for short lattices used in `Cube.Space.Lat.def_sum`, `Cube.Space.Lat.vol_sum`. -/
abbrev sum (X : κ → Lat G) (ω : Spot Φ) := box fun k => (X k).on ω

theorem def_sum (X : κ → Lat G) : Def (Spot.order s) (shorts A s) (sum X) := by
  classical
  convert Def.finsetSup .univ fun k => (X k).is.df.map (f := incl (Lam A s) k) fun i _ => Def.one_mem i k with ω
  exact eq_of_forall_ge_iff fun Y => by simp [box_le (Λ := Lam A s) (Y := Y)]

theorem isLat (X : κ → Lat G) (ω : Spot Φ) : (ω.order s).IsLat (sum X ω) :=
  let ⟨e, h0, l⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun k => (X k).is.thick ω)).exists
  ⟨(def_sum X).one ω, _, ⟨e, h0, rfl⟩, fun _ hy => mem_box.2 fun k => l k ⟨_, hy k, rfl⟩⟩

/-- `⟨_, X.is.tw c⟩`, as used in `Cube.Space.Lat.on_twist`. -/
def twist (c : ℝ) (X : Lat G) : Lat G := ⟨_, X.is.tw c⟩
theorem on_twist (c : ℝ) (X : Lat G) (ω) : (twist c X).on ω = mulBy (shift A s c) (X.on ω) := rfl

instance : Building (Lat G) where
  vl X := (Model.base G).measure.vol (sum (fun _ : Unit => X) (Model.base G).spot)
  tw := twist
  volume_mono₂ h := Measure.vol_mono _ (isLat ..) (isLat ..) fun _ hx => mem_box.2 fun k => h _ (mem_box.1 hx k)
  volume_modular X Y := by simpa only [sum, on_sup, on_inf, box_sup, box_inf] using Measure.vol_modular _ (isLat ..) (isLat ..)
  volume_twist₂ a X := by
    have := (isLat (fun _ : Unit => twist a X) (Model.base G).spot).thick
    simp only [sum, on_twist, box_mulBy] at this ⊢
    rw [Model.vol_shift _ (isLat ..) a this]; simp
  tw_zero X := ext (by simp [on_twist])
  tw_tw a b X := ext (by simp [on_twist, shift_add])
  tw_mono {a b X Y} h l := le_def.2 fun ω => by
    simpa [on_twist, shift] using mulBy_mono (shift A s b)
      ((X.is.stable ω 1 (a - b) (small_one (div_nonneg (sub_nonneg.2 h) ω.pos.le))).trans (le_def.1 l ω))

@[simp] theorem on_tw (c : ℝ) (X : Lat G) (ω) : (tw c X).on ω = mulBy (shift A s c) (X.on ω) := rfl

theorem mem_tw {c : ℝ} {X : Lat G} {ω x} : x ∈ (tw c X).on ω ↔ shift A s (-c) • x ∈ X.on ω :=
  mem_mulBy.trans ⟨by rintro ⟨x, h, rfl⟩; simpa [smul_smul, ← shift_add] using h, fun h => ⟨_, h, by simp [smul_smul, ← shift_add]⟩⟩

theorem vol_one (ω : Model G) (X : Lat G) : ω.measure.vol (sum (fun _ : Unit => X) ω.spot) = vl X :=
  ω.vol_short (def_sum _) fun ω => (isLat _ ω).thick

theorem vol_sum (ω : Model G) {X Y : κ → Lat G} (h : Y ≤ X) :
    ω.measure.vol (sum X ω.spot) = ω.measure.vol (sum Y ω.spot) + ∑ k, (vl (X k) - vl (Y k)) := by
  classical
  suffices ∀ t : Finset κ, ω.measure.vol (sum (t.piecewise X Y) ω.spot) = ω.measure.vol (sum Y ω.spot) + ∑ k ∈ t, (vl (X k) - vl (Y k)) by
    simpa using this .univ
  intro t; induction t using Finset.induction with
  | empty => simp
  | insert k t hk ih =>
    have e := ω.measure.vol_exact (isLat (fun _ => X k) _) (isLat (t.piecewise X Y) _) (incl _ k)
    rw [comap_incl, ← box_inf] at e
    simp only [t.piecewise_eq_of_notMem _ _ hk, inf_eq_right.2 (le_def.1 (h k) ω.spot)] at e
    rw [vol_one, vol_one] at e
    have : sum ((insert k t).piecewise X Y) ω.spot = (sum (fun _ => X k) ω.spot).map (act (incl (Lam A s) k)) ⊔ sum (t.piecewise X Y) ω.spot := by
      refine eq_of_forall_ge_iff fun Z => ?_
      have l := AddSubgroup.map_mono (f := act (incl (Lam A s) k)) (show sum (fun _ => Y k) ω.spot ≤ sum (fun _ => X k) ω.spot from
        fun _ hx => mem_box.2 fun i => h k _ (mem_box.1 hx i))
      rw [sup_le_iff, box_le (Λ := Lam A s), box_le (Λ := Lam A s)]
      refine ⟨fun g => ⟨by simpa using g k, fun i => ?_⟩, fun g i => ?_⟩ <;> obtain rfl | n := eq_or_ne i k
      · simpa [hk] using l.trans (by simpa using g i)
      · simpa [n] using g i
      · simpa using g.1
      · simpa [n] using g.2 i
    rw [this, Finset.sum_insert hk]; linarith [e (isLat ..).thick]

theorem latticeVolume_eq_of_gate {X Y : Lat G} (γ : Gam s) (h : ∀ ω, Y.on ω = mulBy (term 1 γ 0 : Lam A s) (X.on ω)) : vl Y = vl X := by
  have k {X Y : Lat G} γ (h : ∀ ω, Y.on ω = mulBy (term 1 γ 0 : Lam A s) (X.on ω)) : vl Y ≤ vl X := by
    have := (isLat (fun _ : Unit => Y) (Model.base G).spot).thick
    simp only [← vol_one (.base G), sum, h, box_mulBy] at this ⊢
    exact Model.vol_map_le _ (isLat ..) (by simpa using (orders (Model.base G).bounded (Model.base G).pos).gate γ) this
  exact (k γ h).antisymm (k γ⁻¹ (by simp [h]))

theorem span_mergeRow (ω : Spot Φ) (Z : Finset s) (a : ℝ) : (ω.order s).span (mergeRow A Z a) =
    box fun _ => mulBy (term 1 (swap Z) a : Lam A s) (ω.order s).unit ⊔ (ω.order s).unit := by
  ext y; simp only [mem_span, mem_box, AddSubgroup.mem_sup, mem_mulBy]; constructor
  · rintro ⟨x, h, rfl⟩ _; exact ⟨_, ⟨_, h true, rfl⟩, _, h false, by simp [act_apply, mergeRow]⟩
  · intro h; obtain ⟨_, ⟨x, h, rfl⟩, x', h', e⟩ := h ()
    exact ⟨fun b => if b then x else x', by simp [h, h'], by ext; simp [act_apply, mergeRow, e]⟩

variable (G) in
/-- Construction for short lattices used in `Cube.Space.Lat.on_merge`, `Cube.Space.Lat.merge_anti`. -/
def merge (Z : Finset s) (a : ℝ) : Lat G :=
  ⟨fun ω => mulBy (term 1 (swap Z) a : Lam A s) (ω.order s).unit ⊔ (ω.order s).unit, by
    have u (ω : Spot Φ) {r} (h : r ∈ (ω.order s).O) : mulBy r (ω.order s).unit ≤ (ω.order s).unit := by
      rintro _ ⟨x, hx, rfl⟩; exact Order.smul_mem _ h hx
    refine ⟨by simpa only [span_mergeRow] using Def.span (o := Spot.order (Φ := Φ) s) (f := mergeRow A Z a) (by simp [mergeRow, term_short]),
      fun ω => (eventually_ge_atTop 0).mono fun e h => le_sup_of_le_right (u ω ((orders ω.bounded ω.pos).shift h)), fun ω b e h => ?_⟩
    have := u ω (r := term b 1 e) (Subring.subset_closure ⟨b, 1, 1, e, h, by simp⟩)
    exact (mulBy_sup ..).le.trans (sup_le_sup (by simpa [add_comm] using mulBy_mono (term 1 (swap Z) a : Lam A s) this) this)⟩

@[simp] theorem on_merge (Z : Finset s) (a ω) :
    (merge G Z a).on ω = mulBy (term 1 (swap Z) a : Lam A s) (ω.order s).unit ⊔ (ω.order s).unit := rfl

theorem latticeVolume_merge (Z : Finset s) (a : ℝ) : vl (merge G Z a) = G.vol (mergeRow A Z a) := by
  simp only [← vol_one (.base G), sum, on_merge, ← span_mergeRow]
  exact Measure.vol_span _ ((Spot.open_iff _).2 (full_mergeRow ..))

theorem vl_merge_empty : vl (merge G ∅ 0) = 0 := by
  rw [← vol_one (.base G), show sum _ _ = ((Model.base G).spot.order s).span (1 : Matrix Unit Unit (Lam A s)) by ext; simp [mem_span]]
  exact (Measure.vol_span _ ((Spot.open_iff _).2 full_one)).trans G.isVolume.one

theorem unit_le (Z : Finset s) (a : ℝ) : merge G ∅ 0 ≤ merge G Z a := le_def.2 (by simp)
theorem latticeVolume_merge_nonneg (Z : Finset s) (a : ℝ) : 0 ≤ vl (merge G Z a) := vl_merge_empty.ge.trans (volume_mono₂ (unit_le Z a))

theorem line_anti (ω : Spot Φ) (γ : Gam s) {a b : ℝ} (h : a ≤ b) :
    mulBy (term 1 γ b : Lam A s) (ω.order s).unit ≤ mulBy (term 1 γ a : Lam A s) (ω.order s).unit := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, Order.smul_mem _ ((orders ω.bounded ω.pos).shift (sub_nonneg.2 h)) hx, by simp [smul_smul, shift]⟩

theorem merge_anti (Z : Finset s) : Antitone (merge G Z) := fun _ _ h ω => sup_le_sup_right (line_anti ω _ h) _

variable (G) in
/-- `tw e (merge G Z (-e))`, as used in `Cube.Space.Lat.on_corner`, `Cube.Space.Lat.maps_corner`. -/
def corner (Z : Finset s) (e : ℝ) : Lat G := tw e (merge G Z (-e))

@[simp] theorem on_corner (Z : Finset s) (e ω) : (corner G Z e).on ω =
    mulBy (term 1 (swap Z) 0 : Lam A s) (ω.order s).unit ⊔ mulBy (term 1 1 e : Lam A s) (ω.order s).unit := by simp [corner, shift]

theorem latticeVolume_corner (Z : Finset s) (e : ℝ) : vl (corner G Z e) = vl (merge G Z e) := latticeVolume_eq_of_gate (swap Z) (by simp [swap_mul, sup_comm])

theorem ex_corner_le (Z : Finset s) (e e' : ℝ) : ex (corner G Z e) (corner G Z e') ≤ vl (merge G Z e) := by
  have m : Antitone (corner G Z) := fun _ _ h => le_def.2 fun ω => by simpa only [on_corner] using sup_le_sup_left (line_anti ω _ h) _
  obtain h | h := le_total e e'
  · simp [ex, m h, latticeVolume_corner, latticeVolume_merge_nonneg]
  · simp [ex_of_le (m h), latticeVolume_merge_nonneg]

theorem tendsto_corner (t : ∀ Z, Tendsto (fun e => vl (merge G Z e)) atTop (𝓝 0)) (Z Z' : Finset s) (a : ℝ) :
    Tendsto (fun e => ex (tw a (corner G Z e)) (corner G Z' e)) atTop (𝓝 (vl (merge G (Z ∆ Z') a))) := by
  have k e : vl (tw a (corner G Z e) ⊔ corner G Z' e) = vl (merge G (Z ∆ Z') a ⊔ merge G Z' (a + e) ⊔ merge G Z' e) :=
    latticeVolume_eq_of_gate (swap Z') fun ω => by simp [swap_mul, symmDiff_comm Z Z']; ac_rfl
  simp only [ex, k, latticeVolume_corner]; rw [← sub_zero (vl (merge G _ a))]
  refine .sub (tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun e => vl (merge G (Z ∆ Z') a) + (vl (merge G Z' (a + e)) + vl (merge G Z' e)))
    tendsto_const_nhds ?_ (fun e => volume_mono₂ (by order)) fun e => ?_) (t Z')
  · simpa using (((t Z').comp (tendsto_atTop_add_const_left _ a tendsto_id)).add (t Z')).const_add (vl (merge G (Z ∆ Z') a))
  · dsimp only
    linarith [vl_merge_empty (G := G), latticeVolume_add_le_of_le_sup_inf (merge G (Z ∆ Z') a) (merge G Z' (a + e)) le_rfl (le_inf (unit_le _ _) (unit_le _ _)),
      latticeVolume_add_le_of_le_sup_inf (merge G (Z ∆ Z') a ⊔ merge G Z' (a + e)) (merge G Z' e) le_rfl (le_inf (le_sup_of_le_left (unit_le _ _)) (unit_le _ _))]

/-- `∀ ω, mulBy (term 1 γ 0 : Lam A s) (X.on ω) ≤ Y.on ω`, as used in `Cube.Space.Lat.Maps.tw`, `Cube.Space.Lat.Maps.sup`. -/
def Maps (γ : Gam s) (X Y : Lat G) : Prop := ∀ ω, mulBy (term 1 γ 0 : Lam A s) (X.on ω) ≤ Y.on ω

variable {γ : Gam s} {X Y X' Y' : Lat G}

theorem Maps.sup (h : Maps γ X Y) (h' : Maps γ X' Y') : Maps γ (X ⊔ X') (Y ⊔ Y') := fun ω => (mulBy_sup ..).le.trans (sup_le_sup (h ω) (h' ω))
theorem Maps.inf (h : Maps γ X Y) (h' : Maps γ X' Y') : Maps γ (X ⊓ X') (Y ⊓ Y') := fun ω => (mulBy_inf ..).trans (inf_le_inf (h ω) (h' ω))
theorem Maps.tw (h : Maps γ X Y) (c : ℝ) : Maps γ (tw c X) (tw c Y) := fun ω => by simpa [shift] using mulBy_mono (shift A s c) (h ω)

theorem Maps.mid (h : Maps γ X X) (h' : Maps γ Y Y) : ∀ n, Maps γ (mid X Y n) (mid X Y n)
  | 0 => h.inf h'
  | n + 1 => (h.mid h' n).sup ((h.tw _).inf (h'.tw _))

theorem maps_corner {Z Z' : Finset s} (h : γ * swap Z = swap Z' * γ) (l : ∃ g g', γ = loc g g') (e : ℝ) : Maps γ (corner G Z e) (corner G Z' e) := by
  intro ω
  obtain ⟨g, g', l⟩ := l
  have u : mulBy (term 1 γ 0 : Lam A s) (ω.order s).unit ≤ (ω.order s).unit := by
    rintro _ ⟨x, hx, rfl⟩; exact Order.smul_mem _ (l ▸ (orders ω.bounded ω.pos).loc g g') hx
  rw [on_corner, on_corner, mulBy_sup]
  exact sup_le_sup (by simpa [h] using mulBy_mono (term 1 (swap Z') 0 : Lam A s) u) (by simpa using mulBy_mono (term 1 1 e : Lam A s) u)

variable (G) in
theorem exists_cube [Fintype s] (t : ∀ Z, Tendsto (fun e => vl (merge G Z e)) atTop (𝓝 0)) :
    ∃ (Q : Finset s → Lim (Lat G)) (M : Lim (Lat G)), (∀ Z Z' a, ex (tw a (Q Z)) (Q Z') = G.vol (mergeRow A (Z ∆ Z') a)) ∧
      IsMid (Q ∅) (Q .univ) M ∧ (∀ g n, Maps (loc g g) (M.1 n) (M.1 n)) ∧
      ∀ g Z Z' n, loc g g * swap Z = swap Z' * loc g g → Maps (loc g g) ((Q Z).1 n) ((Q Z').1 n) := by
  have (n : ℕ) : ∃ e : ℝ, n ≤ e ∧ ∀ Z, (n + 1) * vl (merge G Z e) ≤ 1 / (n + 1) :=
    ((eventually_ge_atTop _).and (eventually_all.2 fun Z => ((t Z).const_mul _).eventually_le_const (by rw [mul_zero]; positivity))).exists
  choose e h1 h2 using this
  have te : Tendsto e 𝒩 atTop := (tendsto_atTop_mono h1 tendsto_natCast_atTop_atTop).mono_left 𝒩_le
  have v1 {f : ℕ → ℝ} (h : Tendsto f 𝒩 (𝓝 0)) : Vanishes fun n _ => f n := h.comp (tendsto_fst.mono_left curry_le_prod)
  have v2 {f : ℕ → ℝ} (h : Tendsto f 𝒩 (𝓝 0)) : Vanishes fun _ m => f m := h.comp (tendsto_snd.mono_left curry_le_prod)
  have c Z : IsCau fun n => corner G Z (e n) := by
    constructor
    refine ((v1 ((t Z).comp te)).add (v2 ((t Z).comp te))).of_le (fun n m => gap_nonneg _ _) fun n m => ?_
    exact add_le_add (ex_corner_le Z _ _) (ex_corner_le Z _ _)
  let Q Z : Lim (Lat G) := ⟨_, c Z⟩
  have f Z : Vanishes fun n m => (n + 1) * ex (corner G Z (e n)) (corner G Z (e m)) := by
    refine (v1 (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left 𝒩_le)).of_le (fun n m => ?_) fun n m => ?_
    · exact mul_nonneg (by positivity) (ex_nonneg _ _)
    · exact (mul_le_mul_of_nonneg_left (ex_corner_le Z _ _) (by positivity)).trans (h2 n Z)
  obtain ⟨M, m, hM⟩ := exists_mid (Q ∅) (Q .univ) (f _) (f _)
  refine ⟨Q, M, fun Z Z' a => ?_, m, fun g n => ?_, fun g Z Z' n h => maps_corner h ⟨g, g, rfl⟩ _⟩
  · exact (tendsto_nhds_unique (tendsto_ex (tw a (Q Z)) (Q Z')) ((tendsto_corner t Z Z' a).comp te)).trans (latticeVolume_merge ..)
  · rw [hM]
    exact .mid (maps_corner (by simp) ⟨g, g, rfl⟩ _)
      (maps_corner (Subtype.ext (Equiv.ext fun x => by simp [loc, Cost.swap, swapPerm])) ⟨g, g, rfl⟩ _) n

end Lat
end GaussianFoundations.Cube.Space
