-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Centre.ShortLattices

noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Topology Matrix GaussianFoundations.Cost CubeVolumes Space.Order Space.Lat

variable {K A s P : Type} [Field K] [Ring A] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ}
  {ι ι' ι'' ι₃ κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype ι₃] [Fintype κ] [Fintype κ'] {G : Volumes s Φ v C D}

/-- `∀ i k, m i k ∈ locals A s`, as used in `Cube.Space.Local.one`, `Cube.Space.Local.rows`. -/
def Local (m : Matrix ι κ (Lam A s)) : Prop := ∀ i k, m i k ∈ locals A s

variable {m : Matrix ι κ (Lam A s)} {n : Matrix ι' κ (Lam A s)}

omit [Fintype ι] [Fintype κ] in
theorem Local.shift (h : Local m) (e : ℝ) : Local (shift A s e • m) := fun i k => mul_mem (shift_local e) (h i k)
omit [Fintype κ] in
theorem Local.one [DecidableEq κ] : Local (1 : Matrix κ κ (Lam A s)) := Def.one_mem
omit [Fintype ι] [Fintype ι'] [Fintype κ] in
theorem Local.rows (h : Local m) (h' : Local n) : Local (fromRows m n) := Sum.rec h h'

theorem Lat.shift_mem {X : Lat G} {ω x} {a b : ℝ} (h : shift A s a • x ∈ X.on ω) (l : a ≤ b) : shift A s b • x ∈ X.on ω := by
  rw [← neg_neg a] at h; rw [← neg_neg b]; exact mem_tw.1 (tw_anti X (neg_le_neg l) ω (mem_tw.2 h))

namespace Model
variable (ω : Model G) {X X' : κ → Lat G} {Y Y' : Lat G}

/-- Construction for local length used in `Cube.Space.Model.len_eq`, `Cube.Space.Model.len_mono`. -/
def len (m : Matrix ι κ (Lam A s)) (X : κ → Lat G) (Y : Lat G) : ℝ :=
  ω.measure.vol ((sum X ω.spot).map (act m) ⊔ sum (fun _ => Y) ω.spot) - ω.measure.vol (sum (fun _ : ι => Y) ω.spot)

/-- Construction for local length used in `Cube.Space.Model.mem_kept`, `Cube.Space.Model.isLat_kept`. -/
def kept (m : Matrix ι κ (Lam A s)) (X : κ → Lat G) (Y : Lat G) := sum X ω.spot ⊓ (sum (fun _ => Y) ω.spot).comap (act m)

omit [Fintype ι] in
@[simp] theorem mem_kept {x} : x ∈ ω.kept m X Y ↔ (∀ k, x k ∈ (X k).on ω.spot) ∧ ∀ i, act m x i ∈ Y.on ω.spot := by simp [kept]

theorem isLat_kept (h : Local m) : (ω.spot.order s).IsLat (ω.kept m X Y) := (isLat ..).pull (isLat ..) (ω.spot.clear h)

theorem len_eq (h : Local m) : ω.len m X Y = ω.measure.vol (sum X ω.spot) - ω.measure.vol (ω.kept m X Y) := by
  unfold len kept; linarith [ω.measure.vol_exact (isLat X _) (isLat (fun _ => Y) _) m (ω.isLat_kept h).thick]

theorem len_nonneg : 0 ≤ ω.len m X Y := sub_nonneg.2 (ω.measure.vol_mono (isLat ..) ((isLat ..).push (isLat ..) m) le_sup_right)

theorem len_mono (h : Local m) (h' : Local n) (l : ω.kept n X Y ≤ ω.kept m X Y) : ω.len m X Y ≤ ω.len n X Y := by
  rw [ω.len_eq h, ω.len_eq h']; exact sub_le_sub_left (ω.measure.vol_mono (ω.isLat_kept h') (ω.isLat_kept h) l) _

theorem len_submod {m' : Matrix ι'' κ (Lam A s)} (h : Local m) (h' : Local m') (hn : Local n) :
    ω.len (fromRows m (fromRows m' n)) X Y + ω.len n X Y ≤ ω.len (fromRows m n) X Y + ω.len (fromRows m' n) X Y := by
  have a := ω.isLat_kept (X := X) (Y := Y) (h.rows hn); have b := ω.isLat_kept (X := X) (Y := Y) (h'.rows hn)
  rw [ω.len_eq (h.rows (h'.rows hn)), ω.len_eq hn, ω.len_eq (h.rows hn), ω.len_eq (h'.rows hn)]
  linarith [ω.measure.vol_modular a b,
    ω.measure.vol_mono (a.sup b) (ω.isLat_kept (X := X) (Y := Y) hn) (sup_le (fun x => by simp +contextual) fun x => by simp +contextual),
    ω.measure.vol_mono (a.inf b) (ω.isLat_kept (X := X) (Y := Y) (h.rows (h'.rows hn))) fun x => by simp +contextual]

theorem len_sub_le {m' : Matrix ι'' κ' (Lam A s)} {n' : Matrix ι₃ κ' (Lam A s)} {X' : κ' → Lat G} (hm : Local m) (hn : Local n)
    (hm' : Local m') (hn' : Local n') {a : Matrix κ κ' (Lam A s)} (ha : Local a) (l : ω.kept m X Y ≤ ω.kept n X Y)
    (h : ∀ x ∈ ω.kept n' X' Y, act a x ∈ ω.kept n X Y ∧ (act a x ∈ ω.kept m X Y → x ∈ ω.kept m' X' Y)) :
    ω.len m' X' Y - ω.len n' X' Y ≤ ω.len m X Y - ω.len n X Y := by
  have p := ω.isLat_kept (X := X') (Y := Y) hn'; have q := ω.isLat_kept (X := X) (Y := Y) hm
  have r := p.pull q (ω.spot.clear ha)
  rw [ω.len_eq hm, ω.len_eq hn, ω.len_eq hm', ω.len_eq hn']
  linarith [ω.measure.vol_exact p q a r.thick, ω.measure.vol_mono r (ω.isLat_kept hm') fun x hx => (h x hx.1).2 hx.2,
    ω.measure.vol_mono (p.push q a) (ω.isLat_kept hn) (sup_le (AddSubgroup.map_le_iff_le_comap.2 fun x hx => (h x hx).1) l)]

theorem len_shift_le [DecidableEq κ] (h : ∀ k, X k ≤ Y) {b : ℝ} (hb : 0 ≤ b) :
    ω.len (shift A s (-b) • (1 : Matrix κ κ (Lam A s))) X Y ≤ Fintype.card κ * b := by
  have l := le_tw Y (neg_nonpos.2 hb)
  refine sub_le_iff_le_add'.2 ((ω.measure.vol_mono ((isLat ..).push (isLat ..) _) (isLat (fun _ => tw (-b) Y) _) ?_).trans ?_)
  · rw [← box_mulBy, ← box_sup]
    exact fun x hx => mem_box.2 fun k => sup_le (tw_mono le_rfl (h k)) l ω.spot (mem_box.1 hx k)
  · rw [vol_sum ω (Y := fun _ => Y) fun _ => l]; simp

theorem convex_len (h : Local m) : ConvexOn ℝ .univ fun b => ω.len (shift A s (-b) • m) X Y := by
  classical
  have k {a b : ℝ} (l : a ≤ b) : ω.kept (shift A s (-b) • m) X Y ≤ ω.kept (shift A s (-a) • m) X Y := fun x => by
    simp only [mem_kept, act_smul, Pi.smul_apply]; exact .imp_right fun h i => shift_mem (h i) (neg_le_neg l)
  refine convex_of_increments (fun a b l => ω.len_mono (h.shift _) (h.shift _) (k l)) fun a b e l he => ?_
  refine ω.len_sub_le (h.shift _) (h.shift _) (h.shift _) (h.shift _) (Local.one.shift (b - a)) (k (by linarith)) fun x => ?_
  simp only [mem_kept, act_smul, act_one, act_central fun x => (shift_comm (A := A) (s := s) (b - a) x).symm, Pi.smul_apply, smul_smul, ← shift_add]
  exact fun h => ⟨⟨fun k => shift_mem (a := 0) (by simpa using h.1 k) (by linarith), fun i => shift_mem (h.2 i) (by linarith)⟩,
    fun g => ⟨h.1, fun i => shift_mem (g.2 i) (by linarith)⟩⟩

theorem abs_len_sub (h : Local m) (X X' : κ → Lat G) (Y Y' : Lat G) :
    |ω.len m X Y - ω.len m X' Y'| ≤ ∑ k, gap (X k) (X' k) + ∑ _ : ι, gap Y Y' := by
  have k (X X' : κ → Lat G) (Y Y' : Lat G) : ω.len m X Y - ω.len m X' Y' ≤ ∑ k, ex (X k) (X' k) + ∑ _ : ι, ex Y' Y := by
    have h1 := ω.measure.vol_mono (ω.isLat_kept (X := X ⊓ X') (Y := Y' ⊓ Y) h) (ω.isLat_kept (X := X) (Y := Y) h) fun x => by simp +contextual
    have h2 := ω.measure.vol_mono ((isLat (X ⊓ X') ω.spot).push (isLat (fun _ => Y' ⊓ Y) _) m) ((isLat X' _).push (isLat (fun _ => Y') _) m)
      (sup_le_sup (AddSubgroup.map_mono fun x => by simp +contextual) fun x => by simp +contextual)
    have h3 := ω.len_eq (X := X ⊓ X') (Y := Y' ⊓ Y) h
    have h4 := vol_sum ω (inf_le_left : X ⊓ X' ≤ X)
    have h5 := vol_sum ω (X := fun _ : ι => Y') (Y := fun _ => Y' ⊓ Y) fun _ => inf_le_left
    rw [ω.len_eq h]; simp only [len, ex_eq, Pi.inf_apply] at *; linarith
  have p (X X' : κ → Lat G) (Y Y' : Lat G) : 0 ≤ ∑ k, ex (X k) (X' k) + ∑ _ : ι, ex Y' Y :=
    add_nonneg (Finset.sum_nonneg fun _ _ => ex_nonneg ..) (Finset.sum_nonneg fun _ _ => ex_nonneg ..)
  simp only [gap, Finset.sum_add_distrib, abs_le]
  constructor <;> linarith [k X X' Y Y', k X' X Y' Y, p X X' Y Y', p X' X Y' Y]

theorem exists_matrix (m : Matrix ι κ (Lam A s)) (X : κ → Lat G) (Y : Lat G) :
    ∃ (μ ν : Type) (_ : Fintype μ) (_ : Fintype ν) (T : Matrix μ ν (Lam A s)) (c : ℝ), Full T ∧ ∀ ω : Model G, ω.len m X Y = ω.fn T - c := by
  obtain ⟨μ, ν, _, _, p, t, -, ht, h⟩ := def_sum X; obtain ⟨μ', ν', _, _, p', t', -, ht', h'⟩ := def_sum fun _ : ι => Y
  have o (ω : Spot Φ) := open_push (h ω).1 (open_rows.2 ⟨(h' ω).2 ▸ (isLat ..).thick, (h' ω).1⟩) m
  refine ⟨_, _, inferInstance, inferInstance, _, G.vol (fromBlocks t 0 0 t') + (base G).measure.vol (sum (fun _ : ι => Y) (base G).spot),
    (base G).spot.open_iff.1 (o _), fun ω => ?_⟩
  rw [len, ω.vol_short (def_sum fun _ : ι => Y) fun _ => (isLat ..).thick, (h _).2, (h' ω.spot).2, cut_push, Measure.vol_cut _ (o _), sub_sub,
    ← ω.short _ (ω.spot.open_iff.1 (open_rows.1 (o _)).2.open) (by simp [ht, ht'])]; rfl

/-- Construction for local length used in `Cube.Space.Model.convex_Len`, `Cube.Space.Model.tendsto_Len`. -/
def Len (m : Matrix ι κ (Lam A s)) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) : ℝ :=
  limUnder 𝒩 fun n => ω.len m (fun k => (X k).1 n) (Y.1 n)

theorem vanishes (ι : Type) [Fintype ι] (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) :
    Vanishes fun n m => ∑ k, gap ((X k).1 n) ((X k).1 m) + ∑ _ : ι, gap (Y.1 n) (Y.1 m) := by
  have k {κ : Type} [Fintype κ] (X : κ → Lim (Lat G)) : Vanishes fun n m => ∑ k, gap ((X k).1 n) ((X k).1 m) := by
    simpa [Vanishes] using tendsto_finsetSum .univ fun k _ => Lim.cauchy (X k)
  exact (k X).add (k fun _ : ι => Y)

theorem tendsto_len (h : Local m) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) :
    Tendsto (fun n => ω.len m (fun k => (X k).1 n) (Y.1 n)) 𝒩 (𝓝 (ω.Len m X Y)) :=
  (vanishes ι X Y).tendsto fun _ _ => ω.abs_len_sub h ..

theorem uniform (h : Local m) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X' Y', ∀ ω : Model G, |ω.len m X' Y' - ω.Len m X Y| ≤ δ := by
  obtain ⟨n, hn⟩ := ((vanishes ι X Y).small hδ).exists
  exact ⟨fun k => (X k).1 n, Y.1 n, fun ω => le_of_tendsto ((ω.tendsto_len h X Y).const_sub _).abs (hn.mono fun _ l => (ω.abs_len_sub h ..).trans l.le)⟩

theorem convex_Len (h : Local m) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) : ConvexOn ℝ .univ fun b => ω.Len (shift A s (-b) • m) X Y :=
  ⟨convex_univ, fun _ hx _ hy a b ha hb e => le_of_tendsto_of_tendsto' (ω.tendsto_len (h.shift _) X Y)
    (((ω.tendsto_len (h.shift _) X Y).const_smul a).add ((ω.tendsto_len (h.shift _) X Y).const_smul b)) fun _ => (ω.convex_len h).2 hx hy ha hb e⟩

end Model

/-- `1 / (k + 1)`, as used in `Cube.Space.eps_pos`, `Cube.Space.tendsto_eps`. -/
def eps (k : ℕ) : ℝ := 1 / (k + 1)

theorem eps_pos (k : ℕ) : 0 < eps k := by unfold eps; positivity
theorem tendsto_eps {b : ℝ} (hb : 0 < b) : Tendsto (fun k => eps k * b) 𝒩 (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨zero_mul b ▸ (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left 𝒩_le).mul_const b,
    .of_forall fun k => mul_pos (eps_pos k) hb⟩

namespace Model
variable (hc : Φ.Covers v)

variable (G) in
/-- Construction for local length used in `Cube.Space.Model.len_defect`, `Cube.Space.Model.tendsto_Len`. -/
def place : Option P → ℕ → Model G
  | none, _ => base G
  | some p, k => ⟨v p, eps k, hc.bounded p, eps_pos k, G.volAt p _, G.isVolumeAt p _ (eps_pos k), fun m => G.short m p _ (eps_pos k)⟩

theorem len_defect (k : ℕ) (m : Matrix ι κ (Lam A s)) (X : κ → Lat G) (Y : Lat G) :
    ∑ p, ((base G).len m X Y - (place G hc (some p) k).len m X Y) ≤ 0 := by
  obtain ⟨_, _, _, _, T, c, f, e⟩ := exists_matrix m X Y
  simp only [e]; simpa [base, place] using G.le_mean T _ (eps_pos k) f

theorem tendsto_Len (p : Option P) (h : Local m) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) :
    Tendsto (fun k => (place G hc p k).Len m X Y) 𝒩 (𝓝 ((base G).Len m X Y)) := by
  obtain _ | p := p; · exact tendsto_const_nhds
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨X', Y', u⟩ := uniform h X Y (δ := δ / 3) (by positivity)
  obtain ⟨_, _, _, _, T, c, f, e⟩ := exists_matrix m X' Y'
  filter_upwards [Metric.tendsto_nhds.1 ((G.tendsto T p f).comp (tendsto_eps one_pos)) (δ / 3) (by positivity)] with k l
  have h1 := u (base G); have h2 := u (place G hc (some p) k)
  replace l : |(place G hc (some p) k).fn T - (base G).fn T| < δ / 3 := by simpa [place, base, Real.dist_eq] using l
  rw [e, abs_le] at h1 h2; rw [abs_lt] at l; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end Model
end GaussianFoundations.Cube.Space
