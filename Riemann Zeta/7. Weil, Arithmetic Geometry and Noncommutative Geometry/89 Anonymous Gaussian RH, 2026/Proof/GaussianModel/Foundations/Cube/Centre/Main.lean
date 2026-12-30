-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Centre.Layer
import GaussianModel.Foundations.Cube.Centre.ConstantLengths
import GaussianModel.Foundations.Cube.Centre.ViewFromLattice

noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Topology GaussianFoundations.Cost CubeVolumes Space.Lat Model Layer MeasureTheory
open scoped symmDiff

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {G : Volumes s Φ v C D}

instance : Module (Op A s) (Univ (Lam A s)) := .compHom (R := Lam A s) _ (θ (A := A) (s := s))

instance : Unbounded (𝒩₂ : Filter (ℕ × ℕ)) :=
  ⟨Prod.fst, fun t h => show ∀ᶠ k : ℕ in 𝒩, ∀ᶠ _ : ℕ in 𝒩, k ∈ t from Eventually.mono (𝒩_le h) fun _ h => .of_forall fun _ => h⟩

namespace Centre
variable (c : Centre G) (i : ℕ × ℕ)

/-- Construction for centre used in `Cube.Space.Centre.lift_top_layer`, `Cube.Space.Centre.app_eq`. -/
def layer : Layer (Op A s) (Univ (Lam A s)) where
  M := ⟨((c.M.1 i.2).on (base G).spot).toAddSubmonoid, fun r _ => c.θ_mem i.2 r⟩
  N := ⟨((tw (eps i.1) (c.M.1 i.2)).on (base G).spot).toAddSubmonoid, by
    rintro r _ ⟨x, h, rfl⟩
    exact ⟨_, c.θ_mem i.2 r h, show shift A s (eps i.1) • θ r • x = θ r • shift A s (eps i.1) • x by rw [smul_smul, smul_smul, shift_comm _ (θ r)]⟩⟩
  le _ h := tw_le (c.M.1 i.2) (eps_pos _).le _ h

omit [Fintype ι] in
omit [Fintype s] in
theorem lift_top : (c.layer i).lift ⊤ = sum (fun _ : ι => c.M.1 i.2) (base G).spot := by ext; rw [mem_lift_top, mem_box]; rfl
omit [Fintype ι] in
omit [Fintype s] in
theorem lift_bot : (c.layer i).lift ⊥ = sum (fun _ : ι => tw (eps i.1) (c.M.1 i.2)) (base G).spot := by ext; rw [mem_lift_bot, mem_box]; rfl

omit [Fintype ι] in
omit [Fintype s] in
theorem lift_map' (f : Matrix ι κ (Op A s)) (X) : (c.layer i).lift (.map (Cube.act f) X) =
    ((c.layer i).lift X).map (act (f.map θ)) ⊔ sum (fun _ => tw (eps i.1) (c.M.1 i.2)) (base G).spot := by rw [lift_map, lift_bot]; rfl

omit [Fintype ι] in
omit [Fintype s] in
theorem lift_comap' (f : Matrix ι κ (Op A s)) (X) : (c.layer i).lift (.comap (Cube.act f) X) =
    sum (fun _ => c.M.1 i.2) (base G).spot ⊓ ((c.layer i).lift X).comap (act (f.map θ)) := by rw [lift_comap, lift_top]; rfl

omit [Fintype ι] in
omit [Fintype s] in
theorem app_eq (f : Mat κ ι) : f.app = Cube.act (M := (c.layer i).W) (ofMat (Op A s) f) := AddMonoidHom.ext (by simp)

/-- Construction for centre used in `Cube.Space.Centre.rank_eq`, `Cube.Space.Centre.mem_top`. -/
def lin : Lin where
  M := (c.layer i).W
  IsSub X := ((base G).spot.order s).IsLat ((c.layer i).lift X)
  top {ι} _ := by have := Fintype.ofFinite ι; rw [lift_top]; exact isLat _ _
  inf {ι} _ _ _ h h' := by have := Fintype.ofFinite ι; rw [Layer.lift_inf]; exact h.inf h'
  map {ι κ} _ _ f _ h := by have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; rw [app_eq, lift_map']; exact h.push (isLat _ _) _
  comap {ι κ} _ _ f _ h := by
    have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; rw [app_eq, lift_comap']; exact (isLat _ _).pull h (Spot.clear _ (θ_local _))

instance : Module (Op A s) (c.lin i).M := inferInstanceAs (Module _ (c.layer i).W)

instance : Acts (Op A s) (c.lin i) where
  graph r := by
    let f : Matrix Unit (Unit ⊕ Unit) (Op A s) := .of fun _ => Sum.elim (fun _ => r) fun _ => -1
    have h : ((base G).spot.order s).IsLat ((c.layer i).lift (.comap (Cube.act f) ⊥)) := by
      rw [lift_comap', lift_bot]; exact (isLat _ _).pull (isLat _ _) (Spot.clear _ (θ_local _))
    exact ⟨⟨.comap (Cube.act f) ⊥, h⟩, fun x => by simp [f, funext_iff, Cube.act_apply, add_neg_eq_zero]⟩

/-- Construction for centre used in `Cube.Space.Centre.size_top`, `Cube.Space.Centre.size_exact`. -/
def size (X : AddSubgroup (ι → (c.layer i).W)) : ℝ :=
  (base G).measure.vol ((c.layer i).lift X) - (base G).measure.vol (sum (fun _ : ι => tw (eps i.1) (c.M.1 i.2)) (base G).spot)

omit [Fintype s] in
theorem size_exact (f : Mat κ ι) (X : AddSubgroup (κ → (c.layer i).W)) (h : ((base G).spot.order s).IsLat ((c.layer i).lift X)) :
    c.size i (X ⊓ .comap f.app ⊥) + c.size i (X.map f.app) = c.size i X := by
  unfold size
  rw [app_eq, lift_map', Layer.lift_inf, lift_comap', ← inf_assoc, ← lift_top, ← Layer.lift_inf, inf_top_eq, lift_bot]
  have l := isLat (fun _ : ι => tw (eps i.1) (c.M.1 i.2)) (base G).spot
  linarith [(base G).measure.vol_exact h l _ (h.pull l (Spot.clear _ (θ_local (ofMat (Op A s) f)))).thick]

omit [Fintype s] in
theorem size_top : c.size i (⊤ : AddSubgroup (Unit → _)) = eps i.1 := by rw [size, lift_top, vol_one, vol_one]; simp

/-- Construction for centre used in `Cube.Space.Centre.rank_eq`, `Cube.Space.Centre.rank_top`. -/
def prerank : Prerank (c.lin i) where
  rank {ι} _ X := letI := Fintype.ofFinite ι; c.size i X.group / eps i.1
  top := (div_eq_one_iff_eq (eps_pos _).ne').2 (by rw [Subsingleton.elim (Fintype.ofFinite Unit) PUnit.fintype]; exact c.size_top i)
  exact {ι κ} _ _ f X := by
    let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
    rw [← add_div]; exact congrArg (· / _) (c.size_exact i f X.group X.isSub)
  mono {ι} _ X Y h := by
    let _ := Fintype.ofFinite ι
    exact div_le_div_of_nonneg_right (sub_le_sub_right (Measure.vol_mono _ X.isSub Y.isSub (Layer.lift_mono h)) _) (eps_pos _).le

omit [Fintype s] in
theorem rank_eq (X : (c.lin i).Sub ι) : (c.prerank i).rank X = c.size i X.group / eps i.1 := by
  exact congrArg (fun F : Fintype ι => (letI := F; c.size i X.group) / eps i.1) (Subsingleton.elim (Fintype.ofFinite ι) _)

omit [Fintype κ] in
omit [Fintype s] in
theorem lift_top_layer (X : κ → Lat G) : (c.layer i).lift ((c.layer i).down (sum X (base G).spot)) =
    sum (fun k => X k ⊓ c.M.1 i.2 ⊔ tw (eps i.1) (c.M.1 i.2)) (base G).spot := by
  rw [lift_down, lift_top, lift_bot, ← box_inf, ← box_sup]; rfl

/-- Construction for centre used in `Cube.Space.Centre.mem_top`, `Cube.Space.Centre.top_sup`. -/
def top (X : Lat G) : (c.lin i).Sub Unit :=
  ⟨(c.layer i).down (sum (fun _ => X) (base G).spot), show ((base G).spot.order s).IsLat _ from c.lift_top_layer i (fun _ : Unit => X) ▸ isLat _ _⟩

omit [Fintype s] in
theorem mem_top {X : Lat G} {x : Unit → (c.lin i).M} : x ∈ c.top i X ↔ ∃ y : (c.layer i).M, y.1 ∈ X.on (base G).spot ∧ (c.layer i).q y = x () :=
  ⟨fun ⟨y, h, e⟩ => ⟨y (), mem_box.1 h (), congrFun e ()⟩, fun ⟨y, h, e⟩ => ⟨fun _ => y, mem_box.2 fun _ => h, funext fun _ => e⟩⟩

omit [Fintype s] in
theorem rank_top (X : Lat G) : (c.prerank i).rank (c.top i X) = (ex (tw (-eps i.1) X) (c.M.1 i.2) - ex X (c.M.1 i.2)) / eps i.1 := by
  rw [rank_eq, ← ex_tw_right]; congr 1
  refine (show c.size i ((c.layer i).down (sum (fun _ : Unit => X) (base G).spot)) = _ from ?_)
  rw [size, lift_top_layer, vol_one, vol_one, ← ex]; simp [ex_eq, inf_assoc, tw_le _ (eps_pos i.1).le]

omit [Fintype s] in
theorem rank_image (f : Matrix ι κ (Op A s)) (X : κ → c.J) : (c.prerank i).rank (image f (const fun k => c.top i ((X k).1.1 i.2))) =
    c.approx none (f.map (AddMonoidAlgebra.single (-1))) X i.1 i.2 / eps i.1 := by
  have e : (const fun k => c.top i ((X k).1.1 i.2)).group = (c.layer i).down (sum (fun k => (X k).1.1 i.2) (base G).spot) := by
    ext x; rw [Lin.Sub.mem_group, mem_const]; simp only [mem_top, Classical.skolem]
    exact ⟨fun ⟨y, h⟩ => ⟨y, mem_box.2 fun k => (h k).1, funext fun k => (h k).2⟩, fun ⟨y, h, e⟩ => ⟨y, fun k => ⟨mem_box.1 h k, congrFun e k⟩⟩⟩
  have l := c.lift_map' i f ⊥
  rw [AddSubgroup.map_bot, lift_bot, lift_bot] at l
  rw [rank_eq]; congr 1
  refine (congrArg (fun Y : AddSubgroup (κ → (c.layer i).W) => c.size i (Y.map (Cube.act f))) e).trans ?_
  have m k : (X k).1.1 i.2 ⊓ c.M.1 i.2 = (X k).1.1 i.2 := inf_eq_left.2 ((X k).2 i.2)
  rw [size, lift_map', lift_top_layer]; simp only [m]
  rw [show sum (fun k => (X k).1.1 i.2 ⊔ tw (eps i.1) (c.M.1 i.2)) _ = sum (fun k => (X k).1.1 i.2) _ ⊔ sum (fun _ => tw (eps i.1) (c.M.1 i.2)) _ from box_sup ..,
    AddSubgroup.map_sup, sup_assoc, ← l, ← len, approx, map_single, place, len_eq _ (θ_local f), len_eq _ ((θ_local f).shift _)]
  congr 2; ext x; simp only [mem_kept, mem_tw, act_smul, mul_neg_one, Pi.smul_apply]

omit [Fintype s] in
theorem top_sup {X Y : Lat G} (h : X ≤ c.M.1 i.2) (h' : Y ≤ c.M.1 i.2) : c.top i (X ⊔ Y) = c.top i X ⊔ c.top i Y := by
  have m {X Y : Lat G} (h : X ≤ Y) : c.top i X ≤ c.top i Y := fun _ hx => (c.mem_top i).2 (((c.mem_top i).1 hx).imp fun _ g => ⟨h _ g.1, g.2⟩)
  refine le_antisymm (fun x hx => ?_) (sup_le (m le_sup_left) (m le_sup_right))
  obtain ⟨y, hy, e⟩ := (c.mem_top i).1 hx; obtain ⟨a, ha, b, hb, g⟩ := AddSubgroup.mem_sup.1 hy
  exact Lin.Sub.mem_sup.2 ⟨fun _ => (c.layer i).q ⟨a, h _ ha⟩, (c.mem_top i).2 ⟨⟨a, h _ ha⟩, ha, rfl⟩,
    fun _ => (c.layer i).q ⟨b, h' _ hb⟩, (c.mem_top i).2 ⟨⟨b, h' _ hb⟩, hb, rfl⟩,
    funext fun _ => ((c.layer i).q.map_add _ _).symm.trans ((congrArg _ (Subtype.ext g)).trans e)⟩

end Centre

theorem _root_.GaussianFoundations.Cube.Volumes.fibre (G : Volumes s Φ v C D) (hc : Φ.Covers v) (hD : 0 < D) : Nonempty (Fibre s Φ v C D) := by
  obtain ⟨Q, M, hQ, mid, hM, eq⟩ := exists_cube G fun Z => by
    obtain rfl | h := eq_or_ne Z ∅
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun e h =>
        (latticeVolume_merge_nonneg _ _).antisymm ((volume_mono₂ (merge_anti _ h)).trans vl_merge_empty.le))
    · exact tendsto_of_integrable (fun _ _ h => volume_mono₂ (merge_anti _ h)) (latticeVolume_merge_nonneg Z)
        (Integrable.of_integral_ne_zero (by simp [latticeVolume_merge, G.euclid, hD.ne', h]))
  let c : Centre G := ⟨M, hM, hc⟩
  obtain ⟨L, _, _, _, _, lim, h1, h2, h3, h4, h5⟩ := exists_limit (R := Op A s) 𝒩₂ c.lin c.prerank
  let W : View (L.Sub Unit) M :=
    { top X := lim fun i => c.top i (X.1 i.2)
      top_inf X := congrArg lim <| funext fun i => Lin.Sub.ext fun x => by
        simp only [Centre.mem_top]; exact exists_congr fun y => and_congr_left' (and_iff_left y.2)
      top_sup h h' := (congrArg lim (funext fun i => c.top_sup i (h i.2) (h' i.2))).trans (h2 _ _)
      one := by simp
      tendsto X := by
        have t := tendsto_ultra (U := 𝒩) (f := fun k => (ex (tw (-eps k) X) M - ex X M) / eps k) 0 1 <| .of_forall fun k => by
          have l := le_tw X (neg_nonpos.2 (eps_pos k).le)
          refine ⟨div_nonneg (sub_nonneg.2 (ex_mono l le_rfl)) (eps_pos k).le, (div_le_one (eps_pos k)).2 ?_⟩
          linarith [ex_triangle (tw (-eps k) X) X M, ex_swap X (tw (-eps k) X), ex_of_le l, volume_twist₂ (-eps k) X]
        rw [tendsto_nhds_unique (h3 _) ((tendsto_twice (fun k => ((tendsto_ex (tw (-eps k) X) M).sub (tendsto_ex X M)).div_const (eps k)) t).congr
          fun i => (c.rank_top i (X.1 i.2)).symm)]
        simpa using tendsto_slope (convex_ex X M) (by simpa using t) }
  obtain ⟨y, hy, mean, opp, norm, pair, tail⟩ := W.cube Q (fun Z a => G.vol (mergeRow A Z a)) hD hQ G.euclid mid
  have ρ : c.ρ = @fun ι κ (_ : Fintype ι) (_ : Fintype κ) (f : Matrix ι κ (Op A s)) (X : κ → c.J) => rk (image f (const fun k => W.top (X k).1)) := by
    funext ι κ _ _ f X
    exact tendsto_nhds_unique (c.tendsto_approx ..) ((h5 f fun k i => c.top i ((X k).1.1 i.2)).congr fun i => c.rank_image i f X)
  refine ⟨{ L, y, mean, norm, pair, opposite := opp, J := c.J, c := fun X => W.top X.1, lengths := ρ ▸ c.lengths
            tail := fun Z Z' a h ha => ?_, equivariant := fun a g Z Z' h t => ?_, top_mem := ⟨⟨M, le_rfl⟩, ?_⟩
            step_mem := fun Z t => ⟨⟨tw t (Q Z) ⊓ M, inf_le_right⟩, (W.top_inf _).trans (hy Z t).symm⟩ }⟩
  · obtain ⟨x, e⟩ := Finset.card_eq_one.1 h
    exact (tail Z Z' a).trans (e ▸ G.tail x a ha)
  · rw [hy, hy]; refine h4 _ _ _ fun i x hx => ?_
    obtain ⟨z, hz, e⟩ := (c.mem_top i).1 hx
    refine (c.mem_top i).2 ⟨(MonoidAlgebra.single g a : Op A s) • z, ?_, by rw [map_smul, e]; rfl⟩
    change θ (MonoidAlgebra.single g a : Op A s) • z.1 ∈ _
    rw [θ_single]; exact ((eq g Z Z' i.2 h).tw t).smul_mem (small_zero a (by simp)) hz
  · refine (congrArg lim (funext fun i => top_le_iff.1 fun x _ => ?_)).trans h1
    obtain ⟨z, e⟩ := (c.layer i).q_surjective x
    exact (c.mem_top i).2 ⟨z (), (z ()).2, congrFun e ()⟩

end GaussianFoundations.Cube.Space
