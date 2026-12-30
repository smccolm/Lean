-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Height.ConstantGauge
import GaussianModel.Foundations.Cube.RingAction

noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology Lin.Sub
open scoped ENNReal

variable {R J : Type} [Ring R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]
  {O : Subring (RealShiftAlgebra R)} {ℓ : ConstFun J (RealShiftAlgebra R)}

namespace IsLength
variable {ρ : ConstFun J R} {C : κ → J} (h : IsLength O ρ ℓ)
include h

theorem exhaust (m n k : Rows R κ) :
    Tendsto (fun b => sat ℓ C m (n ⊔ up (-b) k)) atTop (𝓝 (sat ℓ C m n)) := by
  have := h.isOrder
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => .of_forall fun b => ((h.gauge_sat C).anti ..).trans_lt hx⟩
  obtain ⟨a, ha⟩ := lt_iSup_iff.1 hx
  filter_upwards [(dom_one (up a k)).eventually O] with b hb
  have z : len ℓ C 1 = 0 := by rw [← h.sat_one, (h.gauge_sat C).zero .rfl]; rfl
  refine ha.trans_le (le_iSup_of_le a (le_trans ?_ ((h.gauge_cond C).mono (n := 1 ⊔ up a n) .rfl ?_)))
  · simp [cond, sup_assoc, h.len_null_sup z]
  · rw [up_sup]; exact RowsInSpan.rfl.inr.sup (RowsInSpan.inl (by simpa [add_comm] using hb.up (-b)))

theorem cut_rank (f : Matrix ι κ R) (g : Matrix μ κ R) {e : ℝ} (he : 0 ≤ e) :
    cut (sat ℓ C) (.span _ (rows g).1) (up e (rows f)) (rows f) + .ofReal (e * ρ g C) =
      .ofReal (e * ρ (f.fromRows g) C) := by
  have := h.isOrder
  have G := h.gauge_sat C
  rw [← h.sat_rank g e he]
  refine tendsto_nhds_unique ((G.tendsto_cut ..).add (h.exhaust _ _ (rows f ⊔ up e (rows f))))
    (tendsto_const_nhds.congr fun b => ?_)
  rw [← G.rank_eq (k := rows f ⊔ up b (rows g)) flat_sat (h.sat_rank _) _ _ he, up_sup, G.chain]
  · congr 1; rw [← flat_sat (-b)]; congr 1 <;> simp; order
  all_goals rw [rows_fromRows]
  exacts [Dom.rfl.inl.sup (Dom.rfl.inr.up b), Dom.rfl.inl.sup (dom_up b).inr]

end IsLength

variable (R J ι) in
/-- Structure for definable subspaces with fields `C`, `g`, `p`. See `Cube.Form.sub_im`. -/
structure Form where
  /-- Parameters of `Form` shared by the fields that follow. -/
  (κ μ : Type)
  [fκ : Fintype κ]
  [fμ : Fintype μ]
  /-- Field of `Form` used by `Cube.IsLength.form_le`, `Cube.Form.im`. -/
  C : κ → J
  /-- Field of `Form` used by `Cube.IsLength.form_le`, `Cube.Form.gauge`. -/
  g : Matrix μ κ R
  /-- Field of `Form` used by `Cube.IsLength.form_le`, `Cube.Form.prod`. -/
  p : Matrix ι κ R

attribute [instance] Form.fκ Form.fμ

variable {L : Lin} [Module R L.M] [Acts R L] {c : J → L.Sub Unit}

namespace Form
variable (φ : Form R J ι) (ψ : Form R J ι') (f : Matrix ι' ι R)

variable (c) in
/-- Construction for definable subspaces used in `Cube.Form.sub_im`, `Cube.Form.sub_ker`. -/
def sub : L.Sub ι := image φ.p (const (fun k => c (φ.C k)) ⊓ kernel φ.g)
/-- `⟨φ.κ, φ.μ, φ.C, φ.g, f * φ.p⟩`, as used in `Cube.Form.sub_im`, `Cube.Form.gauge_im`. -/
abbrev im : Form R J ι' := ⟨φ.κ, φ.μ, φ.C, φ.g, f * φ.p⟩
/-- `⟨φ.κ, φ.μ ⊕ ι', φ.C, φ.g.fromRows (f * φ.p), φ.p⟩`, as used in `Cube.Form.sub_ker`. -/
abbrev ker : Form R J ι := ⟨φ.κ, φ.μ ⊕ ι', φ.C, φ.g.fromRows (f * φ.p), φ.p⟩
/-- Construction for definable subspaces used in `Cube.Form.sub_prod`. -/
abbrev prod : Form R J (ι ⊕ ι') :=
  ⟨φ.κ ⊕ ψ.κ, φ.μ ⊕ ψ.μ, Sum.elim φ.C ψ.C, fromBlocks φ.g 0 0 ψ.g, fromBlocks φ.p 0 0 ψ.p⟩

theorem sub_im : (φ.im f).sub c = image f (φ.sub c) := (image_image ..).symm
theorem sub_ker : (φ.ker f).sub c = φ.sub c ⊓ kernel f := by
  have (a : φ.μ → L.M) (b : ι' → L.M) : Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff]
  ext; simp only [sub, mem_image, mem_inf, mem_preimage, act_fromRows, act_mul]; aesop
theorem sub_prod : (φ.prod ψ).sub c = (φ.sub c).prod (ψ.sub c) := by
  ext; simp [sub, ← fromRows_fromCols_eq_fromBlocks, funext_iff]
  exact ⟨fun ⟨x, h⟩ => ⟨⟨fun k => x (.inl k), by tauto⟩, fun k => x (.inr k), by tauto⟩,
    fun ⟨⟨x, h⟩, y, h'⟩ => ⟨Sum.elim x y, by simp; tauto⟩⟩

variable (ℓ) in
/-- Construction for definable subspaces used in `Cube.Form.gauge_im`, `Cube.Form.le_gauge`. -/
def gauge : GaugeFun R ι := fun m n =>
  cut (sat ℓ φ.C) (.span _ (rows φ.g).1) (m.map (lin φ.p)) (n.map (lin φ.p))

theorem gauge_im (m n) : (φ.im f).gauge ℓ m n = φ.gauge ℓ (m.map (lin f)) (n.map (lin f)) := by simp [gauge]

end Form

variable (R c) in
/-- `∃ φ : Form R J ι, φ.sub c = Y`, as used in `Cube.IsLength.rank`, `Cube.IsLength.ne_top`. -/
def IsDefinableSubspace (Y : L.Sub ι) : Prop := ∃ φ : Form R J ι, φ.sub c = Y

namespace IsDefinableSubspace
variable {Y : L.Sub ι} {Z : L.Sub ι'}

theorem image (h : IsDefinableSubspace R c Y) (f : Matrix ι' ι R) : IsDefinableSubspace R c (image f Y) := by
  obtain ⟨φ, rfl⟩ := h; exact ⟨_, φ.sub_im f⟩
theorem ker (h : IsDefinableSubspace R c Y) (f : Matrix ι' ι R) : IsDefinableSubspace R c (Y ⊓ kernel f) := by
  obtain ⟨φ, rfl⟩ := h; exact ⟨_, φ.sub_ker f⟩
theorem prod (h : IsDefinableSubspace R c Y) (h' : IsDefinableSubspace R c Z) : IsDefinableSubspace R c (Y.prod Z) := by
  obtain ⟨φ, rfl⟩ := h; obtain ⟨ψ, rfl⟩ := h'; exact ⟨_, φ.sub_prod ψ⟩
theorem const (C : ι → J) : IsDefinableSubspace R c (const fun k => c (C k)) := by
  classical exact ⟨⟨ι, ι, C, 0, 1⟩, by ext; simp [Form.sub]⟩

end IsDefinableSubspace

variable (c ℓ) in
/-- Construction for definable subspaces used in `Cube.gauge_map`, `Cube.gauge_mono`. -/
def gauge (Y : L.Sub ι) : GaugeFun R ι := fun m n => ⨆ φ : {φ : Form R J ι // φ.sub c ≤ Y}, φ.1.gauge ℓ m n

theorem Form.le_gauge {Y : L.Sub ι} (φ : Form R J ι) (h : φ.sub c ≤ Y) : φ.gauge ℓ ≤ Cube.gauge ℓ c Y :=
  fun _ _ => le_iSup_of_le ⟨φ, h⟩ le_rfl

theorem gauge_mono {Y Z : L.Sub ι} (h : Y ≤ Z) : gauge ℓ c Y ≤ gauge ℓ c Z :=
  fun _ _ => iSup_le fun φ => φ.1.le_gauge (φ.2.trans h) _ _

theorem gauge_map {Y : L.Sub ι} {Z : L.Sub ι'} {f : Matrix ι' ι R} (h : ∀ x ∈ Y, act f x ∈ Z) (m n) :
    gauge ℓ c Y (Rows.map (lin f) m) (Rows.map (lin f) n) ≤ gauge ℓ c Z m n :=
  iSup_le fun φ => (φ.1.gauge_im f m n).ge.trans <| Form.le_gauge _
    (by rw [Form.sub_im]; rintro _ ⟨x, hx, rfl⟩; exact h x (φ.2 hx)) _ _

theorem flat_gauge {Y : L.Sub ι} : Flat (gauge ℓ c Y) := fun e m n =>
  iSup_congr fun φ => by simp only [Form.gauge, map_up, IsLength.flat_sat.cut _ e]

variable [Ranked L]

variable (R c) in
/-- Construction for definable subspaces used in `Cube.IsLength.rank`, `Cube.IsLength.ne_top`. -/
abbrev ranks : ConstFun J R := fun _ _ _ _ f C => rk (image f (const fun k => c (C k)))

/-- `(fromRows 1 (sh R (-B) • lift f)).vecMulLinear`, as used in `Cube.IsLength.graph_le`, `Cube.map_fst_graph`. -/
def graphMap [DecidableEq ι] (f : Matrix ι' ι R) (B : ℝ) : Row R (ι ⊕ ι') →ₗ[RealShiftAlgebra R] Row R ι :=
  (fromRows 1 (sh R (-B) • lift f)).vecMulLinear

omit [Fintype ι] [Fintype μ] in
theorem mul_sh_smul (a : Matrix ι κ (RealShiftAlgebra R)) (b : Matrix κ μ (RealShiftAlgebra R)) (e : ℝ) :
    a * (sh R e • b) = sh R e • (a * b) := by
  funext i k; simp [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, sh_comm e (a _ _)]

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ] in
theorem lift_fromBlocks (f : Matrix ι κ R) (g : Matrix ι' μ R) :
    lift (fromBlocks f 0 0 g) = fromBlocks (lift f) 0 0 (lift g) := by simp [lift, fromBlocks_map]

namespace IsLength
variable (h : IsLength O (ranks R c) ℓ) {Y : L.Sub ι}
include h

theorem form_gauge (φ : Form R J ι) : IsGauge O (φ.gauge ℓ) := ((h.gauge_sat _).cut _).map _

theorem form_rank (φ : Form R J ι) (f : Matrix ι' ι R) {e : ℝ} (he : 0 ≤ e) :
    φ.gauge ℓ (up e (rows f)) (rows f) = .ofReal (e * rk (image f (φ.sub c))) := by
  have t := h.cut_rank (C := φ.C) (f * φ.p) φ.g he
  have r : ranks R c ((f * φ.p).fromRows φ.g) φ.C = rk (image f (φ.sub c)) + ranks R c φ.g φ.C := by
    unfold ranks Form.sub
    generalize const (fun k => c (φ.C k)) = X
    rw [← rk_exact .snd, ← rk_map_eq (f := .fst) (X := _ ⊓ _) (by aesop)]
    congr 2 <;> ext <;> aesop
  rw [r, mul_add, ENNReal.ofReal_add (mul_nonneg he (rk_nonneg _)) (mul_nonneg he (rk_nonneg _)),
    ENNReal.add_left_inj (by simp)] at t
  simpa [Form.gauge] using t

theorem form_le {φ : Form R J ι} {ψ : Form R J ι'} (a : Matrix ψ.κ φ.κ (RealShiftAlgebra R)) (t : Matrix ι' ι (RealShiftAlgebra R))
    (u : Matrix ψ.μ φ.μ (RealShiftAlgebra R)) (ha : Plain a ψ.C φ.C) (hp : lift ψ.p * a = t * lift φ.p)
    (hg : lift ψ.g * a = u * lift φ.g) (m n : Rows R ι') :
    φ.gauge ℓ (m.map t.vecMulLinear) (n.map t.vecMulLinear) ≤ ψ.gauge ℓ m n := by
  have e (m : Rows R ι') : (m.map t.vecMulLinear).map (lin φ.p) = (m.map (lin ψ.p)).map a.vecMulLinear := by
    simp only [Rows.map_map]; congr 1; exact LinearMap.ext fun x => by simp [lin_apply, hp]
  refine le_cut fun k (hk : Dom k _) => (cut_le _ ((hk.map a.vecMulLinear).trans ?_)).trans ?_
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (congrFun hg i) (lin_mem φ.g (u i))
  · rw [e, e, ← Rows.map_sup]; exact h.sat_map ha ..

theorem exists_ge (φ ψ : {φ : Form R J ι // φ.sub c ≤ Y}) :
    ∃ χ : {φ : Form R J ι // φ.sub c ≤ Y}, φ.1.gauge ℓ ≤ χ.1.gauge ℓ ∧ ψ.1.gauge ℓ ≤ χ.1.gauge ℓ := by
  classical
  have one (m : Rows R ι) : m.map (1 : Matrix ι ι (RealShiftAlgebra R)).vecMulLinear = m := by ext; simp
  have l : lift (fromCols 1 1 : Matrix ι (ι ⊕ ι) R) = fromCols 1 1 := by
    rw [lift, fromCols_map]; exact congrArg₂ _ lift_one lift_one
  refine ⟨⟨(φ.1.prod ψ.1).im (fromCols 1 1), ?_⟩, fun m n => ?_, fun m n => ?_⟩
  · rw [Form.sub_im, Form.sub_prod]; rintro _ ⟨x, hx, rfl⟩
    simpa using add_mem (φ.2 (mem_prod.1 hx).1) (ψ.2 (mem_prod.1 hx).2)
  · refine le_trans (by rw [one, one]) (h.form_le (φ := φ.1) (fromRows 1 0) 1 (fromRows 1 0) ?_
      (by simp only [lift_mul, l, lift_fromBlocks]; simp [Matrix.mul_assoc, fromBlocks_mul_fromRows, fromCols_mul_fromRows])
      (by simp [lift_fromBlocks, fromBlocks_mul_fromRows]) m n)
    rintro (k | k) k'; swap; exact .inl rfl
    obtain rfl | e := eq_or_ne k k'
    exacts [.inr ⟨rfl, 0, by simp⟩, .inl (by simp [e])]
  · refine le_trans (by rw [one, one]) (h.form_le (φ := ψ.1) (fromRows 0 1) 1 (fromRows 0 1) ?_
      (by simp only [lift_mul, l, lift_fromBlocks]; simp [Matrix.mul_assoc, fromBlocks_mul_fromRows, fromCols_mul_fromRows])
      (by simp [lift_fromBlocks, fromBlocks_mul_fromRows]) m n)
    rintro (k | k) k'; exact .inl rfl
    obtain rfl | e := eq_or_ne k k'
    exacts [.inr ⟨rfl, 0, by simp⟩, .inl (by simp [e])]

theorem isGauge (Y : L.Sub ι) : IsGauge O (gauge ℓ c Y) where
  zero l := by simp [gauge, (h.form_gauge _).zero l]
  anti m n n' := iSup_mono fun φ => (h.form_gauge _).anti ..
  chain m m' n := by
    unfold gauge
    rw [ENNReal.iSup_add_iSup fun φ ψ => (h.exists_ge φ ψ).imp fun _ l => add_le_add (l.1 _ _) (l.2 _ _)]
    simp only [(h.form_gauge _).chain]

theorem rank (d : IsDefinableSubspace R c Y) (f : Matrix ι' ι R) {k : Rows R ι} (d1 : Dom k (rows f)) (d2 : Dom (rows f) k)
    {e : ℝ} (he : 0 ≤ e) : gauge ℓ c Y (up e k) k = .ofReal (e * rk (image f Y)) := by
  have := h.isOrder
  refine (h.isGauge Y).rank_eq flat_gauge (fun e he => le_antisymm (iSup_le fun φ => ?_) ?_) d1 d2 he
  · rw [h.form_rank _ _ he]; gcongr; exact AddSubgroup.map_mono (K := (φ.1.sub c).group) φ.2
  · obtain ⟨φ, rfl⟩ := d; rw [← h.form_rank _ _ he]; exact φ.le_gauge le_rfl _ _

theorem rank_full (d : IsDefinableSubspace R c Y) {k : Rows R ι} (d2 : Dom 1 k) {e : ℝ} (he : 0 ≤ e) :
    gauge ℓ c Y (up e k) k = .ofReal (e * rk Y) := by
  classical simpa using h.rank d (1 : Matrix ι ι R) (k := k) (by simp [dom_one]) (by simpa) he

theorem ne_top (d : IsDefinableSubspace R c Y) {m n : Rows R ι} (d2 : Dom 1 n) : gauge ℓ c Y m n ≠ ⊤ := by
  have := h.isOrder
  obtain ⟨e, l, he⟩ := ((((dom_one m).trans d2).eventually O).and (eventually_ge_atTop 0)).exists
  exact ne_top_of_le_ne_top (by simp [h.rank_full d d2 he]) ((h.isGauge Y).mono l .rfl)

theorem iInf_le_ker (d : IsDefinableSubspace R c Y) (f : Matrix ι' ι R) (m : Rows R ι) {n : Rows R ι} (d2 : Dom 1 n) :
    ⨅ b, gauge ℓ c Y m (n ⊔ up b (rows f)) ≤ gauge ℓ c (Y ⊓ kernel f) m n := by
  classical
  have := h.isOrder
  obtain ⟨φ, rfl⟩ := id d
  refine le_trans (le_cut fun k (hk : Dom k _) => ?_) ((φ.ker f).le_gauge (φ.sub_ker f).le m n)
  obtain ⟨b, hb⟩ := (hk.eventually O).exists
  have d3 : Dom 1 (n ⊔ up b (rows f)) := d2.inl
  obtain ⟨e, l, he⟩ := ((((dom_one m).trans d3).eventually O).and (eventually_ge_atTop 0)).exists
  have r := (h.form_gauge φ).rank_eq (k := n ⊔ up b (rows f))
    (fun e m n => by simp only [Form.gauge, map_up, flat_sat.cut _ e])
    (fun e he => h.form_rank φ (1 : Matrix ι ι R) he) (by simp [dom_one]) (by simpa) he
  refine iInf_le_of_le b ?_
  rw [((h.isGauge _).count (h.form_gauge φ) (φ.le_gauge le_rfl) l
    (by rw [r, h.rank_full d d3 he, image_one]) (by rw [r]; simp)).1]
  refine (cut_le _ (Dom.rfl.up b)).trans ((h.gauge_sat _).mono .rfl ((RowsInSpan.rfl.sup_sup hb).trans (.of_le ?_)))
  simp only [rows_fromRows, up_sup, Rows.map_sup, map_up, rows_map_lin]; order

theorem graph_le [DecidableEq ι] (f : Matrix ι' ι R) {B : ℝ} (hB : 0 ≤ B) (m n : Rows R (ι ⊕ ι')) :
    gauge ℓ c Y (m.map (graphMap f B)) (n.map (graphMap f B)) ≤ gauge ℓ c (Y.prod (image f Y)) m n := by
  classical
  have e (m : Rows R (ι ⊕ ι')) :
      up (-B) (m.map (graphMap f B)) = m.map (fromRows (sh R B • 1) (lift f)).vecMulLinear := by
    simp only [up, Rows.map_map]; congr 1
    refine LinearMap.ext fun x => ?_
    refine (congrFun (mul_sh_smul (.of fun _ : Unit => x) _ _) ()).symm.trans (congrArg (x ᵥ* ·) ?_)
    funext i k; cases i <;> simp [← mul_assoc, ← sh_add]
  rw [← flat_gauge (-B), e, e]
  refine iSup_le fun φ => le_trans (h.form_le (ψ := φ.1.prod (φ.1.im f)) (fromRows (sh R B • 1) 1) _
    (fromRows (sh R B • 1) 1) ?_ ?_ ?_ m n) (Form.le_gauge _ ?_ m n)
  · rintro (k | k) k' <;> obtain rfl | e := eq_or_ne k k'
    exacts [.inr ⟨rfl, B, by simpa⟩, .inl (by simp [e]), .inr ⟨rfl, 0, by simp⟩, .inl (by simp [e])]
  iterate 2 simp [lift_fromBlocks, fromBlocks_mul_fromRows, mul_sh_smul, lift_mul]
  rw [Form.sub_prod, Form.sub_im]
  exact fun x ⟨a, y, b, e⟩ => ⟨φ.2 a, y, φ.2 b, e⟩

end IsLength
end GaussianFoundations.Cube
