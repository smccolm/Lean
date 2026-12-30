-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.Nakayama
import GaussianModel.Foundations.MovingDivisors.Sheaf
import GaussianModel.Foundations.MovingDivisors.Vanishing
import GaussianModel.Foundations.RiemannRoch.Basic

noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ι κ : Type} [Finite ι] [Finite κ] {J J' : L.Place → ℝ} {ε : ℝ}

/-- `(Mat.pull (·, ())).comp (f.right (Fin k))`, as used in `Boxes.left_map_out`, `Boxes.left_le_comap_out`. -/
def out (k : ℕ) (f : Mat κ Unit) : Mat (Fin k × κ) (Fin k) := (Mat.pull (·, ())).comp (f.right (Fin k))

omit [World L] [Sheaves L] [Places L] in
theorem left_map_out (k) (f : Mat κ Unit) (X : L.Sub (Fin k × κ)) : (X.map (out k f)).left Unit = X.map (f.right (Fin k)) := by
  ext; simp [out, funext_iff, Unique.forall_iff]

omit [World L] [Sheaves L] [Places L] in
theorem left_le_comap_out (k) (f : Mat κ Unit) (N : L.Sub (Fin k)) : N.left κ ≤ N.comap (out k f) := fun x m => by
  simpa [out] using mem_left.1 (Lin.Sub.mem_comap.1 (left_le_comap N f m)) ()

/-- Structure for sheaves on square with fields including `κ`, `f`, `Y`, `B`. See `Boxes.Square.dom`. -/
structure Square (c : Curve L Z) where
  /-- Field of `Square` used by `Boxes.Square.dom`, `Boxes.Square.alg_gens`. -/
  κ : Type
  [finite : Finite κ]
  /-- Field of `Square` used by `Boxes.Square.eventually_apply_sections`, `Boxes.Square.excessMod_sections_le`. -/
  f : Mat κ Unit
  /-- Field of `Square` used by `Boxes.Square.dom`, `Boxes.Square.apply_gens`. -/
  Y : L.Sub κ
  /-- Field of `Square` used by `Boxes.Square.dom`, `Boxes.Square.apply_gens`. -/
  B : L.Sub κ
  reg : c.Reg Y
  bdl : Bdl Y
  alg : c.Alg B
  offY : On c.σ.sitesᶜ Y
  offB : On c.σ.sitesᶜ B

namespace Square
attribute [instance] finite
variable (P : Square c)

/-- `(sheaf (P.Y ⊓ y P.B)).map P.f`, as used in `Boxes.Square.dom_slice`, `Boxes.Presents.exists_square`. -/
def slice (y : c.Point) : L.Sheaf Unit := (sheaf (P.Y ⊓ y P.B)).map P.f

/-- `c.σ.Γ k (sheaf P.Y) ⊓ P.B.right (Fin k)`, as used in `Boxes.Square.alg_gens`, `Boxes.Square.apply_gens`. -/
def gens (k : ℕ) : L.Sub (Fin k × P.κ) := c.σ.Γ k (sheaf P.Y) ⊓ P.B.right (Fin k)

/-- `(P.gens k).map (out k P.f)`, as used in `Boxes.Square.eventually_apply_sections`, `Boxes.Approach.upper`. -/
def secs (k : ℕ) : L.Sub (Fin k) := (P.gens k).map (out k P.f)

theorem dom (y : c.Point) : c.σ.Dom (sheaf (P.Y ⊓ y P.B)) :=
  c.σ.dom_sheaf (c.Reg.inf P.reg (Constants.regular_const (y.const _))) ((On _).inf P.offY (y.on P.offB))

theorem dom_slice (y : c.Point) : c.σ.Dom (P.slice y) := c.σ.Dom.map (P.dom y)
theorem alg_gens (k) : c.Alg (P.gens k) := c.Alg.inf (c.alg_of_const (c.σ.const_Γ ..)) (c.Alg.right P.alg)

theorem apply_gens : ∀ᶠ y : c.Point in c.generic, ∀ k, y.Dom (P.gens k) ∧ y (P.gens k) = c.σ.Γ k (sheaf (P.Y ⊓ y P.B)) := by
  refine eventually_countable_forall.2 fun k => ?_
  filter_upwards [c.eventually_dom P.alg, c.eventually_dom (c.alg_of_const (c.σ.const_Γ k (sheaf P.Y)))] with y b g
  refine ⟨y.Dom.inf g (y.Dom.right b), ?_⟩
  rw [gens, y.emb.map_inf g (y.Dom.right b), y.emb.map_right b, y.map_const (c.σ.const_Γ ..), sheaf_inf P.bdl (y.isBundle_point_apply _),
    c.σ.Γ_inf_const (c.σ.dom_sheaf P.reg P.offY) (y.const _) (y.on P.offB)]

theorem eventually_apply_sections : ∀ᶠ y : c.Point in c.generic, ∀ k, y.Dom (P.secs k) ∧
    (y (P.secs k)).left Unit = (c.σ.Γ k (sheaf (P.Y ⊓ y P.B))).map (P.f.right (Fin k)) :=
  P.apply_gens.mono fun y h k => ⟨y.Dom.map (h k).1, by rw [secs, y.emb.map_map _ (h k).1, (h k).2, left_map_out]⟩

end Square

/-- Predicate for sheaves on square used in `Boxes.Approach.upper`, `Boxes.Approach.lower`. -/
def Approach [c.Divisors] (P : ℕ → Square c) (D : c.Div) : Prop := ∀ᶠ y in c.generic, TendsTo (fun n => (P n).slice y) (D y)

/-- `⨆ k, excMod J' (D.K k) (c.σ.van k J)`, as used in `Boxes.le_boxLen`, `Boxes.Approach.upper`. -/
def boxLen [c.Divisors] (D : c.Div) (J' J : L.Place → ℝ) : ℝ := ⨆ k, excMod J' (D.K k) (c.σ.van k J)

variable [RegularDivisors L]

theorem exc_van_le_integral (r : c.Regular J) {k} (X : L.Sub (Fin k)) : exc X (c.σ.van k J) ≤ ∫ v, J v := by
  have := rk_le_card (X ⊔ c.σ.van k J)
  rw [Nat.card_fin] at this
  rw [exc, c.σ.vanLaws.rk_eq r]; linarith [le_max_left (k - ∫ v, J v) 0]

theorem neutral_van (k J) : Neutral (c.σ.van k J) := c.C.neutral (c.σ.vanLaws.const k J)
omit [RegularDivisors L] in
theorem deg_nonneg (r : c.Regular J) : 0 ≤ ∫ v, J v := integral_nonneg_of_ae r.nonneg

variable [MovingDivisors c] {P : ℕ → Square c} {D : c.Div}

omit [RegularDivisors L] in
theorem exists_approach (D : c.Div) : ∃ P, Approach P D := by
  obtain ⟨I, m, t⟩ := D.moving
  obtain ⟨S, n, l⟩ := Curve.MovingIn.exists_lies_family m
  obtain ⟨g, d⟩ := Site.exists_disjoint n c.σ.countable
  choose κ _ f Y B r b a o o' e using fun i => ((m i).move g).exists_off c.σ.countable (l.mono fun y h => Lies.compl (Lies.image (h i) g) d)
  refine ⟨fun i => ⟨κ i, f i, Y i, B i, r i, b i, a i, o i, o' i⟩, ?_⟩
  filter_upwards [t, eventually_countable_forall.2 e] with y t e
  simpa only [e, Square.slice] using t.copy g

theorem le_boxLen (r' : c.Regular J') (r : c.Regular J) (D : c.Div) (k) : excMod J' (D.K k) (c.σ.van k J) ≤ boxLen D J' J :=
  le_ciSup (f := fun k => excMod J' (D.K k) (c.σ.van k J)) ⟨_, Set.forall_mem_range.2 fun _ =>
    (excMod_le_exc_mul_integral r'.integrable r'.nonneg ..).trans (mul_le_mul_of_nonneg_right (exc_van_le_integral r _) (deg_nonneg r'))⟩ k

namespace Approach
variable (h : Approach P D)
include h

theorem eventually_excess_sections_le (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ k, exc ((P n).secs k) (D.K k) ≤ ε := by
  obtain ⟨y, t, g, e⟩ := (h.and (D.good.and (eventually_countable_forall.2 fun n => (P n).eventually_apply_sections))).exists
  filter_upwards [t.lenMod.eventually_le_const hε] with n l k
  have := (excess_mono₃ (c.σ.map_Γ_le (P n).f ((P n).dom y)) le_rfl).trans ((c.σ.vanLaws.excess_le_lenMod ((P n).dom_slice y) (D.regular y) k).trans l)
  rw [← (e n k).2, ← g.apply_K, excess_left₂, y.emb.exc_apply_apply (e n k).1 (g.dom k)] at this
  simpa using this

theorem eventually_exc_map_widen_le (hε : 0 < ε) (j) : ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∀ l : j ≤ k, exc ((D.K j).map (.widen l)) ((P n).secs k) ≤ ε := by
  obtain ⟨y, t, g, e⟩ := (h.and (D.good.and (eventually_countable_forall.2 fun n => (P n).eventually_apply_sections))).exists
  filter_upwards [Metric.tendsto_nhds.1 (c.σ.vanLaws.tendsto (fun n => (P n).dom_slice y) t j) _ (half_pos hε)] with n a
  filter_upwards [(c.σ.tendsto_excess_sections_map (P n).f ((P n).dom y)).eventually_le_const (half_pos hε)] with k b l
  have a := (excess_mono₃ le_rfl (map_le_iff.2 (c.σ.comap_widen l _).ge)).trans
    ((excess_map_le₃ ((Mat.widen l).left Unit) ..).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le a.le)))
  have := (excess_triangle₄ ..).trans (add_le_add a b)
  rw [← (e n k).2, ← left_map, ← g.apply_K, ← y.emb.map_map _ (g.dom j), excess_left₂, y.emb.exc_apply_apply (y.Dom.map (g.dom j)) (e n k).1] at this
  simpa using this

variable (r' : c.Regular J') (r : c.Regular J) (hε : 0 < ε)
include r' r hε

theorem upper : ∀ᶠ n in atTop, ∀ k, excMod J' ((P n).secs k) (c.σ.van k J) ≤ boxLen D J' J + ε := by
  obtain ⟨δ, hδ, s⟩ := exists_pos_mul_lt hε (∫ v, J' v)
  have := deg_nonneg r'
  filter_upwards [h.eventually_excess_sections_le hδ] with n l k
  grw [excMod_le r'.integrable r'.nonneg _ _ (D.K k) (c.σ.van k J), le_boxLen r' r, l k, excess_self₃]; linarith

omit r in
theorem lower (J) : ∀ᶠ n in atTop, ∀ᶠ k in atTop, boxLen D J' J ≤ excMod J' ((P n).secs k) (c.σ.van k J) + ε := by
  obtain ⟨δ, hδ, s⟩ := exists_pos_mul_lt (half_pos hε) (∫ v, J' v)
  obtain ⟨j, big⟩ := exists_lt_of_lt_ciSup (sub_lt_self (boxLen D J' J) (half_pos hε))
  have := deg_nonneg r'
  filter_upwards [h.eventually_exc_map_widen_le hδ j] with n e
  filter_upwards [e, eventually_ge_atTop j] with k e l
  have big := big.le
  rw [← c.σ.vanLaws.comap_widen l] at big
  grw [excMod_comap_le r'.integrable r'.nonneg _ (neutral_van ..), excMod_le r'.integrable r'.nonneg _ _ ((P n).secs k) (c.σ.van k J), e l, excess_self₃] at big
  linarith

end Approach
end GaussianFoundations.Boxes
