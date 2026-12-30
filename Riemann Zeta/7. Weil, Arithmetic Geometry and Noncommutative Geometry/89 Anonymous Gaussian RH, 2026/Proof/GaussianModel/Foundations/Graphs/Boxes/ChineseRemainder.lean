-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.SheavesOnSquare
import GaussianModel.Foundations.Curve.PurePlaces

noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {J J' : L.Place → ℝ} {ε μ : ℝ} {G : ∀ k, L.Sub (Fin k)}

variable (c) in
/-- Predicate for chinese remainder used in `Boxes.split`, `Boxes.cuts_van`. -/
def Cuts (G : ∀ k, L.Sub (Fin k)) (μ : ℝ) : Prop :=
  ∀ k, ∀ᶠ y : c.Point in c.generic, y.Dom (G k) ∧ ∃ J, c.Regular J ∧ ∫ v, J v = μ ∧ y (G k) = c.σ.van k J

/-- Predicate for chinese remainder used in `Boxes.split`, `Boxes.Square.split`. -/
def Misses (y : c.Point) (G : ∀ k, L.Sub (Fin k)) (μ : ℝ) (J' J : L.Place → ℝ) : Prop :=
  ∀ᵐ v, J' v ≠ 0 → ∃ s J₂, y.Pure v s ∧ c.Regular J₂ ∧ ∫ v, (J ⊔ J₂) v = (∫ v, J v) + μ ∧ ∀ k, val v (G k) = val v (c.σ.van k J₂)

variable [RegularDivisors L]

theorem cuts_van (r : c.Regular J) : Cuts c (c.σ.van · J) (∫ v, J v) := fun k =>
  (c.eventually_dom (c.alg_of_const (c.σ.vanLaws.const k J))).mono fun y d => ⟨d, J, r, rfl, y.map_const (c.σ.vanLaws.const k J)⟩

variable [MovingDivisors c]

omit [RegularDivisors L] in
theorem Square.exists_rk (P : Square c) : ∃ r, (∀ᶠ y : c.Point in c.generic, rk (P.Y ⊓ y P.B) = r) ∧
    ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧ ∀ᶠ y : c.Point in c.generic, ∀ k : ℕ, H1 ⊥ (sheaf (P.Y ⊓ y P.B)) k = h k := by
  have m : c.MovingIn c.Alg fun y => sheaf (P.Y ⊓ y P.B) := ⟨_, inferInstance, 1, P.Y, P.B, P.reg, P.bdl, P.alg, by simp⟩
  obtain ⟨r, a⟩ := m.exists_rk
  obtain ⟨h, b⟩ := m.exists_height
  obtain ⟨y₀, a₀, b₀, e₀⟩ := (a.and (b.and P.apply_gens)).exists
  refine ⟨r, a.mono fun y h => by rwa [sat_sheaf (Bdl.inf P.bdl (y.isBundle_point_apply _))] at h, _,
    (tendsto_H1 (bot_le (a := sheaf (P.Y ⊓ y₀ P.B)))).comp tendsto_natCast_atTop_atTop, ?_⟩
  filter_upwards [a, b, P.apply_gens] with y a b e k
  have := (y.emb.rk_eq (e k).1).trans (y₀.emb.rk_eq (e₀ k).1).symm
  rw [(e k).2, (e₀ k).2, c.σ.rk_Γ_eq (P.dom y), c.σ.rk_Γ_eq (P.dom y₀), a, b, a₀, b₀] at this
  exact add_left_cancel this

theorem Square.split (P : Square c) : ∀ᶠ y in c.generic, ∀ G μ J' J, Cuts c G μ → c.Regular J' → c.Regular J → Misses y G μ J' J → ∀ ε > 0,
    ∀ᶠ k in atTop, excMod J' (P.secs k) (c.σ.van k J) ≤ excMod J' (P.secs k ⊓ G k) (c.σ.van k J) + ε * ∫ v, J' v := by
  obtain ⟨r, hr, h, t, hh⟩ := P.exists_rk
  have up {G μ} (g : Cuts c G μ) k : exc (P.gens k) ((G k).left P.κ) ≤ r * μ := by
    obtain ⟨y, rfl, e, d, J, R, rfl, E⟩ := (hr.and (P.apply_gens.and (g k))).exists
    rw [← y.emb.exc_apply_apply (e k).1 (y.Dom.left d), y.emb.map_left d, E, (e k).2, ← lenMod_sheaf R.nonneg (Bdl.inf P.bdl (y.isBundle_point_apply _))]
    exact c.σ.vanLaws.excess_le_lenMod (P.dom y) R k
  filter_upwards [c.eventually_smul hr, c.eventually_smul hh, c.eventually_smul P.apply_gens] with y hr hh e G μ J' J g R' R m ε hε
  obtain ⟨j, small⟩ := (t.eventually_le_const hε).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (j + ((∫ v, J v) + μ))] with k hk
  have l (N : L.Sub (Fin k)) : (P.gens k ⊓ N.left P.κ).map (out k P.f) ≤ P.secs k ⊓ N :=
    le_inf (map_mono _ inf_le_left) (map_le_iff.2 (inf_le_of_right_le (left_le_comap_out ..)))
  refine excMod_le_of_span R'.integrable R'.nonneg (neutral_van k J).1 inf_le_left inf_le_left inf_le_right (m.mono fun v m z => ?_)
  obtain ⟨s, J₂, p, R₂, d, E⟩ := m z
  have dom : y.Dom (P.gens k) := (e s k).1
  have V : val v (P.gens k) = val v (c.σ.Γ k (sheaf (P.Y ⊓ (s • y) P.B))) := (e s k).2 ▸ p.val_eq dom
  have sat : val v (P.secs k) = (val v (P.gens k)).map (out k P.f) := by
    rw [Square.secs, p.val_eq dom, p.val_eq (y.Dom.map dom), ← val_map _ _ (y.neutral _)]
    exact congrArg _ ((s • y).emb.map_map _ dom)
  grw [sat, ← l, ← l, ← Lax.map_le, ← Lax.map_le, ← Lin.Sub.map_sup, excess_map_le₃]
  have R₃ := c.C.regularLaws.sup R R₂
  have low := c.σ.vanLaws.lenMod_le (P.dom (s • y)) R₃ k
  grw [lenMod_sheaf R₃.nonneg (Bdl.inf P.bdl ((s • y).isBundle_point_apply _)), hr, d, H1_anti bot_le (le_sub_iff_add_le.2 hk), hh, small] at low
  set X₁ := P.gens k ⊓ (c.σ.van k J).left P.κ
  set X₂ := P.gens k ⊓ (G k).left P.κ
  have i : val v X₁ ⊓ val v X₂ ≤ val v (c.σ.Γ k (sheaf (P.Y ⊓ (s • y) P.B)) ⊓ (c.σ.van k (J ⊔ J₂)).left P.κ) := by
    rw [val_inf v (c.C.neutral (c.σ.const_Γ ..)) (Neutral.left (neutral_van ..)), ← V, c.σ.vanLaws.sup R R₂, Lax.map_left,
      val_inf v (neutral_van ..) (neutral_van ..), ← E, left_inf, inf_inf_distrib_left, ← Lax.map_left, ← Lax.map_left]
    exact inf_le_inf (Lax.inf_le ..) (Lax.inf_le ..)
  have i := rk_mono i
  have a := rk_sup_add_inf (val v X₁) (val v X₂)
  have u₁ := up (cuts_van R) k
  have u₂ := up g k
  rw [excess_of_ge₂ (sup_le (Lax.mono _ inf_le_left) (Lax.mono _ inf_le_left))]
  have V := congrArg rk V
  simp only [Spec.rk_eq, excess_eq_rank_sub_rank_inf₂] at i a u₁ u₂ low V ⊢
  linarith

theorem split (D : c.Div) : ∀ᶠ y in c.generic, ∀ G μ J' J, Cuts c G μ → c.Regular J' → c.Regular J → Misses y G μ J' J → ∀ ε > 0,
    ∀ᶠ k in atTop, boxLen D J' J ≤ excMod J' (D.K k ⊓ G k) (c.σ.van k J) + ε := by
  obtain ⟨P, h⟩ := exists_approach D
  filter_upwards [eventually_countable_forall.2 fun n => (P n).split] with y s G μ J' J g R' R m ε hε
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (2 * (∫ v, J' v) + 1)
  obtain ⟨n, a, b⟩ := ((h.eventually_excess_sections_le hδ).and (h.lower R' hδ J)).exists
  have := deg_nonneg R'
  filter_upwards [b, s n G μ J' J g R' R m δ hδ] with k b s
  grw [b, s, excMod_le R'.integrable R'.nonneg ((P n).secs k ⊓ G k) _ (D.K k ⊓ G k) (c.σ.van k J), excess_inf_right_le, a, excess_self₃]
  linarith

theorem monotone_excMod_K (D : c.Div) (r' : c.Regular J') (J) : Monotone fun k => excMod J' (D.K k) (c.σ.van k J) := fun j k l => by
  obtain ⟨y, g⟩ := D.good.exists
  have : D.K j ≤ (D.K k).comap (.widen l) := by
    rw [← y.emb.le_iff (g.dom j) (y.Dom.comap (g.dom k)), y.emb.map_comap _ (g.dom k), g.apply_K, g.apply_K, c.σ.vanLaws.comap_widen]
  dsimp only
  grw [← c.σ.vanLaws.comap_widen l, excMod_comap_le r'.integrable r'.nonneg _ (neutral_van ..)]
  exact excMod_mono r'.integrable r'.nonneg (map_le_iff.2 this) le_rfl

theorem tendsto_boxLen (D : c.Div) (r' : c.Regular J') (r : c.Regular J) :
    Tendsto (fun k => excMod J' (D.K k) (c.σ.van k J)) atTop (𝓝 (boxLen D J' J)) :=
  tendsto_atTop_ciSup (monotone_excMod_K D r' J) ⟨_, Set.forall_mem_range.2 (le_boxLen r' r D)⟩

theorem boxLen_sup (D : c.Div) : ∀ᶠ y in c.generic, ∀ J' J J₂, c.Regular J' → c.Regular J → c.Regular J₂ → (∀ᵐ v, J' v ≠ 0 → ∃ s, y.Pure v s) →
    ∫ v, (J ⊔ J₂) v = (∫ v, J v) + ∫ v, J₂ v → boxLen D J' (J ⊔ J₂) = boxLen D J' J + boxLen D J' J₂ := by
  filter_upwards [split D] with y s J' J J₂ R' R R₂ p d
  refine le_antisymm (ciSup_le fun k => ?_) (le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((tendsto_boxLen D R' R₂).const_add _) ?_)
  · grw [c.σ.vanLaws.sup R R₂, excMod_inf_le R'.integrable R'.nonneg (neutral_van ..) (neutral_van ..), le_boxLen R' R, le_boxLen R' R₂]
  filter_upwards [s _ _ J' J (cuts_van R₂) R' R (p.mono fun v p z => (p z).imp fun s p => ⟨J₂, p, R₂, d, fun _ => rfl⟩) ε hε] with k l
  grw [l, ← le_boxLen R' (c.C.regularLaws.sup R R₂) D k, c.σ.vanLaws.sup R R₂, inf_comm (c.σ.van k J),
    ← le_excMod_inf R'.integrable R'.nonneg (neutral_van ..).1 (neutral_van ..).1]
  linarith

end GaussianFoundations.Boxes
