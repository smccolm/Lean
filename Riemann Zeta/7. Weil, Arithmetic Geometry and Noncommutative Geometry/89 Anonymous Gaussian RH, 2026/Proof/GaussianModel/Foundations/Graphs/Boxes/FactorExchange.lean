-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.SheavesOnSquare
import GaussianModel.Foundations.Curve.PurePlaces

noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ι κ : Type} [Finite ι] [Finite κ] {J J' : L.Place → ℝ} {ε : ℝ}
  {X N : L.Sub ι} {S : Set Site} {g : Equiv.Perm Site}

/-- `∀ᵐ v, J v ≠ 0 → ∃ s, y.Pure v s`, as used in `Boxes.Square.exchange`, `Boxes.Approach.exchange`. -/
def IsPure (y : c.Point) (J : L.Place → ℝ) : Prop := ∀ᵐ v, J v ≠ 0 → ∃ s, y.Pure v s

namespace Square
variable (P : Square c)

/-- Construction for factor exchange used in `Boxes.Square.exchange`, `Boxes.Approach.exchange`. -/
abbrev swap (a : c.Alg P.Y) (b : Bdl P.B) : Square c := ⟨P.κ, P.f, P.B, P.Y, c.reg_of_alg P.alg, b, a, P.offB, P.offY⟩

theorem finiteHeight_gens (b : Bdl P.B) (k) : Bdl (P.gens k) := Bdl.inf (c.finiteHeight_of_const (c.σ.const_Γ ..)) (Bdl.right b)

theorem on_gens (hY : On S P.Y) (hB : On S P.B) (k) : On (S ∪ c.σ.sites) (P.gens k) :=
  (On _).inf (Set.union_comm .. ▸ c.σ.on_Γ (lies_sheaf hY)) ((On _).right (On.inl hB))

theorem Γ_gens (b : Bdl P.B) (e : perm g P.B = P.B) (k k') (o : On c.σ.sitesᶜ (perm g (c.σ.Γ k (sheaf P.Y)))) : c.σ.Γ k' (sheaf (perm g (P.gens k))) =
    ((c.σ.Γ k' (sheaf P.B)).right (Fin k)).comap (.pull fun p => (p.2.1, p.1, p.2.2)) ⊓ (perm g (c.σ.Γ k (sheaf P.Y))).right (Fin k') := by
  have C := c.C.perm g (c.σ.const_Γ k (sheaf P.Y))
  have d := c.σ.dom_sheaf (c.reg_of_alg P.alg) P.offB
  rw [gens, Hom.map_inf, Lax.map_right, e, inf_comm, sheaf_inf (Bdl.right b) (c.finiteHeight_of_const C), sheaf_right b, c.σ.Γ_inf_const (c.σ.Dom.right d) C o]
  congr 1; ext; simp [c.σ.mem_Γ_right d]

theorem excessMod_sections_le (b : Bdl P.B) : ∀ᶠ y : c.Point in c.generic, ∀ J, c.Regular J → IsPure y J → ∀ k N, Bdl N →
    excMod J (P.secs k) N ≤ lenMod J ((sheaf (P.gens k)).map (out k P.f) ⊔ sheaf N) - rk N * ∫ v, J v :=
  P.apply_gens.mono fun y e J r p k N n => excMod_map_le r.integrable r.nonneg _ (P.finiteHeight_gens b k) n <| p.mono fun v p z => by
    obtain ⟨s, p⟩ := p z
    rw [p.val_eq (e k).1, p.val_eq (y.Dom.map (e k).1), ← val_map _ _ (y.neutral _)]
    exact congrArg _ ((s • y).emb.map_map _ (e k).1)

end Square

theorem excMod_perm (r : c.Regular J) (b : Bdl X) (n : Bdl N) (g) : excMod J (perm g X) (perm g N) = excMod J X N := by
  rw [excMod_eq r.integrable r.nonneg b n, excMod_eq r.integrable r.nonneg (Invariant.bdl_perm g b) (Invariant.bdl_perm g n),
    ← lenMod_move J g (sheaf X ⊔ _), Hom.map_sup, move_sheaf, move_sheaf, Emb.rk_eq]

variable [RegularDivisors L]

theorem exc_sections_le_excMod (r : c.Regular J) (a : c.Reg X) (b : Bdl X) (o : On c.σ.sitesᶜ X) (n : c.C N) (o' : On c.σ.sitesᶜ N) (k) :
    exc (c.σ.Γ k (sheaf X)) ((c.σ.van k J).left ι ⊔ N.right (Fin k)) ≤ excMod J X N := by
  simpa [excMod_eq r.integrable r.nonneg b (c.finiteHeight_of_const n)] using c.σ.vanLaws.layer (c.σ.dom_sheaf a o) n o' c.C.regularLaws.zero r r.nonneg k

theorem lenMod_sub_le_exc_sections (r : c.Regular J) (f : Mat κ ι) {F : L.Sheaf κ} (d : c.σ.Dom F) (n : c.C N) (o : On c.σ.sitesᶜ N) (hε : 0 < ε) : ∀ᶠ k in atTop,
    lenMod J (F.map f ⊔ sheaf N) - rk N * ∫ v, J v ≤ exc ((c.σ.Γ k F).map (f.right (Fin k))) ((c.σ.van k J).left ι ⊔ N.right (Fin k)) + ε := by
  have h {ι : Type} [Finite ι] (F : L.Sheaf ι) (a : ℝ) : ∀ᶠ k : ℕ in atTop, H1 ⊥ F (k - a) ≤ ε / 3 :=
    ((tendsto_H1 bot_le).comp (tendsto_atTop_add_const_right _ (-a) tendsto_natCast_atTop_atTop)).eventually_le_const (by positivity)
  filter_upwards [h (F.map f ⊔ sheaf N) (∫ v, J v), h (F.map f ⊓ sheaf N) 0, h (F ⊓ ker f) 0] with k h₁ h₂ h₃
  have d' := c.σ.dom_const n o
  have a₁ := c.σ.vanLaws.lenMod_le (c.σ.Dom.sup (c.σ.Dom.map (f := f) d) d') r k
  have a₂ := c.σ.excess_sections_sup_le (k := k) (c.σ.Dom.map (f := f) d) d'
  have a₃ := (excess_sup_right_le _ _ (N.right (Fin k))).trans (c.σ.exc_sections_map_le_H1 (k := k) f d)
  have a₄ := c.σ.vanLaws.excess_le_lenMod d' r k
  rw [c.σ.Γ_const k n o] at a₂ a₄
  rw [lenMod_sheaf r.nonneg (c.finiteHeight_of_const n)] at a₄
  have a := (excess_triangle₄ _ _ ((c.σ.van k J).left ι)).trans (add_le_add ((excess_triangle₄ ..).trans (add_le_add a₂ a₃)) le_rfl)
  simp only [exc, sub_zero, sup_assoc, sup_comm (N.right (Fin k))] at *
  linarith

theorem Square.exchange (P : Square c) (a : c.Alg P.Y) (b : Bdl P.B) : ∀ᶠ y : c.Point in c.generic, ∀ J' J, c.Regular J' → c.Regular J → IsPure y J' → ∀ k, ∀ ε > 0,
    ∀ᶠ k' in atTop, excMod J' (P.secs k) (c.σ.van k J) ≤ excMod J ((P.swap a b).secs k') (c.σ.van k' J') + ε := by
  obtain ⟨S, off, n, o⟩ := On.exists_countable_family (X := fun i : Bool => cond i P.Y P.B) (Bool.forall_bool.2 ⟨P.offB, P.offY⟩)
  have oY : On S P.Y := o true
  have oB : On S P.B := o false
  obtain ⟨g, fix, d⟩ := exists_copy n c.σ.countable c.σ.countable (Set.subset_compl_iff_disjoint_right.1 off)
  have fix' s (m : s ∈ S) : g⁻¹ s = s := Equiv.Perm.inv_eq_iff_eq.2 (fix s m).symm
  have O {ι : Type} [Finite ι] {X : L.Sub ι} (h : On (S ∪ c.σ.sites) X) : On c.σ.sitesᶜ (perm g X) ∧ On c.σ.sitesᶜ (perm g⁻¹ X) :=
    ⟨On.mono (On.copy h fix) (Set.union_subset off d.subset_compl_left), On.mono (On.copy h fix') (Set.union_subset off
      (Set.image_subset_iff.2 fun s m m' => Set.disjoint_left.1 d m ⟨_, m', by simp⟩))⟩
  filter_upwards [P.excessMod_sections_le b] with y s J' J r' r p k ε hε
  filter_upwards [lenMod_sub_le_exc_sections r' (out k P.f) (c.σ.dom_sheaf (c.reg_of_alg (c.alg_perm.2 (P.alg_gens k))) (O (P.on_gens oY oB k)).1)
    (c.C.perm g (c.σ.vanLaws.const k J)) (O (On.inr (c.σ.vanLaws.on k J))).1 hε] with k' l
  rw [← move_sheaf, ← move_sheaf, ← Hom.map_map, ← Hom.map_sup, lenMod_move, Emb.rk_eq, move_sheaf] at l
  have b' := (P.swap a b).finiteHeight_gens P.bdl k'
  have a' := c.reg_of_alg ((c.alg_perm (g := g⁻¹)).2 ((P.swap a b).alg_gens k'))
  have o' := (O ((P.swap a b).on_gens oB oY k')).2
  have B := Invariant.bdl_perm g⁻¹ b'
  grw [s J' r' p k _ (neutral_van ..).1, l, Square.secs, ← excMod_perm r (Bdl.map b') (neutral_van ..).1 g⁻¹, Hom.map_map,
    ← exc_sections_le_excMod r (c.Reg.map a') (Bdl.map B) ((On _).map o') (c.C.perm g⁻¹ (c.σ.vanLaws.const k' J')) (O (On.inr (c.σ.vanLaws.on k' J'))).2 k,
    ← (perm g⁻¹).excess_hom_eq, ← excess_reindex (e := Equiv.prodComm (Fin k') (Fin k)), add_le_add_iff_right]
  refine excess_mono₃ (le_trans ?_ ((c.σ.map_Γ_le (out k' P.f) (c.σ.dom_sheaf a' o')).trans (c.σ.Γ_mono (c.σ.Dom.map (c.σ.dom_sheaf a' o'))
    (c.σ.dom_sheaf (c.Reg.map a') ((On _).map o')) (le_sheaf (Bdl.map B) (by rw [Hom.map_map, sat_sheaf B])))))
    (sup_le (fun x m => ?_) fun x m => ?_)
  · rw [P.Γ_gens b (On.fixed oB fix) k k' (O (Set.union_comm .. ▸ c.σ.on_Γ (lies_sheaf oY))).1,
      (P.swap a b).Γ_gens P.bdl (On.fixed oY fix') k' k (O (Set.union_comm .. ▸ c.σ.on_Γ (lies_sheaf oB))).2]
    simp only [Hom.map_map, Hom.map_inf, Hom.map_comap, Lax.map_right, perm_inv_perm]
    intro x m
    obtain ⟨u, m, e⟩ := Lin.Sub.mem_map.1 (mem_reindex.1 m)
    exact Lin.Sub.mem_map.2 ⟨fun p => u (p.2.1, p.1, p.2.2), by simpa [and_comm] using m, funext fun p => by simpa [out] using congrFun e p.swap⟩
  all_goals rw [Hom.map_sup, mem_reindex]
  · exact SetLike.le_def.1 le_sup_right (by simpa using m)
  · exact SetLike.le_def.1 le_sup_left (by simpa using m)

theorem Approach.exchange [MovingDivisors c] {P : ℕ → Square c} {D D' : c.Div} (h : Approach P D) (a : ∀ n, c.Alg (P n).Y) (b : ∀ n, Bdl (P n).B)
    (h' : Approach (fun n => (P n).swap (a n) (b n)) D') :
    ∀ᶠ y : c.Point in c.generic, ∀ J' J, c.Regular J' → c.Regular J → IsPure y J' → boxLen D J' J ≤ boxLen D' J J' := by
  filter_upwards [eventually_countable_forall.2 fun n => (P n).exchange (a n) (b n)] with y e J' J r' r p
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε : 0 < ε / 3 := by positivity
  obtain ⟨n, l, u⟩ := ((h.lower r' hε J).and (h'.upper r r' hε)).exists
  obtain ⟨k, l⟩ := l.exists
  obtain ⟨k', e⟩ := (e n J' J r' r p k _ hε).exists
  linarith [u k']

end GaussianFoundations.Boxes
