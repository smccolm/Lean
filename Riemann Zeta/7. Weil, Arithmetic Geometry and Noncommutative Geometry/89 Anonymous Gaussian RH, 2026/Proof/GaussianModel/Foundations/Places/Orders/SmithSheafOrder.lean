-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Ideal.IndependentLatticeOrders
import GaussianModel.Foundations.Places.Lattice.Axioms
import GaussianModel.Foundations.Places.Lattice.Packing

noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {F F' G G' : L.Sheaf ι} {ψ ψ' : Lat L → ℝ}
  {σ σ' : Spot (Lim (Lat L)) → ℝ → ℝ} {a : ℝ}

/-- Predicate for smith sheaf order used in `Places.Proof.Dens.le`, `Places.Proof.Dens.one`. -/
def Dens (ψ : Lat L → ℝ) (σ : Spot (Lim (Lat L)) → ℝ → ℝ) : Prop :=
  ∃ Ψ, Density True Ψ σ ∧ ∀ z, Tendsto (fun n => ψ (z.seq n)) (hyperfilter ℕ) (𝓝 (Ψ z))

namespace Dens

theorem one : Dens (Lat.col (L := L)) fun _ _ => 1 := ⟨_, .one, Lim.tendsto⟩
theorem lat (x : Lat L) : Dens (fun z => (x ⊓ z).col) (tails (rand (Lim.of x))) := ⟨_, density _, fun z => (Lim.of x ⊓ z).tendsto⟩
theorem congr (h : Dens ψ σ) (e : ∀ z, ψ' z = ψ z) (e' : ∀ v a, σ' v a = σ v a) : Dens ψ' σ' := funext e ▸ funext₂ e' ▸ h
theorem mul (r : ℝ) : Dens ψ σ → Dens (fun z => r * ψ z) fun v a => r * σ v a := fun ⟨_, h, t⟩ => ⟨_, h.mul r, fun z => (t z).const_mul r⟩

theorem add : Dens ψ σ → Dens ψ' σ' → Dens (fun z => ψ z + ψ' z) fun v a => σ v a + σ' v a :=
  fun ⟨_, h, t⟩ ⟨_, k, s⟩ => ⟨_, h.add k, fun z => (t z).add (s z)⟩

theorem sub : Dens ψ σ → Dens ψ' σ' → Dens (fun z => ψ z - ψ' z) fun v a => σ v a - σ' v a :=
  fun ⟨_, h, t⟩ ⟨_, k, s⟩ => ⟨_, h.sub k, fun z => (t z).sub (s z)⟩

theorem le : Dens ψ σ → Dens ψ' σ' → (∀ x y, ψ (x + y) - ψ x ≤ ψ' (x + y) - ψ' x) → ∀ v, 0 ≤ a → σ v a ≤ σ' v a :=
  fun ⟨_, h, t⟩ ⟨_, k, s⟩ l => h.le k fun _ _ => le_of_tendsto_of_tendsto' ((t _).sub (t _)) ((s _).sub (s _)) fun _ => l ..

theorem unique (h : Dens ψ σ) (k : Dens ψ' σ') (e : ∀ z, ψ z = ψ' z) (v) (p : 0 ≤ a) : σ v a = σ' v a :=
  (h.le k (by simp [e]) v p).antisymm (k.le h (by simp [e]) v p)

theorem ae_integral_le : Dens ψ σ → Dens ψ' σ' → (∀ z, ψ z ≤ ψ' (z + z)) → (∀ᵐ v, IntegrableOn (σ v) (Ioi 0)) →
    (∀ᵐ v, IntegrableOn (σ' v) (Ioi 0)) → ∀ᵐ v, ∫ a in Ioi 0, σ v a ≤ ∫ a in Ioi 0, σ' v a :=
  fun ⟨_, h, t⟩ ⟨_, k, s⟩ l => h.ae_integral_le k fun _ => le_of_tendsto_of_tendsto' (t _) (s _) fun _ => l _

end Dens

theorem integral_of_lintegral {α : Type*} [MeasureSpace α] {σ : α → ℝ → ℝ} (m : Measurable fun x : α × ℝ => σ x.1 x.2) (n : ∀ v a, 0 ≤ σ v a)
    (h : ∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (σ v a) ≠ ∞) : (∀ᵐ v, IntegrableOn (σ v) (Ioi 0)) ∧ Integrable (fun v => ∫ a in Ioi 0, σ v a) ∧
      ∫ v, ∫ a in Ioi 0, σ v a = (∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (σ v a)).toReal := by
  have k : Measurable fun v => ∫⁻ a in Ioi 0, .ofReal (σ v a) := m.ennreal_ofReal.lintegral_prod_right'
  have s v : AEStronglyMeasurable (σ v) (volume.restrict (Ioi 0)) := (m.comp measurable_prodMk_left).aestronglyMeasurable
  simp only [integral_eq_lintegral_of_nonneg_ae (.of_forall (n _)) (s _)]
  exact ⟨(ae_lt_top k h).mono fun v h => ⟨s v, (hasFiniteIntegral_iff_ofReal (.of_forall (n v))).2 h⟩,
    integrable_toReal_of_lintegral_ne_top k.aemeasurable h, integral_toReal k.aemeasurable (ae_lt_top k h)⟩

theorem integral_tails (x : Lat L) : (∀ᵐ v, IntegrableOn (tails (rand (Lim.of x)) v) (Ioi 0)) ∧
    Integrable (fun v => ∫ a in Ioi 0, tails (rand (Lim.of x)) v a) ∧ ∫ v, ∫ a in Ioi 0, tails (rand (Lim.of x)) v a ≤ x.col :=
  have l := lintegral_tails_le (Lim.of x)
  (integral_of_lintegral (random (p := True) _).measurable_tails (fun _ _ => measureReal_nonneg) (ne_top_of_le_ne_top (by simp) l)).imp_right
    (.imp_right (·.trans_le (ENNReal.toReal_le_of_le_ofReal (col_nonneg x) l)))

/-- Construction for smith sheaf order used in `Places.Proof.cut_tor`, `Places.Proof.law_eq`. -/
def tor (F : L.Sheaf ι) : Lat L := (exists_lat (le_sheaf_sat F) (by simp)).choose

theorem cut_tor (F : L.Sheaf ι) (z) : cut F (sheaf (sat F)) z = rk (sat F) * (tor F ⊓ z).col :=
  ((exists_lat (le_sheaf_sat F) (by simp)).choose_spec.2 z).trans (congrArg (· * _) (by simp))

/-- Construction for smith sheaf order used in `Places.Proof.law_eq`, `Places.Proof.tail_eq`. -/
scoped instance orders : Orders L where
  Place := Spot (Lim (Lat L))
  semifinite := (idealSpectrum _).semifinite
  exists_continuous := (idealSpectrum _).exists_continuous
  law F v := (sheafCorank F).toNNReal • .dirac ∞ + (rk (sat F)).toNNReal • rand (Lim.of (tor F)) v
  law_univ F v := by simp [← ENNReal.coe_add, ← Real.toNNReal_add]; simp [sheafCorank]

theorem law_eq (F : L.Sheaf ι) (v) : law F v = (sheafCorank F).toNNReal • .dirac ∞ + (rk (sat F)).toNNReal • rand (Lim.of (tor F)) v := rfl

theorem tail_eq (F : L.Sheaf ι) (v a) : tail F v a = sheafCorank F + rk (sat F) * tails (rand (Lim.of (tor F))) v a := by
  rw [tail, law_eq, measureReal_add_apply]; simp [tails]

theorem tail_max (F : L.Sheaf ι) (v a) : tail F v (max a 0) = tail F v a := by simp [tail]
theorem cut_top (F : L.Sheaf ι) (z) : cut F ⊤ z = sheafCorank F * z.col + cut F (sheaf (sat F)) z := by simpa [sheafCorank] using cut_sat z (le_top (a := F))
theorem dens_tors (F : L.Sheaf ι) : Dens (cut F (sheaf (sat F))) fun v a => tail F v a - sheafCorank F := ((Dens.lat _).mul _).congr (cut_tor F) (by simp [tail_eq])
theorem dens_tail (F : L.Sheaf ι) : Dens (cut F ⊤) (tail F) := ((Dens.one.mul _).add (dens_tors F)).congr (cut_top F) (by simp)

theorem cut_add_mono (l : F' ≤ F) (k : G ≤ G') (x y : Lat L) : cut F G (x + y) - cut F G x ≤ cut F' G' (x + y) - cut F' G' x := by
  fresh x Y X h ((F.prod F').prod (G.prod G'))
  simp (disch := off_sites) only [h.cut_add]
  exact div_le_div_of_nonneg_right ((cut_anti y (Sheaf.smul_le_smul_right ‹_› l) _).trans (cut_mono y _ (Sheaf.smul_le_smul_right ‹_› k))) h.pos.le

theorem cut_le_add (F G : L.Sheaf ι) (x y : Lat L) : cut F G x ≤ cut F G (x + y) := by
  simpa [cut_sup] using cut_add_mono (le_refl F) (le_sup_left (a := F) (b := G)) x y

theorem cut_add_triangle (F G H : L.Sheaf ι) (x y : Lat L) : cut F H (x + y) - cut F H x ≤ cut F G y + (cut G H (x + y) - cut G H x) := by
  fresh x Y X h (H.prod (F.prod G))
  have t := cut_triangle y (X • F) (X • G) (Y • H)
  simp (disch := off_sites) only [h.cut_add, cut_smul] at t ⊢
  have := h.pos; field_simp; linarith

theorem ae_integrable (F : L.Sheaf ι) : ∀ᵐ v : L.Place, IntegrableOn (fun a => tail F v a - sheafCorank F) (Ioi 0) :=
  (integral_tails (tor F)).1.mono fun v h => by simp only [tail_eq, add_sub_cancel_left]; exact h.const_mul _

theorem integrable (F : L.Sheaf ι) : Integrable (locLen F) :=
  ((integral_tails (tor F)).2.1.const_mul (rk (sat F))).congr (.of_forall fun v => by simp [locLen, tail_eq, integral_const_mul])

theorem locLen_sub (l : F ≤ G) (s : sat G ≤ sat F) {x : Lat L} {r : ℝ} (e : ∀ z, cut F G z = r * (x ⊓ z).col) :
    ∀ᵐ v : L.Place, locLen F v - locLen G v = r * ∫ a in Ioi 0, tails (rand (Lim.of x)) v a := by
  have d := (((Dens.lat x).mul r).congr e fun _ _ => rfl).add (dens_tors G)
  have i := (integral_tails x).1.mp ((ae_integrable G).mono fun _ h k => IntegrableOn.add (k.const_mul r) h)
  rw [s.antisymm (sat.mono l)] at d
  filter_upwards [d.ae_integral_le (dens_tors F) (fun z => cut_add_cut_le z z l (le_sheaf (isBundle_sat F) s) (by simp)) i (ae_integrable F),
    (dens_tors F).ae_integral_le d (fun z => (cut_le_add _ _ z z).trans (cut_triangle ..)) (ae_integrable F) i, (integral_tails x).1,
    ae_integrable G] with v a b k h
  exact sub_eq_of_eq_add ((le_antisymm b a).trans ((integral_add (k.const_mul r) h).trans (congrArg (· + _) (integral_const_mul ..))))

theorem locLen_congr {F' G' : L.Sheaf κ} (l : F ≤ G) (s : sat G ≤ sat F) (l' : F' ≤ G') (s' : sat G' ≤ sat F') (e : ∀ z, cut F' G' z = cut F G z) :
    ∀ᵐ v : L.Place, locLen F v - locLen G v = locLen F' v - locLen G' v := by
  obtain ⟨x, -, h⟩ := exists_lat l s
  filter_upwards [locLen_sub l s h, locLen_sub l' s' fun z => (e z).trans (h z)] with v a b using a.trans b.symm

theorem tail_le (h : F ≤ G) (v a) : tail G v a ≤ tail F v a := by
  simpa [tail_max] using (dens_tail G).le (dens_tail F) (cut_add_mono h le_rfl) v (le_max_right a 0)

/-- Construction for smith sheaf order used in `Places.Proof.pow_laws`. -/
scoped instance smith : Smith L where
  law_move g F v := law_eq_of_tail rfl fun _ => (dens_tail _).unique (dens_tail F) (fun z => by simpa using cut_move z g F ⊤) v
  continuous_law F g c := by
    have i (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ] : Integrable g μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [law_eq, integral_add_measure (i _) (i _), integral_smul_nnreal_measure]
    exact continuous_const.add (((random _).continuous_integral c).const_smul _)
  measurable_tail F := (dens_tail F).elim fun _ h => h.1.measurable
  corank_le_tail F v a := by simp [tail_eq, tails, mul_nonneg]
  tail_sheaf X v a := by
    have e : sheaf (sat (sheaf X)) = sheaf X := by by_cases h : Bdl X <;> simp [h, sheaf_of_not_isBundle]
    simpa [tail_max, sub_eq_zero] using (dens_tors (sheaf X)).unique (Dens.one.mul 0) (by simp [e]) v (le_max_right a 0)
  tail_anti := tail_le
  tail_prod F G v a := by
    simpa [tail_max] using (dens_tail (F.prod G)).unique ((dens_tail F).add (dens_tail G)) (fun z => by simpa using cut_prod z F ⊤ G ⊤) v (le_max_right a 0)
  tail_le_of_injective f F G h v a := by
    have l : F.map f ≤ G := map_le_iff.2 (h.ge.trans inf_le_right)
    have e z : cut G ((sheaf (sat F)).map f) z = cut F (sheaf (sat F)) z := by rw [cut_map, ← cut_inf, inf_comm, h]
    simpa [tail_max] using (dens_tors F).le (dens_tors G)
      (by simp only [← e]; exact cut_add_mono le_rfl (le_sheaf (isBundle_sat G) (by simpa using sat.mono l))) v (le_max_right a 0)
  tail_le_of_surjective f F G l h v a := by
    simpa [tail_max] using (dens_tors G).le (dens_tors F) (fun x y => (cut_add_mono le_rfl h x y).trans
      (by simp only [sup_comm _ G, cut_sup, cut_map]; exact cut_add_mono (map_le_iff.1 l) le_rfl x y)) v (le_max_right a 0)
  tail_map_le f X Y b c v a := by
    have l := sheaf_mono (Bdl.sup b c) (le_sup_left (a := X))
    have e z : cut ((sheaf X).map f) ((sheaf Y).map f) z ≤ exc Y X * z.col := by
      rw [cut_map]
      refine ((cut_anti z (map_le_iff.1 le_rfl) _).trans (cut_mono z _ (sheaf_mono (Bdl.sup b c) le_sup_right))).trans_eq ?_
      rw [cut_sat z l, sat_sheaf b, sat_sheaf (Bdl.sup b c), inf_eq_right.2 l, cut_self, add_zero, exc, sup_comm]
    simpa [tail_max] using (dens_tail ((sheaf X).map f)).le ((dens_tail ((sheaf Y).map f)).add (Dens.one.mul (exc Y X))) (fun x y => by
      rw [show (x + y).col = x.col + y.col from col_add x y]
      linarith [e y, cut_add_triangle ((sheaf X).map f) ((sheaf Y).map f) ⊤ x y]) v (le_max_right a 0)
  lenTo_map_le f F G l v a := by
    obtain ⟨Ψ, d, t⟩ := ((dens_tail F).sub (dens_tail G)).sub ((dens_tail (F.map f)).sub (dens_tail (G.map f)))
    have := d.prim_nonneg (fun z => ge_of_tendsto' (t z) fun _ => sub_nonneg.2 (cut_map_le _ f l)) v a
    simp only [lenTo, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..), sub_sub_sub_cancel_left]
    exact sub_nonneg.1 (this.trans_eq (integral_sub ((integrableOn_tail ..).sub (integrableOn_tail ..)) ((integrableOn_tail ..).sub (integrableOn_tail ..))))
  ae_integrableOn_tail := ae_integrable
  integrable_locLen := integrable
  hiddenLength_anti {_ _ F G} l s := by
    obtain ⟨x, e, h⟩ := exists_lat l s
    have := integral_congr_ae (locLen_sub l s h)
    rw [integral_sub (integrable F) (integrable G), integral_const_mul] at this
    unfold hid; linarith [this.trans_le (mul_le_mul_of_nonneg_left (integral_tails x).2.2 (rk_nonneg (sat G)))]
  locLen_exact f F G l s := by
    have e := s.antisymm (sat.mono l)
    filter_upwards [locLen_congr (le_sup_left : F ≤ F ⊔ G ⊓ ker f) (by simp [e]) (inf_le_inf_right (ker f) l) (by simp [e])
        fun z => by rw [cut_sup, ← cut_inf z F, ← inf_assoc, inf_eq_left.2 l],
      locLen_congr (sup_le l inf_le_left : F ⊔ G ⊓ ker f ≤ G) (by simp [e]) (Lin.Sub.map_mono f l) (by simp [e])
        fun z => by rw [cut_map, Lin.Sub.comap_map, ← cut_inf, sup_inf_assoc_of_le _ l, inf_comm]] with v a b using by linarith

end GaussianFoundations.Places.Proof
