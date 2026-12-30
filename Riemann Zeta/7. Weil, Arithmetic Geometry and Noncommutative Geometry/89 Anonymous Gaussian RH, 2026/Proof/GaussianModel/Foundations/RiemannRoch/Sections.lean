-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.ConstantLimit

noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ] {r x x' : ℝ} {j k : ℕ} (Ω : Tower)

/-- `lub (Ω.ψ k '' {X | Ω.Has V X Y})`, as used in `RiemannRochFamily.Tower.sec_inf`, `RiemannRochFamily.Tower.sec_mono`. -/
def sec (V : Ω.Locus) (k : ℕ) (Y : Ω.L'.Sub ι) : Ω.L'.Sub (Fin k × ι) := lub (Ω.ψ k '' {X | Ω.Has V X Y})

/-- `Ω.sec Ω.all k Y`, as used in `RiemannRochFamily.Tower.Γ_le`, `RiemannRochFamily.Tower.Γ_top`. -/
abbrev Γ (k : ℕ) (Y : Ω.L'.Sub ι) := Ω.sec Ω.all k Y

/-- `Ω.sec (Ω.along (Ω.seg x)) k Y`, as used in `RiemannRochFamily.Tower.Δ_bot`, `RiemannRochFamily.Tower.exc_delta_inf_le_mul_res_sub`. -/
abbrev Δ (k : ℕ) (x : ℝ) (Y : Ω.L'.Sub ι) := Ω.sec (Ω.along (Ω.seg x)) k Y

variable {Ω} {X X' : Ω.Seq ι} {Y B : Ω.L'.Sub ι} {V V' : Ω.Locus} {U : Ω.L'.Sub (Fin k × ι)} {g : Equiv.Perm Site}

theorem Has.const (h : Ω.Has V X Y) : ∃ X', Ω.Const X' ∧ Ω.Has V X' Y ∧ ∀ n, X n ≤ X' n :=
  have h := sup_idem Y ▸ h.sup (has_K₀ h.on_lim)
  ⟨_, ⟨h.neutral, fun _ => le_sup_right⟩, h, fun _ => le_sup_left⟩

theorem rising (o : On Ω.Sᶜ Y) : Rising (Ω.ψ k '' {X | Ω.Has V X Y}) := by
  refine ⟨⟨_, _, has_K₀ o, rfl⟩, ?_⟩
  rintro _ ⟨X, h, rfl⟩ _ ⟨X', h', rfl⟩
  obtain ⟨Z, c, z, l⟩ := (Has.sup h h').const
  exact ⟨_, ⟨Z, by simpa using z, rfl⟩, ψ_le_of_near (Has.neutral h) c (.of_le fun n => le_sup_left.trans (l n)),
    ψ_le_of_near (Has.neutral h') c (.of_le fun n => le_sup_right.trans (l n))⟩

theorem Has.le_sec (h : Ω.Has V X Y) : Ω.ψ k X ≤ Ω.sec V k Y := (rising h.on_lim).le ⟨X, h, rfl⟩

theorem Has.le_of_near (h : Ω.Has V X Y) (c : ∀ n, Neutral (X' n)) (l : Ω.Near X' X) : Ω.ψ k X' ≤ Ω.sec V k Y :=
  h.const.elim fun _ h => (ψ_le_of_near c h.1 (l.trans (.of_le h.2.2))).trans h.2.1.le_sec

theorem exists_of_approx (h : ∀ ε > 0, ∃ X B, dist B Y < ε ∧ Ω.Has V X B ∧ exc U (Ω.ψ k X) < ε) : ∃ X, Ω.Has V X Y ∧ U ≤ Ω.ψ k X := by
  obtain ⟨H, t⟩ := Ω.Λ.exists_to U
  obtain ⟨X, h, e⟩ := has_of_approx (Y := Y) (V := V) (fun n X => exc (H n) ((Ω.factor n).down (X.comap (.sumFst (Fin k)) ⊓ Ω.bases k ι n)))
    fun ε p => (h ε p).imp fun X => .imp fun B h => ⟨h.1, h.2.1, (t.tendsto_excess₂ (to_ψ h.2.1.neutral)).eventually_le_const h.2.2⟩
  exact ⟨X, h, (t.le_iff (to_ψ h.neutral)).2 (tendsto_zero (by simp) e)⟩

theorem exists_sec (V : Ω.Locus) (k : ℕ) (o : On Ω.Sᶜ Y) : ∃ X, Ω.Const X ∧ Ω.Has V X Y ∧ Ω.sec V k Y = Ω.ψ k X := by
  obtain ⟨X, h, l⟩ := exists_of_approx (Y := Y) (V := V) (U := Ω.sec V k Y) fun ε p => by
    obtain ⟨_, ⟨X, h, rfl⟩, d⟩ := Metric.mem_closure_iff.1 (rising (V := V) (k := k) o).spec.1 ε p
    exact ⟨X, Y, by simpa, h, (excess_le_dist₂ ..).trans_lt d⟩
  obtain ⟨Z, c, z, l'⟩ := h.const
  exact ⟨Z, c, z, (l.trans (ψ_le_of_near h.neutral c (.of_le l'))).antisymm z.le_sec⟩

theorem strict_sec (o : On Ω.Sᶜ Y) : Ω.Λ.Strict (Ω.sec V k Y) := by obtain ⟨X, c, -, e⟩ := exists_sec V k o; exact e ▸ strict_ψ c.neutral

theorem sec_mono (o : On Ω.Sᶜ B) (o' : On Ω.Sᶜ Y) (l : B ≤ Y) : Ω.sec V k B ≤ Ω.sec V k Y := by
  obtain ⟨X, -, h, e⟩ := exists_sec V k o; exact e ▸ (h.mono o' l).le_sec

theorem sec_locus (o : On Ω.Sᶜ Y) (l : ∀ n, V.J n ≤ V'.J n) : Ω.sec V k Y ≤ Ω.sec V' k Y := by
  obtain ⟨X, -, h, e⟩ := exists_sec V k o; exact e ▸ (h.locus l).le_sec

theorem Γ_le (o : On Ω.Sᶜ Y) : Ω.Γ k Y ≤ Ω.sec V k Y := sec_locus o (by simp)

theorem sec_inf (o : On Ω.Sᶜ Y) (o' : On Ω.Sᶜ B) : Ω.sec V k (Y ⊓ B) = Ω.sec V k Y ⊓ Ω.sec V k B := by
  refine le_antisymm (le_inf (sec_mono (by in_class) o inf_le_left) (sec_mono (by in_class) o' inf_le_right)) ?_
  obtain ⟨X, c, h, e⟩ := exists_sec V k o
  obtain ⟨X', c', h', e'⟩ := exists_sec V k o'
  rw [e, e', ← ψ_inf c c']; exact (h.inf h').le_sec

theorem map_sec_le (f : Mat ι κ) (o : On Ω.Sᶜ Y) {Z} (o' : On Ω.Sᶜ Z) (l : Y.map f ≤ Z) : (Ω.sec V k Y).map (f.right (Fin k)) ≤ Ω.sec V k Z := by
  obtain ⟨X, c, h, e⟩ := exists_sec V k o
  obtain ⟨X', c', h', l⟩ := ((h.map f).mono o' l).const
  refine le_trans ?_ h'.le_sec
  rw [map_le_iff, ← ψ_comap c', e]; exact ψ_le_of_near c.neutral (c'.comap f) (.of_le fun n => map_le_iff.1 (l n))

theorem sec_comap (f : Mat κ ι) (o : On Ω.Sᶜ Y) : Ω.sec V k (Y.comap f) = (Ω.sec V k Y).comap (f.right (Fin k)) := by
  refine le_antisymm (map_le_iff.1 (map_sec_le f (by in_class) o (map_le_iff.2 le_rfl))) ?_
  obtain ⟨X, c, h, e⟩ := exists_sec V k o
  rw [e, ← ψ_comap c]; exact (h.comap f).le_sec

theorem perm_sec_le (o : On Ω.Sᶜ Y) (f : ∀ s ∈ Ω.S, g s = s) : perm g (Ω.sec V k Y) ≤ Ω.sec V k (perm g Y) := by
  obtain ⟨X, c, h, e⟩ := exists_sec V k o
  rw [e, ← ψ_perm c.neutral f]; exact (h.perm f).le_sec

theorem sec_widen (o : On Ω.Sᶜ Y) (l : j ≤ k) : (Ω.sec V k Y).comap ((Mat.widen l).left ι) = Ω.sec V j Y := by
  obtain ⟨X, c, h, e⟩ := exists_sec V k o
  obtain ⟨X', c', h', e'⟩ := exists_sec V j o
  apply le_antisymm
  · rw [e, ψ_widen c]; exact h.le_sec
  · rw [e', ← ψ_widen c' l]; exact Lin.Sub.comap_mono _ h'.le_sec

theorem right_le_Γ (s : Ω.Λ.Strict Y) (o : On Ω.Sᶜ Y) : Y.right (Fin k) ≤ Ω.Γ k Y := by
  obtain ⟨G, g, c⟩ := exists_neutral s o
  exact (right_le_ψ g c).trans (has_all.2 ⟨G, g, .of_le c (fun n => Ω.off_base (g.off n)) fun _ => le_rfl⟩).le_sec

@[simp] theorem Γ_top : Ω.Γ k (⊤ : Ω.L'.Sub ι) = ⊤ := by simpa using right_le_Γ (k := k) (Y := (⊤ : Ω.L'.Sub ι)) (by simp) (by simp)

theorem Const.psi_inf_segmentCutSequence_pow (c : Ω.Const X) : (Ω.ψ k fun n => X n ⊓ (Ω.SegmentCutSequence k n).pow ι) = Ω.ψ k X := by simp [ψ_inf c (Ω.const_cuts ..), psi_segmentCutSequence_pow]

theorem Δ_bot (l : x ≤ k) : Ω.Δ k x ⊥ = (Ω.T k x).left ι := by
  obtain ⟨X, c, h, e⟩ := exists_sec (Y := (⊥ : Ω.L'.Sub ι)) (Ω.along (Ω.seg x)) k (by simp)
  rw [← psi_segmentCutSequence_pow]
  refine le_antisymm ?_ (Rep.bot.has (V := Ω.along (Ω.seg x)) ((val_cuts (Ω.wide_seg x).le).pow ι) fun _ => le_sup_right).le_sec
  have z := (h.locus (V' := Ω.along (Ω.arc k x)) fun n => Finset.inf_mono (Ω.arc_subset n)).near_zero (Ω.tendsto_arc l)
  rw [Δ, e, ← c.psi_inf_segmentCutSequence_pow]
  refine ψ_le_of_near (c.inf (Ω.const_cuts (Ω.seg k) ι)).neutral (Ω.const_cuts (Ω.seg x) ι)
    ((z.inf (.refl fun n => (Ω.SegmentCutSequence k n).pow ι)).trans (.of_le fun n => ?_))
  simp only [cuts]; rw [← pow_inf, ← Ω.seg_union l n, Finset.inf_union, inf_comm]

theorem exc_delta_inf_le_mul_res_sub (o : On Ω.Sᶜ B) (o' : On Ω.Sᶜ Y) (le : B ≤ Y) (l : x' ≤ x) :
    exc (Ω.Δ k x' Y ⊓ Ω.Δ k x B) (Ω.Δ k x' B) ≤ (x - x') * (Ω.res Y - Ω.res B) := le_of_forall_gt_imp_ge_of_dense fun r p => by
  obtain ⟨X, c, h, e⟩ := exists_sec (Ω.along (Ω.seg x')) k o'
  obtain ⟨X', c', h', e'⟩ := exists_sec (Ω.along (Ω.seg x)) k o
  obtain ⟨K, v, g⟩ := (h.locus (V' := Ω.along (Ω.arc x x')) fun n => Finset.inf_mono (Ω.arc_subset n)).cut o le (Ω.tendsto_arc l) p
  obtain ⟨K', d, v, ge⟩ := v.const
  have u := h'.union (V'' := Ω.along (Ω.seg x')) (fun n => by simp [← Ω.seg_union l n, Finset.inf_union]) v
  refine (excess_mono₃ (by rw [ψ_inf c c', ← e, ← e']) u.le_sec).trans (le_of_tendsto ((c.inf c').tendsto (c'.inf d) k) (g.mono fun n g => ?_))
  refine le_trans (div_le_div_of_nonneg_right ?_ (Ω.u_pos n).le) g
  rw [inf_comm _ (K' n), excess_inf_of_le₃ (by order)]; exact excess_mono₃ (by order) (ge n)

theorem le_sec_of_tendsto {Z : ℕ → Ω.L'.Sub ι} (o : ∀ m, On Ω.Sᶜ (Z m)) (t : Tendsto Z atTop (𝓝 Y)) (l : ∀ m, U ≤ Ω.sec V k (Z m)) :
    U ≤ Ω.sec V k Y := by
  refine (exists_of_approx (Y := Y) (V := V) (U := U) fun ε p => ?_).elim fun _ h => h.2.trans h.1.le_sec
  obtain ⟨m, d⟩ := (Metric.tendsto_nhds.1 t ε p).exists
  obtain ⟨X, -, h, e⟩ := exists_sec V k (o m)
  exact ⟨X, _, d, h, by rwa [← e, excess_eq_zero₂.2 (l m)]⟩

end GaussianFoundations.RiemannRochFamily.Tower
