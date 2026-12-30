-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.LimitCategory.TameSequences

noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits Statement Bridge Filter Topology

theorem exists_best {α : ℕ → Type} (d ρ : ∀ n, α n → ℝ) (x : ∀ n, α n) (z : ∀ n, ρ n (x n) = 0) (pos : ∀ n y, 0 ≤ ρ n y) {A B : ℝ}
    (hA : ∀ᶠ n in hyperfilter ℕ, A ≤ d n (x n)) (hB : ∀ᶠ n in hyperfilter ℕ, ∀ y, d n y ≤ B) : ∃ y : ∀ n, α n,
    Tendsto (fun n => ρ n (y n)) (hyperfilter ℕ) (𝓝 0) ∧ ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ n in hyperfilter ℕ, ∀ z, d n z - d n (y n) - a * ρ n z ≤ ε := by
  let S := {t | ∀ δ > 0, ∀ᶠ n in hyperfilter ℕ, ∃ y, ρ n y < δ ∧ t ≤ d n y}
  obtain ⟨s, h⟩ := Real.exists_isLUB (s := S) ⟨A, fun δ p => hA.mono fun n h => ⟨x n, z n ▸ p, h⟩⟩
    ⟨B, fun t h => let ⟨_, ⟨y, _, l⟩, k⟩ := ((h 1 one_pos).and hB).exists; l.trans (k y)⟩
  have near n : ∃ y, ∀ z, max (ρ n y) (s - d n y) < max (ρ n z) (s - d n z) + 1 / (n + 1) := by
    have : Nonempty _ := ⟨x n⟩
    refine (exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ y, max (ρ n y) (s - d n y)) (Nat.one_div_pos_of_nat (n := n)))).imp fun y l z => l.trans_le ?_
    gcongr ?_ + _; exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => le_max_of_le_left (pos ..)⟩ z
  choose y hy using near
  have k ε (p : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, ρ n (y n) < ε ∧ s - d n (y n) < ε := by
    obtain ⟨t, m, l, -⟩ := h.exists_between_sub_self (half_pos p)
    filter_upwards [m _ (half_pos p), Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos p))] with n ⟨z, a, b⟩ c
    have := hy n z; generalize 1 / (n + 1 : ℝ) = u at *; grind
  refine ⟨y, tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le (pos ..), fun ε p => (k ε p).mono fun _ => And.left⟩, fun ε p => ?_⟩
  have : s + ε / 2 ∉ S := fun m => by linarith [h.1 m]
  simp only [S, Set.mem_ofPred, not_forall, ← Ultrafilter.eventually_not, not_exists, not_and, not_le] at this
  obtain ⟨δ, q, l⟩ := this
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((B - s) / δ)] with a u v
  filter_upwards [l, k _ (half_pos p), hB] with n l k b z
  rw [div_le_iff₀ q] at v
  rcases lt_or_ge (ρ n z) δ with c | c
  exacts [by nlinarith [l z c, pos n z], by nlinarith [b z]]

variable {ξ : ℕ → ℝ} {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {E F K : TameSeq C ξ}

theorem exists_between (f : E ⟶ F) (A X : ∀ n, Subobject (E.obj n)) (l : ∀ n, X n ∈ Set.Icc (A n) (ker (f.hom n))) {g : ℕ → ℝ} {c}
    (t : Tendsto (fun n => g n / (ξ n).exp) (hyperfilter ℕ) (𝓝 c)) (d : ∀ n, g n ≤ sz degree (X n)) : ∃ Y : ∀ n, Subobject (E.obj n),
    (∀ n, A n ≤ Y n ∧ Y n ≤ ker (f.hom n)) ∧ Tendsto (fun n => sz rank (Y n) - sz rank (X n)) (hyperfilter ℕ) (𝓝 0) ∧
      IsTame C ξ (fun n => cokernel (Y n).arrow) ∧ (A = ⊥ → IsTame C ξ fun n => Y n) := by
  obtain ⟨y, r, h⟩ := exists_best (α := fun n => Set.Icc (A n) (ker (f.hom n))) (fun n Z => sz degree Z.1 / (ξ n).exp)
    (fun n Z => |sz rank Z.1 - sz rank (X n)|) (fun n => ⟨_, l n⟩) (by simp) (by simp) (A := c - 1) (B := positivePartIntegral (law E) 0 + 1)
    ((t.eventually_const_le (sub_one_lt c)).mono fun n h => by grw [h, d])
    (((to_h₀ E 0).eventually_le_const (lt_add_one _)).mono fun n h Z => by grw [← h, ← le_h₀ (isBundle_obj E n) _ Z.1]; simp [sz, chi])
  choose Y a b s e m using fun n => saturate (y n).2.2 (subbundle_ker (isBundle_obj F n) _)
  simp only [← e] at r
  have key {g : ℕ → ℝ → ℝ} (k : ∀ n w, 0 ≤ w → ∃ Z, A n ≤ Z ∧ Z ≤ ker (f.hom n) ∧
      g n w ≤ sz degree Z - sz degree (Y n) - w * |sz rank Z - sz rank (Y n)|) : Slight ξ g := by
    refine (Slight.add (g := fun n w => g n w - w * |sz rank (Y n) - sz rank (X n)|) (fun ε p => ?_) (.mul r)).mono (by simp)
    filter_upwards [h ε p, eventually_ge_atTop 0] with a h u
    filter_upwards [h] with n h
    have u := mul_nonneg u (ξ n).exp_nonneg
    obtain ⟨Z, l, l', k⟩ := k n _ u
    refine le_trans ?_ (h ⟨Z, l, l'⟩)
    field_simp; nlinarith [m n, abs_sub_le (sz rank Z) (sz rank (Y n)) (sz rank (X n))]
  refine ⟨Y, fun n => ⟨(y n).2.1.trans (a n), b n⟩, (tendsto_zero_iff_abs_tendsto_zero _).2 r, tame_of s (bounded E fun n => ?_) ?_ ?_, ?_⟩
  · linarith [adds rank (isShortExact_iff.1 (isShortExact_arrow (Y n))).2.2, Rules.rank_nonneg (Y n : C n)]
  · refine ((key (g := fun n w => h₀ (cokernel (Y n).arrow) (-w) - h₀ (F.obj n) (-w)) fun n w _ => ?_).add (upper F)).mono (by simp)
    obtain ⟨Z, l, e, -⟩ := exists_h₀_quot (s n) (-w)
    refine ⟨_, ((y n).2.1.trans (a n)).trans (le_inf l (b n)), inf_le_right, ?_⟩
    grw [e, ← sz_add _ (f.hom n) Z, le_h₀ (isBundle_obj F n), abs_of_nonneg (sub_nonneg.2 (rank_mono (le_inf l (b n))))]
    simp only [sz, chi]; linarith
  · refine (lower E).mono fun n w _ => ?_
    obtain ⟨Z, -, -, e⟩ := exists_h₀_quot (s n) w
    grw [e, le_h₀ (isBundle_obj E n), h₁_eq_chi (isBundle_obj E n)]
  · rintro rfl
    refine tame_sub E Y (key fun n w _ => ?_)
    obtain ⟨Z, l, e⟩ := exists_h₀_sub (isBundle_obj E n) w (Y n)
    refine ⟨Z, bot_le, l.trans (b n), ?_⟩
    rw [h₁_eq (bundle_mono (isBundle_obj E n) (Y n).arrow), ← e, abs_of_nonpos (sub_nonpos.2 (rank_mono l))]
    simp only [sz, chi]; linarith

/-- `∀ n, IsShortExact (k.hom n) (e.hom n)`, as used in `Cat.Build.factor`, `Cat.Build.Short.zero`. -/
def Short (k : K ⟶ E) (e : E ⟶ F) : Prop := ∀ n, IsShortExact (k.hom n) (e.hom n)

/-- Predicate for optimal representatives used in `Cat.Build.factor`, `Cat.Build.Thin.le`. -/
def Thin (f : E ⟶ F) : Prop := Tendsto (fun n => sz rank (ker (f.hom n))) (hyperfilter ℕ) (𝓝 0)

theorem factor (f : E ⟶ F) : ∃ (K I : TameSeq C ξ) (k : K ⟶ E) (e : E ⟶ I) (m : _), Short k e ∧ Thin m ∧ e ≫ m = f := by
  obtain ⟨Y, l, r, q, t⟩ := exists_between f ⊥ (fun n => ker (f.hom n)) (fun _ => ⟨bot_le, le_rfl⟩) (g := fun n => degree (E.obj n) - h₀ (F.obj n) 0)
    (((to_degree E).sub (to_h₀ F 0)).congr (by simp [sub_div])) fun n => by
      grw [← le_h₀ (isBundle_obj F n) 0 (subobjectImage (f.hom n) ⊤), ← sz_ker degree (f.hom n)]; simp [sz, chi]
  have z n : (Y n).arrow ≫ f.hom n = 0 := elementMap_ext fun a => by simpa using le_iff_elems.1 (l n).2 _ ⟨a, rfl⟩
  refine ⟨⟨_, t rfl⟩, ⟨_, q⟩, ⟨fun n => (Y n).arrow⟩, ⟨fun _ => cokernel.π _⟩, ⟨fun n => cokernel.desc _ _ (z n)⟩, fun _ => isShortExact_arrow _,
    (neg_zero (G := ℝ) ▸ r.neg).congr fun n => ?_, term_ext fun _ => cokernel.π_desc ..⟩
  change _ = sz rank (ker (cokernel.desc _ _ (z n)))
  have := sz_ker rank (cokernel.desc _ _ (z n))
  rw [img_top, ← image_eq (cokernel.π _) (cokernel.π_desc ..).symm, ← img_top] at this
  linarith [sz_ker rank (f.hom n), adds rank (isShortExact_iff.1 (isShortExact_arrow (Y n))).2.2]

theorem exists_quotient (r : K ⟶ E) : ∃ (Q : TameSeq C ξ) (q : E ⟶ Q), r ≫ q = 0 ∧
    Tendsto (fun n => sz rank (subobjectImage (r.hom n) ⊤) + sz rank (subobjectImage (q.hom n) ⊤)) (hyperfilter ℕ) (𝓝 (num E).1) := by
  obtain ⟨Y, l, t, q, -⟩ := exists_between (0 : E ⟶ E) (fun n => subobjectImage (r.hom n) ⊤) _
    (fun n => ⟨le_rfl, show _ ≤ ker 0 by simp [le_iff_elems]⟩) (g := fun n => degree (K.obj n) - h₀ (K.obj n) 0)
    (((to_degree K).sub (to_h₀ K 0)).congr (by simp [sub_div])) fun n => by
      grw [← le_h₀ (isBundle_obj K n) 0 (ker (r.hom n)), ← sz_ker degree (r.hom n)]; simp [sz, chi]
  refine ⟨⟨_, q⟩, ⟨fun _ => cokernel.π _⟩, term_ext fun n => ?_, (sub_zero (num E).1 ▸ (to_rank E).sub t).congr fun n => ?_⟩
  · change r.hom n ≫ cokernel.π _ = 0
    exact elementMap_ext fun a => by simpa [cokernel_eq_zero] using le_iff_elems.1 (l n).1 (el (r.hom n) a)
  · change _ = _ + sz rank (subobjectImage (cokernel.π (Y n).arrow) ⊤)
    linarith [sz_ker rank (cokernel.π (Y n).arrow), sz_exact rank (isShortExact_iff.1 (isShortExact_arrow (Y n))).2.2]

end GaussianFoundations.Cat.Build
