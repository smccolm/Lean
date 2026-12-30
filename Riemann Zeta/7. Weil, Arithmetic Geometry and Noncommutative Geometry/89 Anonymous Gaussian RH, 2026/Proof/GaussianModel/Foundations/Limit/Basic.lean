-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.Defs

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin} {C : ℝ}
  {X X' : ∀ n, (L n).Sub ι} {Y Y' : L'.Sub ι}

section
variable [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L'] {Λ : Limit 𝒰 L c L'}

theorem Tame.of_ht_le (h : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) / c n ≤ C) : Tame 𝒰 c X :=
  fun _ e => ⟨C, h.mono fun n h => ⟨X n, h.1, by simpa using e.le, h.2⟩⟩

theorem Tame.of_near (h : ∀ ε > 0, ∃ X' : ∀ n, (L n).Sub ι, Tame 𝒰 c X' ∧ ∀ᶠ n in 𝒰, dist (X' n) (X n) ≤ ε) : Tame 𝒰 c X := fun ε e => by
  obtain ⟨X', t, d⟩ := h _ (half_pos e)
  obtain ⟨C, h⟩ := t _ (half_pos e)
  refine ⟨C, ?_⟩
  filter_upwards [d, h] with n d ⟨Z, b, d', h⟩
  exact ⟨Z, b, by linarith [dist_triangle Z (X' n) (X n)], h⟩

namespace Limit

theorem to_bot (Λ : Limit 𝒰 L c L') : Λ.To (ι := ι) (fun _ => ⊥) ⊥ := by
  have e (L : Lin) : map (0 : Mat ι ι) (⊤ : L.Sub ι) = ⊥ := by ext; simp [eq_comm]
  simpa only [e] using Λ.to_map (0 : Mat ι ι) Λ.to_top

namespace To

protected theorem inf (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => X n ⊓ X' n) (Y ⊓ Y') := Λ.to_inf h h'
protected theorem map (h : Λ.To X Y) (f : Mat ι κ) : Λ.To (fun n => (X n).map f) (Y.map f) := Λ.to_map f h
protected theorem comap (h : Λ.To X Y) (f : Mat κ ι) : Λ.To (fun n => (X n).comap f) (Y.comap f) := Λ.to_comap f h
protected theorem prod {X'} {Y' : L'.Sub κ} (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => (X n).prod (X' n)) (Y.prod Y') :=
  (h.comap _).inf (h'.comap _)
protected theorem sup (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => X n ⊔ X' n) (Y ⊔ Y') := by
  simp only [Lin.Sub.sup_eq_map]; exact (h.prod h').map _

protected theorem finsetInf {β : Type*} {s : Finset β} {X : β → ∀ n, (L n).Sub ι} {Y} (h : ∀ a ∈ s, Λ.To (X a) (Y a)) :
    Λ.To (fun n => s.inf (X · n)) (s.inf Y) := by
  induction s using Finset.cons_induction with
  | empty => exact Λ.to_top
  | cons a s _ ih => simp only [Finset.inf_cons]; exact (h a (by simp)).inf (ih fun a m => h a (by simp [m]))

protected theorem finsetSup {β : Type*} {s : Finset β} {X : β → ∀ n, (L n).Sub ι} {Y} (h : ∀ a ∈ s, Λ.To (X a) (Y a)) :
    Λ.To (fun n => s.sup (X · n)) (s.sup Y) := by
  induction s using Finset.cons_induction with
  | empty => exact Λ.to_bot
  | cons a s _ ih => simp only [Finset.sup_cons]; exact (h a (by simp)).sup (ih fun a m => h a (by simp [m]))

protected theorem inter {X : α → ∀ n, (L n).Sub ι} {Y} (h : ∀ a, Λ.To (X a) (Y a)) : Λ.To (fun n => inter (X · n)) (inter Y) :=
  To.finsetInf fun a _ => h a
protected theorem pi {X : α → ∀ n, (L n).Sub ι} {Y} (h : ∀ a, Λ.To (X a) (Y a)) : Λ.To (fun n => Lin.Sub.pi (X · n)) (Lin.Sub.pi Y) :=
  To.inter fun a => (h a).comap _
protected theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a n, (L n).Sub (ι a)} {Y : ∀ a, L'.Sub (ι a)} (h : ∀ a, Λ.To (X a) (Y a)) :
    Λ.To (fun n => sigma (X · n)) (sigma Y) := To.inter fun a => (h a).comap _
protected theorem reindex (h : Λ.To X Y) (e : ι ≃ κ) : Λ.To (fun n => (X n).reindex e) (Y.reindex e) := h.comap _
protected theorem left (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).left κ) (Y.left κ) := To.inter fun _ => h.comap _
protected theorem right (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).right κ) (Y.right κ) := To.inter fun _ => h.comap _
protected theorem pow {X} {Y : L'.Sub Unit} (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).pow κ) (Y.pow κ) :=
  To.inter fun _ => h.comap _
protected theorem tens {X'} {Y' : L'.Sub κ} (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => (X n).tens (X' n)) (Y.tens Y') :=
  (h.left _).inf (h'.right _)

theorem congr_dist (h : Λ.To X Y) (e : Tendsto (fun n => dist (X' n) (X n)) 𝒰 (𝓝 0)) : Λ.To X' Y := Λ.to_congr h e
theorem congr (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, X n = X' n) : Λ.To X' Y :=
  h.congr_dist (tendsto_const_nhds.congr' (e.mono fun n e => by simp [e]))

theorem tendsto_rk (h : Λ.To X Y) : Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y)) := Λ.tendsto_rk h
theorem tendsto_excess₂ (h : Λ.To X Y) (h' : Λ.To X' Y') : Tendsto (fun n => exc (X n) (X' n)) 𝒰 (𝓝 (exc Y Y')) :=
  (h.sup h').tendsto_rk.sub h'.tendsto_rk
theorem tendsto_dist (h : Λ.To X Y) (h' : Λ.To X' Y') : Tendsto (fun n => dist (X n) (X' n)) 𝒰 (𝓝 (dist Y Y')) :=
  (h.tendsto_excess₂ h').add (h'.tendsto_excess₂ h)
theorem dist_zero (h : Λ.To X Y) (h' : Λ.To X' Y) : Tendsto (fun n => dist (X n) (X' n)) 𝒰 (𝓝 0) := by simpa using h.tendsto_dist h'

theorem le_iff (h : Λ.To X Y) (h' : Λ.To X' Y') : Y ≤ Y' ↔ Tendsto (fun n => exc (X n) (X' n)) 𝒰 (𝓝 0) := by
  rw [← excess_eq_zero₂]; exact ⟨fun e => e ▸ h.tendsto_excess₂ h', tendsto_nhds_unique (h.tendsto_excess₂ h')⟩
theorem le' (h : Λ.To X Y) (h' : Λ.To X' Y') (e : ∀ᶠ n in 𝒰, X n ≤ X' n) : Y ≤ Y' :=
  (h.le_iff h').2 (tendsto_const_nhds.congr' (e.mono fun _ e => (excess_eq_zero₂.2 e).symm))
theorem le (h : Λ.To X Y) (h' : Λ.To X' Y') (e : ∀ n, X n ≤ X' n) : Y ≤ Y' := h.le' h' (.of_forall e)
theorem unique (h : Λ.To X Y) (h' : Λ.To X Y') : Y = Y' := (h.le h' fun _ => le_rfl).antisymm (h'.le h fun _ => le_rfl)

theorem ht_le_of_tendsto {a : I → ℝ} (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) / c n ≤ a n) (t : Tendsto a 𝒰 (𝓝 C)) :
    Bdl Y ∧ ht Y ≤ C := (Λ.ht_le_iff h).2 fun ε p => by
  filter_upwards [e, t.eventually_le_const (lt_add_of_pos_right C p)] with n e t
  exact ⟨X n, e.1, by simpa using p.le, e.2.trans t⟩

theorem ht_le (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) / c n ≤ C) : Bdl Y ∧ ht Y ≤ C := h.ht_le_of_tendsto e tendsto_const_nhds

theorem tame (h : Λ.To X Y) : Tame 𝒰 c X := .of_near fun ε e => by
  obtain ⟨Y', b, d⟩ := (Degrees.dense (L := L')).exists_dist_lt Y e
  obtain ⟨X', h'⟩ := Λ.exists_to Y'
  exact ⟨X', fun ε e => ⟨_, (Λ.ht_le_iff h').1 ⟨b, le_rfl⟩ ε e⟩, (h'.tendsto_dist h).eventually_le_const (by rwa [dist_comm])⟩

theorem tendsto_vol (h : Λ.To X Y) (D : ι → L'.Div) : Tendsto (fun n => vol (fun i => Λ.term n (D i)) (X n) / c n) 𝒰 (𝓝 (vol D Y)) :=
  Λ.tendsto_vol D h

theorem tendsto_lenAt (h : Λ.To X Y) (V : L'.Div) (f : Mat ι κ) :
    Tendsto (fun n => lenAt (Λ.term n V) f (X n) / c n) 𝒰 (𝓝 (lenAt V f Y)) := by
  refine ((h.map (.pair 1 f)).tendsto_vol _).neg.congr fun n => ?_
  rw [lenAt, neg_div]; congr 3; ext1 (_ | _) <;> simp

theorem tendsto_distAt (h : Λ.To X Y) (h' : Λ.To X' Y') {V : L'.Div} (p : ddeg V ≠ 0) :
    Tendsto (fun n => distAt (Λ.term n V) (X n) (X' n)) 𝒰 (𝓝 (distAt V Y Y')) := by
  refine .sub (.sub (((((h.prod h').tendsto_lenAt V _).const_mul 2).div (Λ.tendsto_divisorDegree V) p).congr fun n => ?_) h.tendsto_rk) h'.tendsto_rk
  rw [Pi.div_apply, ← mul_div_assoc, div_div_div_cancel_right₀ (Λ.pos n).ne']

end To

variable (Λ) {D E : L'.Div}

/-- `Classical.epsilon (Λ.To X)`, as used in `Limit.To.lim_eq`, `ModelUltralimit.to_lim`. -/
def lim (X : ∀ n, (L n).Sub ι) : L'.Sub ι := Classical.epsilon (Λ.To X)

variable {Λ} in
theorem To.lim_eq (h : Λ.To X Y) : Λ.lim X = Y := (Classical.epsilon_spec (p := Λ.To X) ⟨Y, h⟩).unique h

/-- Construction for limit used in `Limit.closed_cls`, `Probe.Rich.limit`. -/
def cls (P : ∀ n, Class (L n)) : Class L' where
  Mem Y := ∃ X, Λ.To X Y ∧ ∀ n, P n (X n)
  top := ⟨_, Λ.to_top, fun n => (P n).top⟩
  inf := fun ⟨_, h, p⟩ ⟨_, h', p'⟩ => ⟨_, h.inf h', fun n => (P n).inf (p n) (p' n)⟩
  map := fun ⟨_, h, p⟩ => ⟨_, h.map _, fun n => (P n).map (p n)⟩
  comap := fun ⟨_, h, p⟩ => ⟨_, h.comap _, fun n => (P n).comap (p n)⟩

attribute [simp] term_sup
@[simp] theorem term_inf (n) (D E : L'.Div) : Λ.term n (D ⊓ E) = Λ.term n D ⊓ Λ.term n E := by
  rw [← neg_inj, ← map_neg, neg_inf, neg_inf, term_sup, map_neg, map_neg]
@[simp] theorem term_abs (n) (D : L'.Div) : Λ.term n |D| = |Λ.term n D| := by simp [abs]
theorem div_le_iff : D ≤ E ↔ ∀ n, Λ.term n D ≤ Λ.term n E := by
  simp only [← sup_eq_right, ← term_sup]; exact ⟨fun h _ => by rw [h], Λ.div_ext⟩
theorem div_nonneg_iff : 0 ≤ D ↔ ∀ n, 0 ≤ Λ.term n D := by simpa using Λ.div_le_iff (D := 0) (E := D)

theorem exists_div_of_tendsto {V : ∀ n, (L n).Div} (p : ∀ n, 0 ≤ V n) (t : Tendsto (fun n => ddeg (V n) / c n) 𝒰 (𝓝 C)) :
    ∃ V', (∀ n, Λ.term n V' = V n) ∧ 0 ≤ V' ∧ ddeg V' = C := by
  obtain ⟨V', h⟩ := Λ.exists_div V (C := C + 1) (by simpa only [abs_of_nonneg (p _)] using t.eventually_le_const (lt_add_one C))
  exact ⟨V', h, by simpa [Λ.div_nonneg_iff, h], tendsto_nhds_unique (Λ.tendsto_divisorDegree V') (by simpa only [h])⟩

variable {Λ}

theorem Best.finiteHeight_of_best (h : Λ.Best X Y) : Bdl Y := (h.lim.ht_le_of_tendsto (.of_forall fun n => ⟨h.bdl n, le_rfl⟩) h.tendsto_ht).1

theorem Best.tendsto_deg (h : Λ.Best X Y) (D : ι → L'.Div) :
    Tendsto (fun n => deg (fun i => Λ.term n (D i)) (X n) / c n) 𝒰 (𝓝 (deg D Y)) := by
  simpa only [deg, sub_div] using (h.lim.tendsto_vol D).sub h.tendsto_ht

end Limit
end

namespace ModelUltralimit
variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} {c : ℕ → ℝ} [∀ n, World (L n)] [World L'] (Λ : ModelUltralimit 𝒰 L c L') {X : ∀ n, (L n).Sub ι}

theorem exists_lim (h : Tame 𝒰 c X) : ∃ Y, Λ.To X Y := by
  choose S s e using fun n => Sited.exists_fixed (X n)
  exact Λ.exists_lim_of_on (Set.countable_iUnion s) (fun n => ⟨S n, Set.subset_iUnion S n, s n, e n⟩) h

theorem to_lim (h : Tame 𝒰 c X) : Λ.To X (Λ.lim X) := Classical.epsilon_spec (Λ.exists_lim h)

end ModelUltralimit
end GaussianFoundations
