-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Filter
variable {Ω J : Type*}

theorem neBot_chain {H : Filter Ω} [H.NeBot] {K : J → Filter Ω} (h : ∀ i, (H ⊓ K i).NeBot) (t : ∀ i j, K i ≤ K j ∨ K j ≤ K i) :
    (H ⊓ ⨅ i, K i).NeBot := by
  cases isEmpty_or_nonempty J; simpa [iInf_of_empty]
  rw [inf_iInf]
  exact iInf_neBot_of_directed' (fun i j => (t i j).elim (⟨i, le_rfl, inf_le_inf_left _ ·⟩) (⟨j, inf_le_inf_left _ ·, le_rfl⟩)) h

section
variable [LinearOrder J] (F : Filter Ω) (f : J → Ω → ℝ)

/-- `F ⊓ ⨅ i < j, ⨅ c < f i x, 𝓟 {y | c ≤ f i y}`, as used in `TestsBoundedBy.tendsto_lexNearMaxFilter`, `TestsBoundedBy.Tilt.le_lexNearMaxFilter`. -/
def lexNearMaxFilter (x : Ω) (j : J) : Filter Ω := F ⊓ ⨅ i < j, ⨅ c < f i x, 𝓟 {y | c ≤ f i y}

/-- `∀ j, ∀ c > f j x, ∀ᶠ y in lexNearMaxFilter F f x j, f j y ≤ c`, as used in `TestsBoundedBy.exists_optimal`, `TestsBoundedBy.Tilt.mean_le`. -/
def Optimal (x : Ω) : Prop := ∀ j, ∀ c > f j x, ∀ᶠ y in lexNearMaxFilter F f x j, f j y ≤ c

theorem tendsto_lexNearMaxFilter {u : Ω → Ω} (x j) (t : Tendsto u F F) (h : ∀ i < j, ∀ y, f i (u y) = f i y) :
    Tendsto u (lexNearMaxFilter F f x j) (lexNearMaxFilter F f x j) := by
  rw [tendsto_iff_comap] at *
  simp +contextual only [lexNearMaxFilter, comap_inf, comap_iInf, comap_principal, Set.preimage_ofPred_eq, h]; gcongr

theorem exists_optimal [WellFoundedLT J] [F.NeBot] : ∃ G ≤ F, G.NeBot ∧
    (∀ j (u : Ω → Ω) c, Tendsto u F F → (∀ i < j, ∀ y, f i (u y) = f i y) → (∀ y, c ≤ f j (u y)) → ∀ d < c, ∀ᶠ y in G, d ≤ f j y) ∧
    ∀ x, (∀ j c, (∀ᶠ y in G, c ≤ f j y) → c ≤ f j x) → Optimal F f x := by
  let step (H : Filter Ω) (j : J) := H ⊓ ⨅ d : {d // ∃ c > d, ∃ᶠ y in H, c ≤ f j y}, 𝓟 {y | d.1 ≤ f j y}
  obtain ⟨G, e⟩ : ∃ G : J → Filter Ω, ∀ j, G j = step (F ⊓ ⨅ i : Set.Iio j, G i) j :=
    ⟨(wellFounded_lt (α := J)).fix (C := fun _ => Filter Ω) fun j G => step (F ⊓ ⨅ i : Set.Iio j, G i.1 i.2) j, WellFounded.fix_eq _ _⟩
  let H (j : J) := F ⊓ ⨅ i : Set.Iio j, G i
  have le j : G j ≤ H j := (e j).trans_le inf_le_left
  have anti : Antitone G := antitone_iff_forall_lt.2 fun i j l => (le j).trans (inf_le_of_right_le (iInf_le_of_le ⟨i, l⟩ le_rfl))
  have total i j := (le_total j i).imp (@anti _ _) (@anti _ _)
  have ne j : (H j).NeBot ∧ (F ⊓ G j).NeBot := by
    induction j using WellFoundedLT.induction with | _ j ih
    have : (H j).NeBot := neBot_chain (fun i => (ih i i.2).2) fun _ _ => total ..
    rw [inf_eq_right.2 ((le j).trans inf_le_left), e]
    exact ⟨this, neBot_chain (fun ⟨d, c, l, h⟩ => frequently_iff_neBot.1 (h.mono fun _ => l.le.trans)) fun a b =>
      (le_total b.1 a.1).imp (fun l => principal_mono.2 fun _ => l.trans) fun l => principal_mono.2 fun _ => l.trans⟩
  have ev {j c d} (l : d < c) (h : ∃ᶠ y in H j, c ≤ f j y) : ∀ᶠ y in F ⊓ ⨅ j, G j, d ≤ f j y :=
    mem_inf_of_right (mem_iInf_of_mem j (e j ▸ mem_inf_of_right (mem_iInf_of_mem ⟨d, c, l, h⟩ (mem_principal_self _))))
  refine ⟨F ⊓ ⨅ j, G j, inf_le_left, neBot_chain (ne · |>.2) total, fun j u c t h l d lt => ev lt ?_, fun x h j c l => ?_⟩
  · suffices Tendsto u (H j) (H j) from have := (ne j).1; ‹Tendsto u (H j) (H j)›.frequently (.of_forall l)
    clear l
    induction j using WellFoundedLT.induction with | _ j ih
    refine t.inf (tendsto_iInf_iInf fun i => ?_)
    rw [e]
    exact (ih i i.2 fun k l => h k (l.trans i.2)).inf (tendsto_iInf_iInf fun d => by simp [h i i.2])
  · suffices s : lexNearMaxFilter F f x j ≤ H j by
      obtain ⟨d, a, b⟩ := exists_between l
      exact s ((not_frequently.1 fun r => a.not_ge (h _ _ (ev b r))).mono fun _ => le_of_not_ge)
    clear l
    induction j using WellFoundedLT.induction with | _ j ih
    refine le_inf inf_le_left (le_iInf fun i => ?_)
    rw [e]
    refine le_inf (le_trans (inf_le_inf_left _ (biInf_mono fun k l => l.trans i.2)) (ih i i.2)) (le_iInf fun ⟨d, c, l, r⟩ => ?_)
    obtain ⟨m, a, b⟩ := exists_between l
    exact inf_le_of_right_le (iInf₂_le_of_le i.1 i.2 (iInf₂_le_of_le d (a.trans_le (h _ _ (ev b r))) le_rfl))

end

variable {C : Type*} {T : C → Type*} [∀ c, Fintype (T c)] (l : Filter C) (w : ∀ c, T c → ℝ) (B : ∀ c, T c → Ω) (hw : ∀ c j, 0 ≤ w c j)

open Classical in
/-- Construction for lexicographic maximum used in `TestsBoundedBy.likely_ge`, `TestsBoundedBy.likely_mean`. -/
def likely : Filter Ω where
  sets := {A | ∀ γ > 0, ∀ᶠ c in l, ∑ j, w c j * (if B c j ∈ A then 0 else 1) ≤ γ}
  univ_sets γ p := by simp [p.le]
  sets_of_superset h s γ p := (h γ p).mono fun c => le_trans <| Finset.sum_le_sum fun j _ => by
    have := hw c j; have := @s (B c j); split_ifs <;> simp_all
  inter_sets h h' γ p := by
    filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with c a b
    grw [← add_halves γ, ← add_le_add a b, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by have := hw c j; split_ifs <;> simp_all

variable {l w B hw} {m : ℝ} (mass : ∀ c, ∑ j, w c j = m)
include mass

theorem likely_mean {A : ℝ → Set Ω} (h : ∀ δ > 0, A δ ∈ likely l w B hw) (M : ℝ) {γ : ℝ} (p : 0 < γ) :
    ∃ δ > 0, ∀ᶠ c in l, ∀ x : T c → ℝ, (∀ j, x j ≤ M) → (∀ j, B c j ∈ A δ → x j ≤ δ) → ∑ j, w c j * x j ≤ γ := by
  classical
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt p (m + |M|)
  refine ⟨δ, q, (h δ q δ q).mono fun c s x a b => ?_⟩
  calc _ ≤ ∑ j, (w c j * δ + |M| * (w c j * if B c j ∈ A δ then 0 else 1)) := Finset.sum_le_sum fun j _ => by
        have := hw c j; split_ifs with k; exacts [by nlinarith [b j k], by nlinarith [a j, le_abs_self M]]
    _ ≤ γ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mass]; grw [s]; linarith

variable {f : Ω → ℝ} {M v : ℝ} (bdd : ∀ᶠ c in l, ∀ j, f (B c j) ≤ M) (h : ∀ d > v, ∀ᶠ y in likely l w B hw, f y ≤ d)
include bdd h

theorem likely_excess {γ : ℝ} (p : 0 < γ) : ∀ᶠ c in l, ∑ j, w c j * max (f (B c j) - v) 0 ≤ γ := by
  obtain ⟨δ, q, e⟩ := likely_mean mass (fun δ p => h (v + δ) (by linarith)) (max (M - v) 0) p
  filter_upwards [e, bdd] with c e b
  exact e _ (fun j => by grw [b j]) fun j m => max_le (sub_le_iff_le_add'.2 m) q.le

theorem likely_ge (mean : ∀ γ > 0, ∀ᶠ c in l, -γ ≤ ∑ j, w c j * (f (B c j) - v)) : ∀ d < v, ∀ᶠ y in likely l w B hw, d ≤ f y := by
  intro d lt γ p
  have q := half_pos (mul_pos (sub_pos.2 lt) p)
  filter_upwards [mean _ q, likely_excess mass bdd h q] with c a b
  refine le_of_mul_le_mul_left (le_trans (b := ∑ j, (w c j * max (f (B c j) - v) 0 - w c j * (f (B c j) - v))) ?_ ?_) (sub_pos.2 lt)
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    have := hw c j; split_ifs with k
    exacts [by nlinarith [le_max_left (f (B c j) - v) 0], by nlinarith [le_max_right (f (B c j) - v) 0, not_le.1 (show ¬d ≤ _ from k)]]
  · rw [Finset.sum_sub_distrib]; linarith

end GaussianFoundations.TestsBoundedBy
