import GaussianModel.Foundations.Theta.Marks.ValueCharge
import GaussianModel.Foundations.Theta.Marks.AdditiveCharactersLattices

noncomputable section
namespace GaussianFoundations.Theta.Marks
open Ideles hiding Class
open Finset Filter Module
open ZMod (toAddCircle)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {C C' : ℝ}

theorem Bits.dist_le {S Ω c ε δ} {M k : ℕ} [NeZero M] (B : Bits L S Ω (ZMod M) c ε (δ / (2 * k + 3))) (p : 0 < δ)
    (θ : Ω → UnitAddCircle) {φ : Ω → UnitAddCircle} {g : Ω → ZMod M} (h : ∀ ω, dist (φ ω) (toAddCircle (g ω)) ≤ k / M) :
    dist (B.Y ((fun ω => digit M (θ ω)) + g)) (B.Y fun ω => digit M (θ ω + φ ω)) ≤ δ := by
  obtain ⟨A, l, m⟩ := exists_carries M (k + 1)
  refine (B.carry A fun ω => m _ ?_).trans (le_trans (by gcongr; exact_mod_cast l) (mul_div_cancel₀ δ (b := (2 * k + 3 : ℝ)) (by positivity)).le)
  rw [map_sub, Pi.add_apply, map_add, ← dist_eq_norm]
  refine (dist_triangle_left _ _ (θ ω + φ ω)).trans ?_
  grw [dist_add_add_le, dist_digit, dist_digit, h]; apply le_of_eq; push_cast; ring

variable (K) in
theorem exists_marks (H : HasCharges L C) (o : Site) : ∃ c > 0, ∃ ε > 0, ∃ B > 0, ∀ δ > 0, ∀ u : Idele K, (u : Ideles.Class K) ≠ 1 →
    ∀ (W : Set (Idele K)) (F : Finset K), IsCompact W → ∃ (N : ℕ) (y : Adele K → L.Sub Unit), IsTest N y ∧ ∃ s < 1,
      (∀ z, On {o}ᶜ (y z) ∧ Neutral (y z) ∧ rk (y z) = s) ∧ ∀ x ∈ W, ∀ z,
        (∀ t ∈ F, t ≠ 0 → 4 * c ≤ dist (y (site (u * x) z t)) (y z)) ∧ ∃ V : Witness L {o}ᶜ c ε B s,
          ∀ t ∈ F, V.Φ - δ ≤ V.Q.meanOn (y (site x z t)) ∧ -δ ≤ V.R.meanOn (y (site (u * x) z t)) := by
  obtain ⟨c, pc, ε, pε, H⟩ := exists_bits H o
  let B : ℝ := 1 + Fintype.card (Fin (finrank ℚ K))
  refine ⟨c, pc, ε, pε, B, by positivity, fun δ pδ u n W F cW => ?_⟩
  obtain ⟨η, pη, hη, lη⟩ : ∃ η > 0, B / (δ / 2) * η ≤ δ / 2 ∧ η ≤ c :=
    ⟨min (δ / 2 / (B / (δ / 2))) c, by positivity, (le_div_iff₀' (by positivity)).1 (min_le_left ..), min_le_right ..⟩
  obtain ⟨w, free, k, span⟩ := exists_lattice F
  obtain ⟨T, H⟩ := H (η / (2 * ((k + 1) * 2 : ℕ) + 3)) (by positivity)
  have : Nontrivial (Adele K) := arch.domain_nontrivial
  have cont (t : K) : Continuous fun x : Idele K => x.1 * algebraMap K _ t := Units.continuous_val.mul continuous_const
  have one t (m : t ∈ F.erase 0) := eventually_registers continuous_char exists_char cW (w := fun (x : Idele K) (_ : Unit) => (u * x).1 * algebraMap K _ t)
    (fun _ => (cont t).comp (continuous_const_mul u)) (fun x h e => by
      rw [Fintype.sum_unique, ← mul_smul_comm, Units.mul_right_eq_zero, ← map_zsmul, map_eq_zero] at e
      exact funext fun _ => by simpa [ne_of_mem_erase m] using e) T
  have all := eventually_registers continuous_char exists_char cW (w := bases u w)
    (by rintro (j | j); exacts [cont (w j), (cont (w j)).comp (continuous_const_mul u)]) (no_relation n free) T
  obtain ⟨S, one, all⟩ := (((Finset.eventually_all _).2 one).and all).exists
  obtain ⟨b⟩ := H S
  obtain ⟨N, test⟩ := isTest_digits (2 ^ T) (list S)
  let f z ω := digit (2 ^ T) ((list S ω).1 z)
  have carry z x t {g : _ → ZMod (2 ^ T)} (h : ∀ ω, dist ((list S ω).1 (x.1 * algebraMap K _ t)) (toAddCircle (g ω)) ≤ (k + 1) * (2 / (2 ^ T : ℕ))) :
      dist (b.Y (f z + g)) (b.Y (f (site x z t))) ≤ η := by
    simp only [f, site, map_add]; exact b.dist_le pη _ fun ω => (h ω).trans (by simp [mul_div_assoc])
  refine ⟨N, fun z => b.Y (f z), test.comp b.Y, b.s, b.lt_one, fun _ => ⟨b.off _, b.neutral _, b.rk_eq _⟩, fun x m z => ⟨fun t i n => ?_, ?_⟩⟩
  · obtain ⟨g, un, h⟩ := one t (mem_erase.2 ⟨n, i⟩) x m
    have := (b.add (f z) (g := (g · ())) ((uniform_equiv (.funUnique ..)).comp un)).trans (dist_triangle _ (b.Y (f (site (u * x) z t))) _)
    linarith [carry z (u * x) t fun ω => (h ω ()).trans (le_mul_of_one_le_left (by positivity) (by simp))]
  obtain ⟨g, un, h⟩ := all x m
  obtain ⟨V, hV⟩ := b.charge (f z) un
  refine ⟨V, fun t i => ?_⟩
  obtain ⟨l, small, rfl⟩ := span t i
  have near (x : Idele K) (g : _ → _ → ZMod (2 ^ T)) (Q : GaussianFoundations.Flag (L.Sub Unit)) (n : ‖Q‖ ^ 2 ≤ B)
      (h : ∀ ω j, dist ((list S ω).1 (x.1 * algebraMap K _ (w j))) (toAddCircle (g ω j)) ≤ 2 / (2 ^ T : ℕ)) :
      Q.meanOn (b.Y (f z + fun ω => ∑ j, l j • g ω j)) - δ ≤ Q.meanOn (b.Y (f (site x z (∑ j, l j • w j)))) := by
    have := carry z x (∑ j, l j • w j) (g := fun ω => ∑ j, l j • g ω j) fun ω => by
      simp only [map_sum, mul_sum, map_zsmul, mul_smul_comm]
      refine (dist_sum_sum_le_of_le (d := fun j => ‖l j‖ * (2 / (2 ^ T : ℕ))) _ fun j _ => ?_).trans (by rw [← sum_mul]; gcongr; linarith)
      grw [dist_eq_norm, ← smul_sub, norm_zsmul_le, ← dist_eq_norm, h]
    grw [meanOn_le_add Q n (half_pos pδ) _ (b.Y (f (site x z (∑ j, l j • w j)))), this]; linarith
  have := hV fun c => ∑ j, l j • c j
  exact ⟨le_trans (sub_le_sub_right this.1 δ) (near x _ V.Q V.norm_Q fun ω j => h ω (.inl j)),
    le_trans ((zero_sub δ).ge.trans (sub_le_sub_right this.2.ge δ)) (near (u * x) _ V.R V.norm_R fun ω j => h ω (.inr j))⟩

theorem marksSeparate (𝓜 : LargeMatrices K L) [Lines 𝓜] [PrimeFacts K] (bub : Bubbles 𝓜 C) (H : HasCharges L C') : MarksSeparate 𝓜 := by
  obtain ⟨c, pc, ε, pε, B, pB, H⟩ := exists_marks K H 𝓜.site
  obtain ⟨γ, pγ, m₀, short⟩ := exists_short bub pc
  obtain ⟨μ, pμ, share⟩ := exists_part 𝓜
  obtain ⟨δ, pδ, gain⟩ : ∃ δ > 0, 9 * δ = ε * γ * (μ / 2) := ⟨ε * γ * μ / 18, by positivity, by ring⟩
  obtain ⟨b, pb, fine⟩ := eventually_fine.1 (short.and ((share _ (half_pos pδ)).and (share _ (half_pos pμ))))
  refine ⟨fun u one n => ⟨δ / (B / δ), by positivity, b, pb, fun a pa => ?_⟩⟩
  obtain ⟨W, F, cW, rep, diff⟩ := exists_moderate u pa b
  obtain ⟨N, y, test, s, lt, hy, H⟩ := H δ pδ u n W F cW
  obtain ⟨T, hT⟩ : ∃ T : Test 𝓜, ∀ z, ‖arch z‖ ≤ 2⁻¹ → T.y z = y z :=
    ⟨{ N, y z := if ‖arch z‖ ≤ 2⁻¹ then y z else ⊤
       isTest := ((IsTest.ball test.ne_zero 0 (ρ := 2⁻¹) (by simp)).prod test).of_dependsOn test.ne_zero dvd_rfl (by simp +contextual)
       off z := by split; exacts [(hy z).1, Class.top _]
       neutral z := by split; exacts [(hy z).2.1, Class.top _]
       eq_top z := by simp [show y z ≠ ⊤ from fun e => lt.ne' (by simpa [e] using (hy z).2.2)] }, by simp +contextual⟩
  have mark {x z t} (h : (T.line x z).mark t ≠ ⊤) : (T.line x z).mark t = y (site x z t) := by simp [mark_ne_top.1 h, hT]
  refine ⟨T, ?_⟩
  filter_upwards [eventually_ge_atTop m₀, eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (B / δ)).eventually_le_const pδ]
    with m l pm big x hx z hz out
  obtain ⟨short, near, half⟩ := fine (u * x) (by simpa [one] using hx.2)
  have near' := (fine x hx.2).2.1 T z
  have read x : 0 ∈ (T.line x z).unmarkedPoints := by simpa [hz, T.eq_top]
  obtain ⟨x', i, k, e⟩ := rep x hx
  have e' : u * x' * diag k = u * x := by rw [mul_assoc, e]
  have mem {x' x a b} (e : x' * diag k = x) (i : a ∈ Ideles.box x z) (j : b ∈ Ideles.box x z) : x'.1 * algebraMap K _ (k * a - k * b) ∈ cube K 2 :=
    sub_mem_of_box (mem_box_diag.1 (e ▸ i)) (mem_box_diag.1 (e ▸ j))
  obtain ⟨V, hV⟩ := (H x' i z).2
  rw [div_le_iff₀' (by positivity)]
  refine separate V pε pδ pm big (read x) (read _) (fun t h => ?_) (fun t h => ?_) (fun t h => by rw [mark h, (hy _).2.2])
    (short T z _ (fun a b p q n => ?_) m l) ?_ (by rw [gain]; gcongr; linarith [(abs_lt.1 (half T z)).1])
  · rw [mark h, ← e, site_mul_diag]; simpa using (hV _ (diff x' i _ (.inl (mem e (mark_ne_top.1 h).1 (zero_mem_box.2 hz))))).1
  · rw [mark h, ← e', site_mul_diag]; simpa using (hV _ (diff x' i _ (.inr (mem e' (mark_ne_top.1 h).1 (zero_mem_box.2 hz))))).2
  · have := (H x' i (site (u * x') z (k * b))).1 _ (diff x' i _ (.inr (mem e' (mark_ne_top.1 p).1 (mark_ne_top.1 q).1))) (by simpa [sub_eq_zero])
    rw [site_site, add_sub_cancel, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, (hy _).2.2, (hy _).2.2] at this
    rw [mark p, mark q, ← e', site_mul_diag, site_mul_diag]; linarith
  · linarith [abs_sub_le (part (T.line x z)) μ (part (T.line (u * x) z)), abs_sub_comm μ (part (T.line (u * x) z)), near T z]

end GaussianFoundations.Theta.Marks
