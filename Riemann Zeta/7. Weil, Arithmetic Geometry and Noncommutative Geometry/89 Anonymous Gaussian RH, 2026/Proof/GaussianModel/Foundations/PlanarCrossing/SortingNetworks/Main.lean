-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.SortingNetworks.RoutingMachine
import GaussianModel.Foundations.PlanarCrossing.Circuit.Part01

namespace GaussianFoundations.Seed.Sorting

open Circ Filter

/-- Structure for sorting networks with fields `M`, `hn`, `hβ`, `fits`. See `Seed.Sorting.short_β`. -/
structure Par (K : ℕ) where
  /-- Parameters of `Par` shared by the fields that follow. -/
  (h n β : ℕ)
  /-- Field of `Par` used by `Seed.Sorting.Par.machine`. -/
  M : Post
  hn : 2 ≤ n
  hβ : 2 ^ β ≤ h ^ K
  fits : M.Fits h n K

/-- `deliver p.M p.h p.β (p.h ^ 6) (p.h ^ 4)`, as used in `Seed.Sorting.Par.eventually_fits`, `Seed.Sorting.easy_machine_ok`. -/
noncomputable def Par.machine {K : ℕ} (p : Par K) : Machine := deliver p.M p.h p.β (p.h ^ 6) (p.h ^ 4)

variable {Ω : Type} [Ctx Ω] {a b c : Ω → ℕ} {K : ℕ} {P : Ω → Par K}

lemma easy_digit (ha : Easy a) (hb : Easy b) (hc : Easy c) : Easy fun ω => dig (a ω) (b ω) (c ω) := by unfold dig; easy

lemma easy_pick {d : Ω → Bool} (hd : Test fun ω => d ω = true) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => pick (d ω) (a ω) (b ω) := by unfold pick; easy

lemma axis_sense_le (H m : ℕ) : axis H m ≤ H ∧ sense H m ≤ H := by
  obtain rfl | hH := H.eq_zero_or_pos
  · simp [axis, sense, sorter]
  · exact (axis_sense hH m).imp_left le_of_lt

lemma short_axis (ha : Short a) (fa : Fixed a) (fb : Fixed b) : Short fun ω => axis (a ω) (b ω) :=
  .fixed ((fa.comp axis).app fb) (ha.tame.of_le fun _ => (axis_sense_le ..).1)

lemma short_sense (ha : Short a) (fa : Fixed a) (fb : Fixed b) : Short fun ω => sense (a ω) (b ω) :=
  .fixed ((fa.comp sense).app fb) (ha.tame.of_le fun _ => (axis_sense_le ..).2)

lemma short_depth (ha : Short a) (fa : Fixed a) : Short fun ω => (sorter (a ω)).length :=
  .fixed ((fa.comp sorter).comp _) ((ha.pow 2).tame.of_le fun _ => length_sorter)

lemma short_β (hP : IsPar Par.h Par.n P) : Short fun ω => (P ω).β :=
  hP.short Par.β K fun p => Nat.lt_two_pow_self.le.trans p.hβ

lemma easy_machine_ok (hP : IsPar Par.h Par.n P) (ha : Easy a) (hb : Easy b) (hc : Easy c) :
    Easy fun ω => ((P ω).machine.ok (a ω) (b ω) (c ω)).toNat := by
  have := hP.short (2 ^ ·.β) K Par.hβ
  have := short_β hP
  have hg : Easy fun ω => b ω / 2 ^ ((P ω).h ^ 6 * (2 ^ (P ω).β * (P ω).h ^ 4)) := by easy
  have := Test.of_toNat (hP.call₂ _ (fun p => p.fits.ok) ha hg)
  have hP' := hP.weaken (Proj.id (Ω := Ω × ℕ)).fst
  have hq : Easy fun x : Ω × ℕ => x.2 := by easy
  have := hP'.call _ (fun p => p.fits.send) ha.up hg.up hq
  have := hP'.call _ (fun p => p.fits.recv) ha.up hg.up hq
  clear hP' hq
  refine (Short.toNat (Test.congr ?_ fun _ => (@decide_eq_true_iff _ (_)).symm)).easy
  dsimp only [Check]
  easy [easy_digit, easy_pick, short_axis, short_sense, short_depth]
  all_goals with_reducible easy_fixed

lemma Par.eventually_fits (K : ℕ) : ∀ᶠ K' in atTop, ∀ p : Par K, 2 ≤ p.h → p.machine.Fits p.h p.n K' := by
  have ok := eventually_fast Par.h Par.n Par.hn (fun (p : Par K) u a z => (p.machine.ok u a z).toNat)
    fun _ _ _ _ _ _ => easy_machine_ok
  have old (F : Par K → ℕ → ℕ) (hF : ∀ p, Fast p.h p.n K fun a _ _ => F p a) :=
    eventually_fast Par.h Par.n Par.hn (fun (p : Par K) a _ _ => F p (a / 2 ^ (p.h ^ 6 * (2 ^ p.β * p.h ^ 4))))
      fun _ _ _ _ _ _ hP ha _ _ => hP.call₁ F hF (by have := short_β hP; easy)
  filter_upwards [ok, old _ fun p => p.fits.guess.sign, old _ fun p => p.fits.guess.share,
    eventually_ge_atTop (6 + (K + 4) + K + 1)] with K' h1 h2 h3 hK p hh
  have le {k} : k ≤ K' → p.h ^ k ≤ p.h ^ K' := Nat.pow_le_pow_right (by omega)
  refine ⟨⟨le_trans ?_ ((pow_add_pow_le hh _ _).trans (le hK)), fun _ => (p.fits.guess.share_le _).trans (le (by omega)),
    h2 p, h3 p⟩, h1 p⟩
  refine add_le_add ?_ p.fits.guess.len_le
  rw [pow_add _ 6, pow_add _ K]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p.hβ)

end GaussianFoundations.Seed.Sorting

namespace GaussianFoundations.Seed

open Sorting Filter

theorem sortClaim : SortClaim := by
  intro K
  obtain ⟨K', hK'⟩ := (Par.eventually_fits K).exists
  refine ⟨K', ?_⟩
  filter_upwards [eventually_gt_atTop K] with t ht h n B M hh hn _ hB hM
  have e : 2 ^ (4 * t * B) = h ^ B := by rw [hh, pow_mul, pow_mul]; rfl
  have h16 : 16 ≤ h := hh ▸ Nat.le_self_pow (by omega) 16
  have h2 : 2 * t ≤ 2 ^ t := Nat.mul_le_pow (by norm_num) t
  have hβ : 4 * t * B ≤ h := calc
    _ ≤ 2 * t * (2 * t) := by nlinarith
    _ ≤ 2 ^ t * 2 ^ t := by gcongr
    _ ≤ h := by rw [hh, ← mul_pow]; gcongr; norm_num
  have hR : 2 * (h + 4 * t * B) ^ 2 + 2 ≤ h ^ 4 := calc
    _ ≤ 2 * (h + h) ^ 2 + 2 := by gcongr
    _ ≤ 16 ^ 2 * h ^ 2 := by nlinarith
    _ ≤ h ^ 2 * h ^ 2 := by gcongr
    _ = _ := by ring
  refine ⟨_, hK' ⟨h, n, 4 * t * B, M, by omega, e ▸ Nat.pow_le_pow_right (by omega) hB, hM⟩ (by dsimp only; omega), fun x => ?_⟩
  have := value_deliver (by omega) hR hM.send_lt hM.recv_lt x
  rwa [e, show h ^ 6 * (h ^ B * h ^ 4) = h ^ (B + 10) by ring] at this

end GaussianFoundations.Seed
