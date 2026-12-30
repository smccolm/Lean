import GaussianModel.Foundations.PlanarCrossing.Packing.Value
import GaussianModel.Foundations.PlanarCrossing.Circuit.Part01

open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Pack

open Circ Setup

variable {K : ℕ} {Ω : Type} [Ctx Ω] {P : Ω → Setup K} {u a c : Ω → ℕ}

lemma short_V (hP : IsPar Setup.h Setup.n P) : Short fun ω => (P ω).V := hP.short _ K Setup.V_le

lemma short_W (hP : IsPar Setup.h Setup.n P) : Short fun ω => (P ω).W := by unfold W; easy

lemma short_T (hP : IsPar Setup.h Setup.n P) : Short fun ω => (P ω).T := by unfold T; easy [short_V]

lemma easy_fld (hu : Easy u) (ha : Easy a) (hc : Easy c) : Easy fun ω => fld (u ω) (a ω) (c ω) := by unfold fld; easy

lemma easy_key (hP : IsPar Setup.h Setup.n P) (ha : Easy a) : Easy fun ω => (P ω).S.key (a ω) :=
  hP.call₁ (·.S.key) (·.fits.key) ha

lemma test_valid (hP : IsPar Setup.h Setup.n P) (ha : Easy a) : Test fun ω => (P ω).S.valid (a ω) = true :=
  .of_toNat (hP.call₁ (fun p a => (p.S.valid a).toNat) (·.fits.valid) ha)

lemma easy_opt {g : Ω → ℕ → ℕ} (ha : Easy a) (hg : ∀ {a}, Easy a → Easy fun ω => g ω (a ω)) :
    Easy fun ω => opt (g ω) (a ω) := .ite (.eq ha (.const 0)) (.const 0) (hg (ha.sub (.const 1)))

lemma easy_size (hP : IsPar Setup.h Setup.n P) (ha : Easy a) : Easy fun ω => size (P ω).S (a ω) :=
  easy_opt ha fun ha => (hP.call₁ (·.S.item.deg) (·.fits.item.deg) ha).add (.const 1)

lemma easy_rank (hP : IsPar Setup.h Setup.n P) (ha : Easy a) : Easy fun ω => rank (P ω).S (a ω) :=
  easy_opt ha fun ha => (easy_key hP ha).add (.const 1)

lemma easy_load (cn ci : Setup K → ℕ → ℕ → ℕ) (hn : ∀ p : Setup K, Fast p.h p.n K fun a j _ => cn p a j)
    (hi : ∀ p : Setup K, Fast p.h p.n K fun a j _ => ci p a j) (hP : IsPar Setup.h Setup.n P) (hu : Easy u)
    (ha : Easy a) : Easy fun ω => (P ω).load (cn (P ω)) (ci (P ω)) (u ω) (fld (P ω).W (a ω)) := by
  unfold load enc opt; easy [easy_fld, short_V, short_W, IsPar.call₂ (F := cn) (hF := hn), IsPar.call₂ (F := ci) (hF := hi)]

lemma easy_gains (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) :
    Easy fun ω => (P ω).gains (u ω) (fld (P ω).W (a ω)) :=
  (easy_fld (short_W hP).easy ha (.const 2)).add
    (easy_load (·.S.node.plus) (·.S.item.plus) (·.fits.node.plus) (·.fits.item.plus) hP hu ha)

lemma easy_losses (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) :
    Easy fun ω => (P ω).losses (u ω) (fld (P ω).W (a ω)) :=
  (easy_fld (short_W hP).easy ha (.const 3)).add
    (easy_load (·.S.node.minus) (·.S.item.minus) (·.fits.node.minus) (·.fits.item.minus) hP hu ha)

lemma easy_next (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) (hc : Easy c) :
    Easy fun ω => (P ω).next (u ω) (fld (P ω).W (a ω)) (c ω) := by
  unfold Setup.next Setup.diff
  easy [easy_fld, short_V, short_W, short_T, easy_gains, easy_losses, easy_size, easy_rank]

lemma test_accepts (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) :
    Test fun ω => (P ω).Ok (u ω) (fld (P ω).W (a ω)) := by
  refine .and ?_ (.and ?_ ?_)
  · unfold IsOrderedState; easy [easy_fld, short_V, short_W, easy_size, easy_rank, easy_key, test_valid]
  · unfold Final Setup.diff; easy [easy_fld, short_T, easy_gains, easy_losses]
  · easy [easy_fld, short_W, easy_next]

lemma easy_emit (R : Setup K → Report) {dom : Setup K → ℕ → Prop} (hR : ∀ p, (R p).Fits p.h p.n K p.V (dom p)) {σ : Bool}
    (hP : IsPar Setup.h Setup.n P) (ha : Easy a) (hc : Easy c) : Easy fun ω => emit (R (P ω)) σ (a ω) (c ω) :=
  .ite (.and (.lt hc (hP.call₁ (fun p => (R p).deg) (fun p => (hR p).deg) ha))
    (.bool_eq (.of_toNat (hP.call₂ (fun p a j => ((R p).side a j).toNat) (fun p => (hR p).side) ha hc)) (.const _)))
    ((hP.call₂ (fun p => (R p).word) (fun p => (hR p).word) ha hc).add (.const 1)) (.const 0)

lemma easy_node {σ : Bool} (hP : IsPar Setup.h Setup.n P) (ha : Easy a) (hc : Easy c) :
    Easy fun ω => emit (P ω).S.node σ (a ω) (c ω) := easy_emit (·.S.node) (·.fits.node) hP ha hc

lemma easy_emit_item {σ : Bool} (hP : IsPar Setup.h Setup.n P) (ha : Easy a) (hc : Easy c) :
    Easy fun ω => emit (P ω).S.item σ (a ω) (c ω) := easy_emit (·.S.item) (·.fits.item) hP ha hc

lemma easy_sent (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) (hc : Easy c) :
    Easy fun ω => (P ω).sent (u ω) (fld (P ω).W (a ω)) (c ω) % 2 ^ (P ω).h ^ 6 := by
  unfold sent slot spread; easy [easy_fld, short_V, short_W, easy_next, easy_node, easy_emit_item]

lemma easy_received (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) (hc : Easy c) :
    Easy fun ω => (P ω).got (u ω) (fld (P ω).W (a ω)) (c ω) % 2 ^ (P ω).h ^ 6 := by
  unfold got slot spread; easy [easy_fld, short_V, short_W, easy_node, easy_emit_item]

lemma routingSystem_fits (K : ℕ) : ∀ᶠ K' in atTop, ∀ P : Setup K, P.routingSystem.Fits P.h P.n K' := by
  have E := eventually_fast (I := Setup K) Setup.h Setup.n fun p => by linarith [p.n_ge]
  filter_upwards [E (fun p a _ _ => p.routingSystem.sign a) fun _ _ _ _ _ _ hP ha _ _ =>
      easy_fld (short_W hP).easy ha (.const 5),
    E (fun p a _ _ => p.routingSystem.share a) fun _ _ _ _ _ _ hP ha _ _ =>
      (short_T hP).easy.min (easy_fld (short_W hP).easy ha (.const 4)),
    E (fun p u a _ => (p.routingSystem.ok u a).toNat) fun _ _ _ _ _ _ hP hu ha _ =>
      (Short.toNat (.decide (test_accepts hP hu ha))).easy,
    E (·.routingSystem.send) fun _ _ _ _ _ _ => easy_sent, E (·.routingSystem.recv) fun _ _ _ _ _ _ => easy_received,
    eventually_ge_atTop (2 * K + 6)] with K' h1 h2 h3 h4 h5 hK P
  have hh := P.h_ge
  have hV := P.V_le
  have hW : P.W * (6 + P.V) ≤ P.h ^ K' := by
    have a : 1 ≤ P.h ^ K := Nat.one_le_pow _ _ (by omega)
    have b : 1 ≤ P.h ^ 4 := Nat.one_le_pow _ _ (by omega)
    calc _ ≤ 16 * (P.h ^ K * P.h ^ 4) * (16 * P.h ^ K) := Nat.mul_le_mul (by unfold W; nlinarith) (by omega)
      _ ≤ P.h * (P.h ^ K * P.h ^ 4) * (P.h * P.h ^ K) := by gcongr
      _ = P.h ^ (2 * K + 6) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hK
  exact ⟨⟨hW, fun _ => (min_le_left _ _).trans (le_trans (by
      unfold T W; nlinarith [Nat.zero_le (P.h ^ 4 * P.V), Nat.zero_le (P.h ^ 4), Nat.zero_le (P.h ^ K)]) hW), h1 P, h2 P⟩,
    h3 P, h4 P, h5 P, fun _ _ _ => Nat.mod_lt _ (by positivity), fun _ _ _ => Nat.mod_lt _ (by positivity)⟩

end GaussianFoundations.Seed.Pack

theorem GaussianFoundations.Seed.packClaim : PackClaim := by
  intro K
  obtain ⟨K', hK'⟩ := (Pack.routingSystem_fits K).exists
  have : ∀ᶠ h : ℕ in atTop, h ^ K ≤ 2 ^ h := by
    filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt K one_lt_two).eventually_le_const one_pos] with h e
    exact_mod_cast (div_le_one (by positivity)).1 e
  refine ⟨K', ?_⟩
  filter_upwards [eventually_ge_atTop 4, (tendsto_pow_atTop_atTop_of_one_lt (show 1 < 16 by omega)).eventually this]
    with t ht hK h n B S e hn hh hB hS
  have h16 : 16 ≤ n := (Nat.pow_le_pow_right two_pos ht).trans hn
  have hV : h ^ B ≤ h ^ K := Nat.pow_le_pow_right (by omega) hB
  let P : Pack.Setup K := ⟨S, h, n, h ^ B, hS, by omega, h16, hh, Nat.pow_pos (by omega), hV, hV.trans (e ▸ hK)⟩
  exact ⟨P.routingSystem, hK' P, fun _ => P.agree_routingSystem⟩
