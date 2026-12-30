-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Circuit.Arithmetic

namespace GaussianFoundations.Seed.Circ

open Ctx Filter

variable {Ω Ω' I α : Type} [Ctx Ω] [Ctx Ω'] {h n : I → ℕ} {P : Ω → I} {a b c : Ω → ℕ}

/-- Conditions for part01 with fields `fixed`, `size`, `fan`. See `Seed.Circ.IsPar.easy`. -/
structure IsPar (h n : I → ℕ) (P : Ω → I) : Prop where
  fixed : Fixed P
  size : ∀ ω, h (P ω) ≤ size ω
  fan : ∀ ω, n (P ω) ≤ fan ω

lemma IsPar.weaken {π : Ω' → Ω} (hP : IsPar h n P) (hπ : Proj π) : IsPar h n fun ω => P (π ω) :=
  ⟨hP.fixed.weaken hπ, fun ω => (hP.size _).trans (hπ.size ω), fun ω => (hP.fan _).trans (hπ.fan ω)⟩

lemma IsPar.short (hP : IsPar h n P) (f : I → ℕ) (K : ℕ) (hf : ∀ p, f p ≤ h p ^ K) : Short fun ω => f (P ω) :=
  .fixed (hP.fixed.comp f) ⟨K, fun ω => (hf _).trans (Nat.pow_le_pow_left (hP.size ω) K)⟩

lemma IsPar.short_h (hP : IsPar h n P) : Short fun ω => h (P ω) := hP.short h 1 (by simp)

lemma Easy.of_fixed (ha : Fixed a) (hb : Easy b) (e : ∀ ω, a ω ≤ b ω) : Easy a :=
  .fixed ha (hb.tame.of_le fun ω => Nat.size_le_size (e ω))

lemma IsPar.easy (hP : IsPar h n P) (f : I → ℕ) (K : ℕ) (hf : ∀ p, f p ≤ 2 ^ h p ^ K) : Easy fun ω => f (P ω) :=
  .of_fixed (hP.fixed.comp f) (.pow (.const 2) (hP.short_h.pow K)) fun _ => hf _

lemma IsPar.lookup (hP : IsPar h n P) {F : Ω → ℕ → Prop} (hF : Fixed F) (ha : Easy a) :
    Test fun ω => F ω (a ω % 2 ^ n (P ω)) :=
  ha.joint.elim fun K hK => ⟨K + 0 + 1, fun ω₀ L hL => by
    refine ((hK ω₀ L hL).gate (P := fun ω => F ω (a ω % 2 ^ n (P ω)))
      ((List.range (n (P ω₀))).map fun j ω => (a ω).testBit j = true) (List.forall_mem_map.2 fun j _ => ⟨j, rfl⟩)
      (by simpa using hP.fan ω₀) fun ω hω ω' hω' e => ?_).subset (pow_add_pow_le ((two_le_size ω₀).trans hL) K 0) (by simp)
    simp only [List.forall_mem_map, List.mem_range] at e
    have : a ω % 2 ^ n (P ω₀) = a ω' % 2 ^ n (P ω₀) := Nat.eq_of_testBit_eq fun j => by
      simp only [Nat.testBit_mod_two_pow]; have := e j; grind
    rw [hF.eq _ _ hω.1, hF.eq _ _ hω'.1, hP.fixed.eq _ _ hω.1, hP.fixed.eq _ _ hω'.1, this]; exact id⟩

lemma IsPar.table (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ) (K : ℕ) (hF : ∀ p a j, F p a j ≤ 2 ^ h p ^ K)
    (h0 : ∀ p a j, F p a j ≠ 0 → a < 2 ^ n p ∧ j ≤ h p ^ K) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => F (P ω) (a ω) (b ω) := by
  have hP' := hP.weaken (Proj.id (Ω := (Ω × ℕ) × ℕ)).fst.fst
  have : Easy fun x : Ω × ℕ => F (P x.1) (a x.1 % 2 ^ n (P x.1)) x.2 :=
    .of_bits (hP'.lookup (F := fun x r => (F (P x.1.1) r x.1.2).testBit x.2 = true)
      ⟨fun x y e => by rw [hP.fixed.eq _ _ e.1.1, e.1.2, e.2]⟩ ha.up.up) ((hP.short_h.pow K).add (.const 1)).up.tame
      (by simp) fun x j e => Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right one_lt_two).1
        ((Nat.ge_two_pow_of_testBit e).trans (hF _ _ _)))
  have hlt : Test fun ω => a ω < 2 ^ n (P ω) :=
    (Test.cases (P := fun ω j => j ≤ n (P ω)) (.size ha)
      (.fixed ⟨fun x y e => by rw [hP.fixed.eq _ _ e.1, e.2]⟩)).congr fun _ => Nat.size_le
  refine (Easy.ite (d := inferInstance) hlt (.guard (fun ω => F (P ω) (a ω % 2 ^ n (P ω)))
    ((hP.short_h.pow K).add (.const 1)) hb this) (.const 0)).congr fun ω => ?_
  have := h0 (P ω) (a ω) (b ω)
  split_ifs with h1
  · rw [Nat.mod_eq_of_lt h1]
  all_goals omega

lemma IsPar.call (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ → ℕ) {K : ℕ} (hF : ∀ p, Fast (h p) (n p) K (F p))
    (ha : Easy a) (hb : Easy b) (hc : Easy c) : Easy fun ω => F (P ω) (a ω) (b ω) (c ω) := by
  have hq : Tame fun ω => Ctx.size ω + (a ω).size + (b ω).size + (c ω).size :=
    ((Tame.add ⟨1, by simp⟩ ha.tame).add hb.tame).add hc.tame
  have key (ω N) (hN : Ctx.size ω + (a ω).size + (b ω).size + (c ω).size ≤ N) : h (P ω) ≤ N ∧ 2 ≤ N ∧
      ∃ v : Fin 3 → Fin (2 ^ N), (v 0 : ℕ) = a ω ∧ (v 1 : ℕ) = b ω ∧ (v 2 : ℕ) = c ω :=
    ⟨(hP.size ω).trans (by omega), (two_le_size ω).trans (by omega), ![⟨a ω, Nat.size_le.1 (by omega)⟩,
      ⟨b ω, Nat.size_le.1 (by omega)⟩, ⟨c ω, Nat.size_le.1 (by omega)⟩], rfl, rfl, rfl⟩
  refine .of_bits (T := fun x => (F (P x.1) (a x.1) (b x.1) (c x.1)).testBit x.2 = true) ?_ (hq.pow K) (by simp)
    fun ω j e => (lt_size_of_testBit e).trans_le (Nat.size_le.2 ?_)
  swap
  · obtain ⟨h1, h2, v, e0, e1, e2⟩ := key ω _ le_rfl
    simpa only [e0, e1, e2] using (hF _ _ h1 h2).1 v
  obtain ⟨k, hk⟩ := hq.weaken (Proj.id (Ω := Ω × ℕ)).fst
  obtain ⟨A, hA⟩ := ha.up.joint
  obtain ⟨B, hB⟩ := hb.up.joint
  obtain ⟨C, hC⟩ := hc.up.joint
  refine ⟨A + B + 1 + C + 1 + k * K + 1, fun x₀ L hL => ?_⟩
  have hL2 := (two_le_size x₀).trans hL
  have key (x : Ω × ℕ) (hx : Ctx.size x ≤ L) := key x.1 (L ^ k) ((hk x).trans (Nat.pow_le_pow_left hx k))
  choose! h1 h2 v e0 e1 e2 using key
  obtain ⟨l, hl, hl', hm⟩ := (hF _ _ (h1 x₀ hL) (h2 x₀ hL)).2 x₀.2
  have H := (((hA x₀ L hL).union (hB x₀ L hL)).union (hC x₀ L hL)).mono le_rfl
    (B := {Q | ∃ i j, Q = fun x => (v x i : ℕ).testBit j = true}) (by
      rintro _ ⟨i, j, rfl⟩
      fin_cases i
      · exact ⟨_, .inl (.inl ⟨j, rfl⟩), fun x hx => by simp [e0 x hx.2]⟩
      · exact ⟨_, .inl (.inr ⟨j, rfl⟩), fun x hx => by simp [e1 x hx.2]⟩
      · exact ⟨_, .inr ⟨j, rfl⟩, fun x hx => by simp [e2 x hx.2]⟩)
  refine (H.subst (D' := Set.univ) (B := {fun v : Fin 3 → Fin (2 ^ L ^ k) =>
    (F (P x₀.1) (v 0) (v 1) (v 2)).testBit x₀.2 = true}) ⟨l, hl, hl', by rintro _ rfl; exact ⟨_, hm, by simp⟩⟩
    (hP.fan x₀.1) v (by simp) (by rintro _ ⟨i, j, rfl⟩; exact .inr ⟨i, j, rfl⟩)).mono ?_ ?_
  · rw [← pow_mul]
    linarith [pow_add_pow_le hL2 A B, pow_add_pow_le hL2 (A + B + 1) C, pow_add_pow_le hL2 (A + B + 1 + C + 1) (k * K)]
  · rintro _ rfl
    exact ⟨_, .inr ⟨_, rfl, rfl⟩, fun x hx => by simp [e0 x hx.2, e1 x hx.2, e2 x hx.2, hP.fixed.eq _ _ hx.1.1, hx.1.2]⟩

lemma IsPar.call₂ (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ) {K : ℕ} (hF : ∀ p, Fast (h p) (n p) K fun a b _ => F p a b)
    (ha : Easy a) (hb : Easy b) : Easy fun ω => F (P ω) (a ω) (b ω) := hP.call _ hF ha hb hb

lemma IsPar.call₁ (hP : IsPar h n P) (F : I → ℕ → ℕ) {K : ℕ} (hF : ∀ p, Fast (h p) (n p) K fun a _ _ => F p a)
    (ha : Easy a) : Easy fun ω => F (P ω) (a ω) := hP.call _ hF ha ha ha

lemma Test.of_toNat {u : Ω → Bool} (h : Easy fun ω => (u ω).toNat) : Test fun ω => u ω = true :=
  (Test.eq h (.const 1)).congr (by simp)

theorem eventually_fast (h n : I → ℕ) (hn : ∀ p, 2 ≤ n p) (F : I → ℕ → ℕ → ℕ → ℕ)
    (H : ∀ (Ω : Type) [Ctx Ω] (P : Ω → I) (a b c : Ω → ℕ), IsPar h n P → Easy a → Easy b → Easy c →
      Easy fun ω => F (P ω) (a ω) (b ω) (c ω)) : ∀ᶠ K in atTop, ∀ p, Fast (h p) (n p) K (F p) := by
  let : Ctx I := ⟨fun p p' => p' = p, n, fun p => max (h p) 2, ∅, hn, by simp⟩
  have hP : IsPar h n fun p : I => p := ⟨⟨fun _ _ e => e⟩, fun _ => le_max_left _ _, fun _ => le_rfl⟩
  obtain ⟨⟨k, hk⟩, K, hK⟩ := H (With (With (With I))) _ _ _ _ (hP.weaken Proj.id.old.old.old) (.val Proj.id.old.old)
    (.val Proj.id.old) (.val .id)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop K] with K' h1 h2 p L hL hL2
  let φ (v : Fin 3 → Fin (2 ^ L)) : With (With (With I)) := ⟨⟨⟨p, v 0⟩, v 1⟩, v 2⟩
  have hφ (v) : size (φ v) ≤ L :=
    max_le (max_le (max_le (max_le hL hL2) (Nat.size_le.2 (v 0).2)) (Nat.size_le.2 (v 1).2)) (Nat.size_le.2 (v 2).2)
  refine ⟨fun v => Nat.size_le.1 ((hk (φ v)).trans (pow_le_pow (hφ v) (by omega) h1)), fun j => ?_⟩
  obtain ⟨l, hl, hl', e⟩ := (Has.empty (n := n p) (D := Set.univ)
    (inp := {g | ∃ i k, g = fun v : Fin 3 → Fin (2 ^ L) => (v i : ℕ).testBit k})).subst (hK (φ 0) L (hφ 0)) le_rfl φ
    (fun v _ => ⟨rfl, hφ v⟩) (by
      rintro _ (⟨_, ⟨_, ⟨_, ⟨⟩, _⟩ | ⟨k, rfl⟩, rfl⟩ | ⟨k, rfl⟩, rfl⟩ | ⟨k, rfl⟩)
      exacts [.inl ⟨0, k, rfl⟩, .inl ⟨1, k, rfl⟩, .inl ⟨2, k, rfl⟩])
  obtain ⟨g, hg, e⟩ := e _ (.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨l, hl, hl'.trans (by simpa using Nat.pow_le_pow_right (by omega) h2), ?_⟩
  convert hg using 2 with v
  exact Bool.eq_iff_iff.2 (e v trivial).symm

lemma Easy.drop {f : Ω × ℕ → ℕ} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : Easy fun ω => f (ω, 0)) : Easy f :=
  (congrArg (Easy) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma Easy.drop' {f : With Ω → ℕ} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : Easy fun ω => f ⟨ω, 0⟩) : Easy f :=
  (congrArg (Easy) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)
lemma Short.drop {f : Ω × ℕ → ℕ} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : Short fun ω => f (ω, 0)) : Short f :=
  (congrArg (Short) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma Short.drop' {f : With Ω → ℕ} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : Short fun ω => f ⟨ω, 0⟩) : Short f :=
  (congrArg (Short) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)
lemma Test.drop {f : Ω × ℕ → Prop} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : Test fun ω => f (ω, 0)) : Test f :=
  (congrArg (Test) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma Test.drop' {f : With Ω → Prop} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : Test fun ω => f ⟨ω, 0⟩) : Test f :=
  (congrArg (Test) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)
lemma Few.drop {f : Ω × ℕ → Finset ℕ} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : Few fun ω => f (ω, 0)) : Few f :=
  (congrArg (Few) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma Few.drop' {f : With Ω → Finset ℕ} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : Few fun ω => f ⟨ω, 0⟩) : Few f :=
  (congrArg (Few) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)
lemma Fixed.drop {f : Ω × ℕ → α} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : Fixed fun ω => f (ω, 0)) : Fixed f :=
  (congrArg (Fixed) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma Fixed.drop' {f : With Ω → α} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : Fixed fun ω => f ⟨ω, 0⟩) : Fixed f :=
  (congrArg (Fixed) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)
lemma IsPar.drop {f : Ω × ℕ → I} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : IsPar h n fun ω => f (ω, 0)) : IsPar h n f :=
  (congrArg (IsPar h n) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma IsPar.drop' {f : With Ω → I} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : IsPar h n fun ω => f ⟨ω, 0⟩) : IsPar h n f :=
  (congrArg (IsPar h n) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)

/-- Use local circuit bounds, dropping an unused coordinate when necessary. -/
syntax (name := tacticEasyHyp) "easy_hyp" : tactic
macro_rules | `(tactic| easy_hyp) => `(tactic| first
  | assumption
  | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop
            | apply Easy.drop' | apply Short.drop' | apply Test.drop' | apply Few.drop' | apply Fixed.drop'
            | apply IsPar.drop'); (exact fun _ _ => rfl); (try dsimp only); easy_hyp)
  | exact IsPar.fixed (by assumption)
  | exact IsPar.short_h (by assumption))

/-- Prove fixedness of a circuit parameter from projections and fixed functions. -/
syntax (name := tacticEasyFixed) "easy_fixed" : tactic
macro_rules | `(tactic| easy_fixed) => `(tactic| first
  | apply Fixed.const | easy_hyp
  | (apply Fixed.snd; (repeat first | apply Proj.id | apply Proj.fst | apply Proj.old); done)
  | (apply Fixed.app <;> easy_fixed))

/-- Decompose a shortness goal into bounds on its constituent operations. -/
macro (name := tacticEasyShort) "easy_short" : tactic => `(tactic| first
  | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub
  | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat
  | apply Short.size | apply Short.card)

/-- Apply one circuit closure rule to the outermost operation of an expression. -/
macro (name := tacticEasyStep) "easy_step" : tactic => `(tactic| first
  | apply Proj.id | apply Proj.fst | apply Proj.old
  | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow
  | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min
  | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight
  | apply Easy.val | easy_short | apply Few.range | apply Few.filter | apply Few.Ico
  | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt
  | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt
  | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide
  | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂
  | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq))

/-- Prove circuit complexity bounds by repeated decomposition using the supplied facts. -/
syntax "easy" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| easy) => `(tactic| easy [])
  | `(tactic| easy [$[$ts],*]) => `(tactic| focus repeat' with_reducible first
    | easy_hyp $[| apply $ts]* | easy_step
    | (apply Short.easy; first | easy_hyp $[| apply $ts]* | easy_short)
    | (apply Test.fixed; easy_fixed))

section Example

private structure Par where
  (h n w : ℕ)
  odd : ℕ → ℕ → Prop
  hn : 2 ≤ n
  hw : w ≤ h ^ 5

private def entry (w a j : ℕ) : ℕ := a / 2 ^ (w * j) % 2 ^ w

open Classical in
private noncomputable def tot (p : Par) (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range p.h, 2 ^ (p.w * i) * ((Finset.range p.w).filter fun j =>
    p.odd i j ∧ a.testBit j = false ∧ ∀ k < j, k ≠ b → entry p.w a k > entry p.w b i).card

private lemma easy_entry (hc : Easy c) (ha : Easy a) (hb : Easy b) : Easy fun ω => entry (c ω) (a ω) (b ω) := by
  unfold entry; easy

private lemma easy_tot {P : Ω → Par} (hP : IsPar Par.h Par.n P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => tot (P ω) (a ω) (b ω) := by
  have := hP.short Par.w 5 Par.hw
  unfold tot; easy [easy_entry]

example : ∀ᶠ K in atTop, ∀ p : Par, Fast p.h p.n K fun a b _ => ∑ j ∈ Finset.range p.h, tot p (a + j) b :=
  eventually_fast Par.h Par.n Par.hn _ fun Ω _ P a b c hP ha hb hc => by easy [easy_tot]

end Example

end GaussianFoundations.Seed.Circ
