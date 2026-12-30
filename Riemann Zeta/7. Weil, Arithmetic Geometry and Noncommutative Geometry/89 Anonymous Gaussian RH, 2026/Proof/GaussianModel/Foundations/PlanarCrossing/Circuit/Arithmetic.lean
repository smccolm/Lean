-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Circuit.Logic

namespace GaussianFoundations.Seed.Circ

open Finset

variable {Ω Ω' : Type} [Ctx Ω] [Ctx Ω'] {a b q r : Ω → ℕ} {f : Ω → ℕ → ℕ} {P : Ω → ℕ → Prop} {S : Ω → Finset ℕ}

lemma Easy.limit {s : Ω → ℕ → ℕ} {step : With (Ω × ℕ) → ℕ} (h0 : Easy fun ω => s ω 0) (hstep : Easy step)
    (hs : ∀ ω j, s ω (j + 1) = step ⟨(ω, j), s ω j⟩) (hq : Tame q) (hB : ∀ ω j, (s ω j).size ≤ q ω)
    (ha : ∀ ω j, q ω ≤ j → s ω j = a ω) : Easy a := by
  refine ⟨hq.of_le fun ω => ha ω _ le_rfl ▸ hB ω _, ?_⟩
  obtain ⟨K₀, h0⟩ := h0.joint
  obtain ⟨K, hK⟩ := hstep.joint
  obtain ⟨k, hk⟩ := hq
  refine ⟨K₀ + (k + 1) * (K + 1) + 1, fun ω₀ L hL => ?_⟩
  have h2 := (Ctx.two_le_size ω₀).trans hL
  have hN : L ≤ L ^ (k + 1) := Nat.le_self_pow (by omega) _
  have hb (ω) (hω : ω ∈ dom ω₀ L) : q ω ≤ L ^ (k + 1) := (hk ω).trans (pow_le_pow hω.2 (by omega) (by omega))
  refine Has.subset ?_ (pow_add_pow_le h2 _ _) subset_rfl
  rw [pow_mul]
  generalize L ^ (k + 1) = N at *
  have key (m) (hm : m ≤ N) : Has (Ctx.fan ω₀) Ctx.inp (dom ω₀ L) (L ^ K₀ + m * N ^ K) (bits fun ω => s ω m) := by
    induction m with
    | zero => simpa using h0 ω₀ L hL
    | succ m ih =>
      have hm : m ≤ N := by omega
      refine ((ih hm).subst (hK ⟨(ω₀, m), 0⟩ N (max_le (max_le (hL.trans hN) hm) (by simp))) le_rfl
        (fun ω => ⟨(ω, m), s ω m⟩) (fun ω hω => ⟨⟨hω.1, rfl⟩, max_le (max_le (hω.2.trans hN) hm)
        ((hB ω m).trans (hb ω hω))⟩) ?_).subset (le_of_eq (by ring)) ?_
      · rintro _ (⟨_, ⟨g, hg, rfl⟩, rfl⟩ | ⟨j, rfl⟩)
        · exact .inl hg
        · exact .inr ⟨j, rfl⟩
      · rintro _ ⟨j, rfl⟩; exact .inr ⟨_, ⟨j, rfl⟩, by simp only [hs]; rfl⟩
  refine (key N le_rfl).mono (le_of_eq (by ring)) ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨_, ⟨j, rfl⟩, fun ω hω => by simp only [ha ω N (hb ω hω)]⟩

lemma Easy.loop {B : Ω → ℕ} (s : Ω → ℕ → ℕ) {step : With (Ω × ℕ) → ℕ} (hq : Short q) (h0 : Easy fun ω => s ω 0)
    (hstep : Easy step) (hs : ∀ ω, ∀ j < q ω, s ω (j + 1) = step ⟨(ω, j), s ω j⟩) (hB : Tame B)
    (hle : ∀ ω, ∀ j ≤ q ω, s ω j < 2 ^ B ω) : Easy fun ω => s ω (q ω) := by
  refine .limit (s := fun ω j => s ω (Min.min j (q ω))) (by simpa using h0)
    (.ite (d := inferInstance) (.lt (Short.snd Proj.id.old).easy (hq.easy.weaken Proj.id.old.fst)) hstep (.val .id))
    (fun ω j => ?_) (hq.tame.add hB) (fun ω j => (Nat.size_le.2 (hle ω _ (by simp))).trans (by simp))
    fun ω j h => by rw [min_eq_right (by omega)]
  dsimp only
  split
  · rw [min_eq_left (by omega), min_eq_left (by omega), hs _ _ ‹_›]
  · rw [min_eq_right (by omega), min_eq_right (by omega)]

lemma Easy.iterate (s : Ω → ℕ → ℕ) (step : Ω → ℕ → ℕ → ℕ) (q B : Ω → ℕ)
    (hs : ∀ ω, ∀ j < q ω, s ω (j + 1) = step ω j (s ω j)) (hle : ∀ ω, ∀ j ≤ q ω, s ω j ≤ B ω) (hq : Short q)
    (hB : Easy B) (h0 : Easy fun ω => s ω 0) (hstep : Easy fun x : With (Ω × ℕ) => step x.old.1 x.old.2 x.val) :
    Easy fun ω => s ω (q ω) :=
  .loop s hq h0 hstep hs hB.tame fun ω j h => (hle ω j h).trans_lt (Nat.lt_size_self _)

lemma Tame.pow (h : Tame q) (k : ℕ) : Tame fun ω => q ω ^ k := by
  induction k with
  | zero => simpa using Tame.const 1
  | succ k ih => exact ih.mul h

lemma Easy.sum_range (hq : Short q) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) : Easy fun ω => ∑ j ∈ range (q ω), f ω j := by
  obtain ⟨K, hK⟩ := hf.tame
  have hs : Tame (Ctx.size (Ω := Ω)) := ⟨1, by simp⟩
  refine .loop (fun ω m => ∑ j ∈ range m, f ω j) hq (.const 0) ((Easy.val .id).add (hf.weaken Proj.id.old))
    (fun _ _ _ => sum_range_succ _ _) (hq.tame.add ((hs.add hq.tame).pow K)) fun ω m hm => ?_
  refine (sum_le_card_nsmul _ _ (2 ^ (Ctx.size ω + q ω) ^ K) fun j hj => ?_).trans_lt ?_
  · rw [mem_range] at hj
    exact (Nat.size_le.1 ((hK (ω, j)).trans (Nat.pow_le_pow_left (max_le (by simp) (by dsimp; omega)) _))).le
  · rw [pow_add, card_range, smul_eq_mul]; gcongr; exact hm.trans_lt Nat.lt_two_pow_self

lemma Easy.mul (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω * b ω := by
  refine (Easy.sum_range (f := fun ω j => if (b ω).testBit j then a ω * 2 ^ j else 0) (.size hb)
    (.ite hb.bit (ha.up.mul_two_pow .idx) (.const 0))).congr fun ω => ?_
  conv_rhs => rw [← Nat.mod_eq_of_lt (Nat.lt_size_self (b ω))]
  induction (b ω).size with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit]; split <;> simp [*, mul_add]

lemma Easy.div (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω / b ω := by
  have ha' : Easy fun x : With (Ω × ℕ) => a x.old.1 := ha.weaken Proj.id.old.fst
  have hb' : Easy fun x : With (Ω × ℕ) => b x.old.1 := hb.weaken Proj.id.old.fst
  have h2 : Easy fun x : With (Ω × ℕ) => 2 * x.val := (Easy.const 2).mul (.val .id)
  have he : Short fun x : With (Ω × ℕ) => (a x.old.1).size - (x.old.2 + 1) :=
    .of_le ((Short.size ha').easy.sub ((Short.snd Proj.id.old).easy.add (.const 1))) (.size ha') (by simp)
  have hlt (ω) : a ω / b ω < 2 ^ (a ω).size := (Nat.div_le_self _ _).trans_lt (Nat.lt_size_self _)
  refine (Easy.loop (fun ω j => a ω / b ω / 2 ^ ((a ω).size - j)) (.size ha)
    ((Easy.const 0).congr fun ω => (Nat.div_eq_of_lt (hlt ω)).symm)
    (.ite (d := inferInstance) ((Test.lt (.const 0) hb').and (.le (((h2.add (.const 1)).mul_two_pow he).mul hb') ha'))
      (h2.add (.const 1)) h2) (fun ω j hj => ?_) ha.tame fun ω j _ => (Nat.div_le_self _ _).trans_lt (hlt ω)).congr (by simp)
  dsimp only
  rcases (b ω).eq_zero_or_pos with h | h
  · simp [h]
  simp only [h, true_and, ← Nat.le_div_iff_mul_le h, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  rw [show (a ω).size - j = (a ω).size - (j + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize a ω / b ω / 2 ^ ((a ω).size - (j + 1)) = z
  split <;> omega

lemma Easy.mod (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω % b ω :=
  (ha.sub (hb.mul (ha.div hb))).congr fun _ => (Nat.mod_def _ _).symm

lemma Test.dvd (ha : Easy a) (hb : Easy b) : Test fun ω => a ω ∣ b ω :=
  (Test.eq (hb.mod ha) (.const 0)).congr fun _ => Nat.dvd_iff_mod_eq_zero.symm

lemma Easy.pow (ha : Easy a) (hq : Short q) : Easy fun ω => a ω ^ q ω :=
  .loop (fun ω j => a ω ^ j) hq (.const 1) ((Easy.val .id).mul (ha.weaken Proj.id.old.fst)) (fun _ _ _ => rfl)
    ((ha.tame.mul hq.tame).add (.const 1)) fun ω j h => (Nat.pow_le_pow_left (Nat.lt_size_self _).le j).trans_lt (by
      rw [← pow_mul]; exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_of_le (by gcongr)))

lemma Easy.shiftLeft (ha : Easy a) (hq : Short q) : Easy fun ω => a ω <<< q ω :=
  (ha.mul_two_pow hq).congr fun _ => (Nat.shiftLeft_eq _ _).symm

lemma Easy.shiftRight (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω >>> b ω :=
  (ha.div_two_pow hb).congr fun _ => (Nat.shiftRight_eq_div_pow _ _).symm

lemma Short.add (hq : Short q) (hr : Short r) : Short fun ω => q ω + r ω := ⟨hq.tame.add hr.tame, hq.easy.add hr.easy⟩
lemma Short.mul (hq : Short q) (hr : Short r) : Short fun ω => q ω * r ω := ⟨hq.tame.mul hr.tame, hq.easy.mul hr.easy⟩
lemma Short.pow (k : ℕ) (hq : Short q) : Short fun ω => q ω ^ k := ⟨hq.tame.pow k, hq.easy.pow (.const k)⟩
lemma Short.sub (hq : Short q) (ha : Easy a) : Short fun ω => q ω - a ω := .of_le (hq.easy.sub ha) hq (by simp)
lemma Short.min (ha : Easy a) (hq : Short q) : Short fun ω => min (a ω) (q ω) := .of_le (ha.min hq.easy) hq (by simp)
lemma Short.max (hq : Short q) (hr : Short r) : Short fun ω => max (q ω) (r ω) := .ite (.le hq.easy hr.easy) hr hq

lemma Short.div (hq : Short q) (ha : Easy a) : Short fun ω => q ω / a ω :=
  .of_le (hq.easy.div ha) hq fun _ => Nat.div_le_self _ _

lemma Short.mod (hq : Short q) (ha : Easy a) : Short fun ω => q ω % a ω :=
  .of_le (hq.easy.mod ha) hq fun _ => Nat.mod_le _ _

lemma Easy.guard (f : Ω → ℕ → ℕ) (hq : Short q) (ha : Easy a) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) :
    Easy fun ω => if a ω < q ω then f ω (a ω) else 0 :=
  (Easy.sum_range (f := fun ω j => if j = a ω then f ω j else 0) hq
    (.ite (.eq Short.idx.easy ha.up) hf (.const 0))).congr (by simp)

lemma Easy.cases (f : Ω → ℕ → ℕ) (hq : Short q) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) : Easy fun ω => f ω (q ω) :=
  (Easy.guard f (hq.add (.const 1)) hq.easy hf).congr (by simp)

/-- Conditions for arithmetic with fields `mem`, `bound`. See `Seed.Circ.Few.Ico`. -/
structure Few (S : Ω → Finset ℕ) : Prop where
  mem : Test fun x : Ω × ℕ => x.2 ∈ S x.1
  bound : ∃ q, Short q ∧ ∀ ω, ∀ j ∈ S ω, j < q ω

lemma Few.weaken {S : Ω' → Finset ℕ} {π : Ω → Ω'} (h : Few S) (hπ : Proj π) : Few fun ω => S (π ω) := by
  obtain ⟨q, hq, e⟩ := h.bound
  have : Proj fun x : Ω × ℕ => π x.1 := ⟨fun _ _ e => hπ.same _ _ e.1, fun x => hπ.fan x.1,
    fun x => le_max_of_le_left (hπ.size x.1), fun g hg => ⟨_, hπ.inp g hg, rfl⟩⟩
  exact ⟨h.mem.weaken (this.pair .id), _, hq.weaken hπ, fun _ => e _⟩

lemma Few.range (hq : Short q) : Few fun ω => range (q ω) :=
  ⟨(Test.lt Short.idx.easy hq.easy.up).congr (by simp), q, hq, by simp⟩

lemma Few.Ico (ha : Easy a) (hq : Short q) : Few fun ω => Ico (a ω) (q ω) :=
  ⟨((Test.le ha.up Short.idx.easy).and (.lt Short.idx.easy hq.easy.up)).congr (by simp), q, hq, by simp⟩

lemma Few.filter {d : ∀ ω, DecidablePred (P ω)} (h : Few S) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Few fun ω => @Finset.filter _ (fun j => P ω j) (d ω) (S ω) :=
  ⟨(h.mem.and hP).congr (by simp), h.bound.imp fun _ h => ⟨h.1, fun ω j hj => h.2 ω j (mem_of_mem_filter j hj)⟩⟩

lemma Test.exists_mem (h : Few S) (hP : Test fun x : Ω × ℕ => P x.1 x.2) : Test fun ω => ∃ j, j ∈ S ω ∧ P ω j :=
  let ⟨_, hq, e⟩ := h.bound; .exists_of_tame (h.mem.and hP) hq.tame fun ω j h => e ω j h.1

lemma Test.forall_mem (h : Few S) (hP : Test fun x : Ω × ℕ => P x.1 x.2) : Test fun ω => ∀ j, j ∈ S ω → P ω j :=
  (Test.exists_mem (P := fun ω j => ¬ P ω j) h hP.not).not.congr (by simp)

lemma Test.mem (h : Few S) (ha : Easy a) : Test fun ω => a ω ∈ S ω :=
  (Test.exists_mem (P := fun ω j => j = a ω) h (.eq Short.idx.easy ha.up)).congr (by simp)

lemma Easy.sum (h : Few S) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) : Easy fun ω => ∑ j ∈ S ω, f ω j := by
  obtain ⟨q, hq, e⟩ := h.bound
  refine (Easy.sum_range (f := fun ω j => if j ∈ S ω then f ω j else 0) hq (.ite h.mem hf (.const 0))).congr fun ω => ?_
  rw [sum_ite_mem, inter_eq_right.2 fun j hj => mem_range.2 (e ω j hj)]

lemma Short.card (h : Few S) : Short fun ω => (S ω).card := by
  obtain ⟨q, hq, e⟩ := h.bound
  exact .of_le ((Easy.sum (f := fun _ _ => 1) h (.const 1)).congr (by simp)) hq fun ω =>
    (card_le_card fun j hj => mem_range.2 (e ω j hj)).trans (by simp)

lemma Easy.sup (h : Few S) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) : Easy fun ω => (S ω).sup fun j => f ω j := by
  obtain ⟨q, hq, e⟩ := h.bound
  refine (Easy.iterate (fun ω m => ((range m).filter (· ∈ S ω)).sup (f ω))
    (fun ω j s => if j ∈ S ω then Max.max (f ω j) s else s) q _ (fun ω j _ => ?_)
    (fun ω m _ => Finset.sup_le fun j hj => single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.1 hj).2) hq (.sum h hf)
    (.const 0) (.ite (h.mem.weaken Proj.id.old) (.max (hf.weaken Proj.id.old) (.val .id)) (.val .id))).congr fun ω => ?_
  · simp only [range_add_one, filter_insert]; split <;> simp
  · congr 1; ext j; simpa using e ω j

end GaussianFoundations.Seed.Circ
