import GaussianModel.Foundations.PlanarCrossing.Circuit.PropertyCircuits

namespace GaussianFoundations.Seed.Circ

variable {Ω Ω' : Type} [Ctx Ω] [Ctx Ω'] {P Q R : Ω → Prop} {a b q : Ω → ℕ} {u v : Ω → Bool}

lemma Test.not (h : Test P) : Test fun ω => ¬ P ω := h.binary (fun p _ => ¬ p) h
lemma Test.and (h : Test P) (h' : Test Q) : Test fun ω => P ω ∧ Q ω := h.binary And h'
lemma Test.or (h : Test P) (h' : Test Q) : Test fun ω => P ω ∨ Q ω := h.binary Or h'
lemma Test.imp (h : Test P) (h' : Test Q) : Test fun ω => P ω → Q ω := h.binary (· → ·) h'
lemma Test.iff (h : Test P) (h' : Test Q) : Test fun ω => P ω ↔ Q ω := h.binary Iff h'

lemma Test.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (hQ : Test Q) (hR : Test R) :
    Test fun ω => @ite _ (P ω) (d ω) (Q ω) (R ω) :=
  ((h.and hQ).or (h.not.and hR)).congr fun ω => by split <;> simp [*]

lemma Test.decide {d : ∀ ω, Decidable (P ω)} (h : Test P) : Test fun ω => @decide (P ω) (d ω) = true :=
  h.congr (by simp)

lemma Test.test_bool_not (h : Test fun ω => u ω = true) : Test fun ω => (!u ω) = true := h.not.congr (by simp)

lemma Test.band (h : Test fun ω => u ω = true) (h' : Test fun ω => v ω = true) : Test fun ω => (u ω && v ω) = true :=
  (h.and h').congr (by simp)

lemma Test.borel₂ (h : Test fun ω => u ω = true) (h' : Test fun ω => v ω = true) : Test fun ω => (u ω || v ω) = true :=
  (h.or h').congr (by simp)

lemma Test.bool_eq (h : Test fun ω => u ω = true) (h' : Test fun ω => v ω = true) : Test fun ω => u ω = v ω :=
  (h.iff h').congr (by simp)

lemma Test.bxor (h : Test fun ω => u ω = true) (h' : Test fun ω => v ω = true) : Test fun ω => (u ω ^^ v ω) = true :=
  (h.bool_eq h').not.congr (by simp)

lemma Test.beq {α : Type} [BEq α] [LawfulBEq α] {x y : Ω → α} (h : Test fun ω => x ω = y ω) :
    Test fun ω => (x ω == y ω) = true := h.congr (by simp)

lemma Test.bool_id (h : Test fun ω => u ω = true) : Test fun ω => u ω = true := h

lemma Test.exists_of_tame {P : Ω → ℕ → Prop} (hP : Test fun x : Ω × ℕ => P x.1 x.2) (hq : Tame q)
    (h : ∀ ω j, P ω j → j < q ω) : Test fun ω => ∃ j, P ω j := (Joint.range hP hq h).subset (by simp)

lemma lt_size_of_testBit {a j : ℕ} (h : a.testBit j = true) : j < a.size := Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)

lemma Easy.bit_fixed (ha : Easy a) (hb : Fixed b) : Test fun ω => (a ω).testBit (b ω) = true :=
  ha.joint.imp fun _ h ω₀ L hL => (h ω₀ L hL).mono le_rfl (by
    rintro _ rfl; exact ⟨_, ⟨b ω₀, rfl⟩, fun ω hω => by simp only [hb.eq _ _ hω.1]⟩)

lemma Easy.up (ha : Easy a) : Easy fun x : Ω × ℕ => a x.1 := ha.weaken Proj.id.fst
lemma Short.up (ha : Short a) : Short fun x : Ω × ℕ => a x.1 := ha.weaken Proj.id.fst
lemma Test.up (h : Test P) : Test fun x : Ω × ℕ => P x.1 := h.weaken Proj.id.fst

lemma Easy.bit (ha : Easy a) : Test fun x : Ω × ℕ => (a x.1).testBit x.2 = true := ha.up.bit_fixed (.snd .id)

lemma Easy.of_bits {T : Ω × ℕ → Prop} (hT : Test T) (hq : Tame q) (e : ∀ ω j, (a ω).testBit j = true ↔ T (ω, j))
    (h : ∀ ω j, T (ω, j) → j < q ω) : Easy a := by
  simp only [← e] at h
  refine ⟨hq.of_le fun ω => Nat.size_le.2 (Nat.lt_pow_two_of_testBit _ fun j hj => ?_),
    (Joint.range (hT.congr fun x => (e x.1 x.2).symm) hq h).subset (Set.subset_insert _ _)⟩
  exact Bool.eq_false_iff.2 fun e => (h ω j e).not_ge hj

lemma Easy.fixed (ha : Fixed a) (h : Tame fun ω => (a ω).size) : Easy a :=
  .of_bits (T := fun x => (a x.1).testBit x.2 = true)
    (.fixed ((((ha.weaken Proj.id.fst).comp Nat.testBit).app (.snd .id)).comp (· = true))) h (by simp)
    fun _ _ => lt_size_of_testBit

lemma Short.fixed (ha : Fixed a) (h : Tame a) : Short a :=
  ⟨h, .fixed ha (h.of_le fun _ => Nat.size_le.2 Nat.lt_two_pow_self)⟩

lemma Short.const (c : ℕ) : Short fun _ : Ω => c := .fixed (.const c) (.const c)
lemma Easy.const (c : ℕ) : Easy fun _ : Ω => c := (Short.const c).easy
lemma Short.snd {π : Ω → Ω' × ℕ} (h : Proj π) : Short fun ω => (π ω).2 := .fixed (.snd h) (.snd h)
lemma Short.idx : Short fun x : Ω × ℕ => x.2 := .snd .id
lemma Short.of_le (ha : Easy a) (hq : Short q) (h : ∀ ω, a ω ≤ q ω) : Short a := ⟨hq.tame.of_le h, ha⟩

lemma Easy.val {π : Ω → With Ω'} (h : Proj π) : Easy fun ω => (π ω).val := by
  refine Easy.weaken (.of_bits (q := fun x : With Ω' => x.val.size)
    (T := fun x : With Ω' × ℕ => x.1.val.testBit x.2 = true) ⟨0, fun x L _ => ?_⟩
    ⟨1, fun ω => ?_⟩ (by simp) fun _ _ => lt_size_of_testBit) h
  · exact ((Has.empty (inp := Ctx.inp (Ω := With Ω' × ℕ))).input
      (g := fun y : With Ω' × ℕ => y.1.val.testBit x.2) ⟨_, .inr ⟨x.2, rfl⟩, rfl⟩).mono (by simp)
      (by rintro _ rfl; exact ⟨_, .inl rfl, fun y hy => by simp only [hy.1.2]⟩)
  · rw [pow_one]; exact le_max_right _ _

lemma lt_size_of_ne {a b j : ℕ} (h : ¬ a.testBit j = b.testBit j) : j < a.size + b.size := by
  have := @lt_size_of_testBit a j
  have := @lt_size_of_testBit b j
  grind

lemma Test.eq (ha : Easy a) (hb : Easy b) : Test fun ω => a ω = b ω :=
  (Test.exists_of_tame (P := fun ω j => ¬ (a ω).testBit j = (b ω).testBit j) (ha.bit.bool_eq hb.bit).not
    (ha.tame.add hb.tame) fun _ _ => lt_size_of_ne).not.congr fun ω => by
      simp only [not_exists, not_not]; exact ⟨Nat.eq_of_testBit_eq, by simp +contextual⟩

lemma Test.cases {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) : Test fun ω => P ω (q ω) :=
  (Test.exists_of_tame (P := fun ω j => j = q ω ∧ P ω j) ((Test.eq Short.idx.easy hq.easy.up).and hP)
    (hq.tame.add (.const 1)) fun _ _ h => by omega).congr (by simp)

lemma Test.testBit (ha : Easy a) (hb : Easy b) : Test fun ω => (a ω).testBit (b ω) = true :=
  (Test.exists_of_tame (P := fun ω j => j = b ω ∧ (a ω).testBit j) ((Test.eq Short.idx.easy hb.up).and ha.bit)
    ha.tame fun _ _ h => lt_size_of_testBit h.2).congr (by simp)

lemma Test.lt (ha : Easy a) (hb : Easy b) : Test fun ω => a ω < b ω := by
  have h1 : Test fun x : Ω × ℕ => ∃ k, x.2 < k ∧ ¬ (a x.1).testBit k = (b x.1).testBit k :=
    .exists_of_tame (.and (.fixed (((Fixed.snd Proj.id.fst).comp LT.lt).app (.snd .id)))
      (ha.up.bit.bool_eq hb.up.bit).not) (ha.up.tame.add hb.up.tame) fun _ _ h => lt_size_of_ne h.2
  refine (Test.exists_of_tame (P := fun ω j => (b ω).testBit j ∧ ¬ (a ω).testBit j ∧
    ¬ ∃ k, j < k ∧ ¬ (a ω).testBit k = (b ω).testBit k) (hb.bit.and (ha.bit.not.and h1.not)) hb.tame
    fun _ _ h => lt_size_of_testBit h.1).congr fun ω => ⟨?_, fun h => ?_⟩
  · rintro ⟨j, h1, h2, h3⟩; exact Nat.lt_of_testBit j (by simpa using h2) h1 (by simpa using h3)
  · obtain ⟨j, h1, h2⟩ := Nat.exists_most_significant_bit (Nat.xor_ne_zero_iff.2 h.ne)
    simp only [Nat.testBit_xor, bne_eq_false_iff_eq, bne_iff_ne] at h1 h2
    have := fun x y => h.not_gt (Nat.lt_of_testBit j x y fun k hk => (h2 k hk).symm)
    exact ⟨j, by grind, by grind, by simpa using h2⟩

lemma Test.le (ha : Easy a) (hb : Easy b) : Test fun ω => a ω ≤ b ω := (Test.lt hb ha).not.congr (by simp)

lemma Test.exists_lt {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∃ j, j < q ω ∧ P ω j :=
  .exists_of_tame ((Test.lt Short.idx.easy hq.easy.up).and hP) hq.tame fun _ _ h => h.1

lemma Test.exists_le {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∃ j, j ≤ q ω ∧ P ω j :=
  .exists_of_tame ((Test.le Short.idx.easy hq.easy.up).and hP) (hq.tame.add (.const 1)) fun _ _ h => by omega

lemma Test.forall_lt {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∀ j, j < q ω → P ω j := (Test.exists_lt (P := fun ω j => ¬ P ω j) hq hP.not).not.congr (by simp)

lemma Test.forall_le {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∀ j, j ≤ q ω → P ω j := (Test.exists_le (P := fun ω j => ¬ P ω j) hq hP.not).not.congr (by simp)

lemma Easy.of_two {T : Ω × ℕ → Prop} (ha : Easy a) (hb : Easy b) (hT : Test T)
    (e : ∀ ω j, (q ω).testBit j = true ↔ T (ω, j)) (h : ∀ ω j, T (ω, j) → (a ω).testBit j ∨ (b ω).testBit j) : Easy q :=
  .of_bits hT (ha.tame.add hb.tame) e fun ω j hj => by
    rcases h ω j hj with h | h <;> have := lt_size_of_testBit h <;> omega

lemma Easy.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => @ite _ (P ω) (d ω) (a ω) (b ω) :=
  .of_two ha hb ((h.up.and ha.bit).or (h.up.not.and hb.bit)) (fun ω j => by split <;> simp [*]) (by grind)

lemma Short.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (ha : Short a) (hb : Short b) :
    Short fun ω => @ite _ (P ω) (d ω) (a ω) (b ω) :=
  ⟨(ha.tame.add hb.tame).of_le fun ω => by split <;> simp, .ite h ha.easy hb.easy⟩

lemma Short.toNat (h : Test fun ω => u ω = true) : Short fun ω => (u ω).toNat :=
  (Short.ite (d := inferInstance) h (.const 1) (.const 0)).congr fun ω => by split <;> simp [*]

lemma Easy.xor (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω ^^^ b ω :=
  .of_two ha hb (ha.bit.bxor hb.bit) (by simp) (by grind)

lemma Easy.land (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω &&& b ω :=
  .of_two ha hb (ha.bit.and hb.bit) (by simp) (by grind)

lemma Easy.lor (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω ||| b ω :=
  .of_two ha hb (ha.bit.or hb.bit) (by simp) (by grind)

lemma Easy.min (ha : Easy a) (hb : Easy b) : Easy fun ω => min (a ω) (b ω) := .ite (.le ha hb) ha hb
lemma Easy.max (ha : Easy a) (hb : Easy b) : Easy fun ω => max (a ω) (b ω) := .ite (.le ha hb) hb ha

lemma Easy.mod_two_pow (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω % 2 ^ b ω :=
  .of_two ha ha ((Test.lt Short.idx.easy hb.up).and ha.bit) (by simp) (by grind)

lemma Easy.compl (ha : Easy a) (hq : Short q) : Easy fun ω => 2 ^ q ω - (a ω % 2 ^ q ω + 1) :=
  .of_bits ((Test.lt Short.idx.easy hq.easy.up).and ha.bit.not) hq.tame
    (fun ω j => by rw [Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow]; grind)
    fun _ _ h => h.1

lemma Easy.add (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω + b ω := by
  have e (ω j) : (a ω + b ω).testBit j = true ↔ ((a ω).testBit j = (b ω).testBit j ↔
      2 ^ j - (a ω % 2 ^ j + 1) < b ω % 2 ^ j) := by
    have := Nat.mod_lt (a ω) (Nat.two_pow_pos j)
    simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div (Nat.two_pow_pos j), decide_eq_decide, decide_eq_true_eq]
    split <;> omega
  refine .of_bits ((ha.bit.bool_eq hb.bit).iff (.lt (ha.up.compl .idx) (hb.up.mod_two_pow Short.idx.easy)))
    ((ha.tame.add hb.tame).add (.const 1)) e fun ω j h => (lt_size_of_testBit ((e ω j).2 h)).trans_le ?_
  exact Nat.size_le.2 ((add_lt_add (Nat.lt_size_self _) (Nat.lt_size_self _)).trans_le (pow_add_pow_le le_rfl _ _))

lemma Short.of_graph (hq : Tame q) (h : Test fun x : Ω × ℕ => x.2 = q x.1) : Short q := by
  have : Test fun x : Ω × ℕ => ∃ i, i = q x.1 ∧ i.testBit x.2 = true :=
    .exists_of_tame (.and (h.weaken (Proj.pair Proj.id.fst.fst .id))
      (.fixed ((((Fixed.snd .id).comp Nat.testBit).app (.snd Proj.id.fst)).comp (· = true))))
      ((hq.weaken Proj.id.fst).add (.const 1)) fun _ _ h => by omega
  exact ⟨hq, .of_bits this hq (by simp) fun ω j ⟨_, e, h⟩ =>
    Nat.lt_two_pow_self.trans_le (e ▸ Nat.ge_two_pow_of_testBit h)⟩

lemma Short.size (ha : Easy a) : Short fun ω => (a ω).size := by
  have h1 : Test fun x : Ω × ℕ => (a x.1).size ≤ x.2 :=
    (Test.eq (ha.up.mod_two_pow Short.idx.easy) ha.up).congr fun x => by
      rw [Nat.size_le, Nat.mod_eq_iff_lt (by positivity)]
  refine .of_graph ha.tame ((h1.and (Test.forall_lt (P := fun x j => ¬ (a x.1).size ≤ j) .idx
    (h1.weaken (Proj.pair Proj.id.fst.fst .id)).not)).congr fun x => ⟨fun h => ?_, by grind⟩)
  have := h.2 (a x.1).size
  omega

lemma Easy.sub (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω - b ω :=
  (Easy.ite (d := inferInstance) (.le hb ha) (((ha.compl (.size ha)).add hb).compl (.size ha)) (.const 0)).congr
    fun ω => by
      have := Nat.lt_size_self (a ω)
      split
      · rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt] <;> omega
      · omega

lemma Easy.div_two_pow (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω / 2 ^ b ω :=
  .of_bits (.testBit ha.up (Short.idx.easy.add hb.up)) ha.tame (by simp [Nat.testBit_div_two_pow])
    fun _ _ h => (Nat.le_add_right _ _).trans_lt (lt_size_of_testBit h)

lemma Easy.mul_two_pow (ha : Easy a) (hq : Short q) : Easy fun ω => a ω * 2 ^ q ω :=
  .of_bits ((Test.le hq.easy.up Short.idx.easy).and (.testBit ha.up (Short.idx.easy.sub hq.easy.up)))
    (ha.tame.add hq.tame) (by simp [Nat.testBit_mul_two_pow])
    fun _ _ h => by have := lt_size_of_testBit h.2; simp only at this; omega

end GaussianFoundations.Seed.Circ
