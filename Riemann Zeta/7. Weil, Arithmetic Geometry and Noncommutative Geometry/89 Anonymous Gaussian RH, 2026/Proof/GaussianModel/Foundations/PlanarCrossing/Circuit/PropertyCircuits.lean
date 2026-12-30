-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Machines

open Classical

namespace GaussianFoundations.Seed.Circ

variable {Ω Ω' α β : Type}

/-- Predicate for property circuits used in `Seed.Circ.Has.mono`, `Seed.Circ.Has.gate`. -/
def Has (n : ℕ) (inp : Set (Ω → Bool)) (D : Set Ω) (s : ℕ) (A : Set (Ω → Prop)) : Prop :=
  ∃ l, Circuit n inp l ∧ l.length ≤ s ∧ ∀ P ∈ A, ∃ g ∈ l, ∀ ω ∈ D, (g ω = true ↔ P ω)

section Has

variable {n n' s s' : ℕ} {inp : Set (Ω → Bool)} {D : Set Ω} {A B : Set (Ω → Prop)} {P : Ω → Prop}

lemma Has.empty : Has n inp D 0 ∅ := ⟨[], .nil, le_rfl, by simp⟩

lemma Has.mono (h : Has n inp D s A) (hs : s ≤ s') (hA : ∀ P ∈ B, ∃ Q ∈ A, ∀ ω ∈ D, (Q ω ↔ P ω)) :
    Has n inp D s' B := by
  obtain ⟨l, hl, hl', h⟩ := h
  refine ⟨l, hl, hl'.trans hs, fun P hP => ?_⟩
  obtain ⟨Q, hQ, e⟩ := hA P hP
  obtain ⟨g, hg, e'⟩ := h Q hQ
  exact ⟨g, hg, fun ω hω => (e' ω hω).trans (e ω hω)⟩

lemma Has.subset (h : Has n inp D s A) (hs : s ≤ s') (hA : B ⊆ A) : Has n inp D s' B :=
  h.mono hs fun P hP => ⟨P, hA hP, by simp⟩

lemma Has.input (h : Has n inp D s A) {g} (hg : g ∈ inp) : Has n inp D (s + 1) (insert (g · = true) A) := by
  obtain ⟨l, hl, hl', h⟩ := h
  refine ⟨g :: l, .input hg hl, by simpa, ?_⟩
  rintro P (rfl | hP)
  · exact ⟨g, by simp, by simp⟩
  · exact (h P hP).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

lemma Has.gate (h : Has n inp D s A) (args : List (Ω → Prop)) (ha : ∀ Q ∈ args, Q ∈ A) (hn : args.length ≤ n)
    (hP : ∀ ω ∈ D, ∀ ω' ∈ D, (∀ Q ∈ args, (Q ω ↔ Q ω')) → P ω → P ω') : Has n inp D (s + 1) (insert P A) := by
  obtain ⟨l, hl, hl', h⟩ := h
  choose! G hG e using h
  refine ⟨(fun ω => decide (∃ ω' ∈ D, (∀ Q ∈ args, G Q ω' = G Q ω) ∧ P ω')) :: l,
    .gate (args.map G) ?_ (by simpa) ?_ hl, by simpa, ?_⟩
  · intro g hg
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hg
    exact hG Q (ha Q hQ)
  · intro ω ω' h
    rw [List.forall_mem_map] at h
    rw [decide_eq_decide]
    simp +contextual only [h]
  · rintro Q (rfl | hQ)
    · refine ⟨_, List.mem_cons_self, fun ω hω => ?_⟩
      rw [decide_eq_true_eq]
      refine ⟨fun ⟨ω', hω', h, h'⟩ => hP ω' hω' ω hω (fun R hR => ?_) h', fun h => ⟨ω, hω, by simp, h⟩⟩
      rw [← e R (ha R hR) ω hω, ← e R (ha R hR) ω' hω', h R hR]
    · exact ⟨G Q, List.mem_cons_of_mem _ (hG Q hQ), e Q hQ⟩

lemma Has.subst {inp' : Set (Ω' → Bool)} {D' : Set Ω'} {B : Set (Ω' → Prop)} (h : Has n inp D s A)
    (h' : Has n' inp' D' s' B) (hn : n' ≤ n) (φ : Ω → Ω') (hφ : ∀ ω ∈ D, φ ω ∈ D')
    (hi : ∀ g ∈ inp', g ∘ φ ∈ inp ∨ (fun ω => g (φ ω) = true) ∈ A) :
    Has n inp D (s + s') (A ∪ (· ∘ φ) '' B) := by
  obtain ⟨l, hl, hl', h'⟩ := h'
  have key : Has n inp D (s + l.length) (A ∪ {P | ∃ g ∈ l, P = fun ω => g (φ ω) = true}) := by
    clear hl' h'
    have sub (f) (l : List (Ω' → Bool)) : A ∪ {P | ∃ g ∈ f :: l, P = fun ω => g (φ ω) = true} ⊆
        insert (fun ω => f (φ ω) = true) (A ∪ {P | ∃ g ∈ l, P = fun ω => g (φ ω) = true}) := by
      intro P; simp; tauto
    induction hl with
    | nil => simpa using h
    | @input f l hf _ ih =>
      rcases hi f hf with hf | hf
      · exact (ih.input hf).subset le_rfl (sub f l)
      · exact ih.subset (by simp) ((sub f l).trans (Set.insert_subset (.inl hf) subset_rfl))
    | @gate f l args ha hn' hf _ ih =>
      refine (ih.gate (args.map fun g ω => g (φ ω) = true) ?_ (by simpa using hn'.trans hn) ?_).subset le_rfl (sub f l)
      · rw [List.forall_mem_map]; exact fun g hg => .inr ⟨g, ha hg, rfl⟩
      · intro ω _ ω' _ e
        rw [List.forall_mem_map] at e
        rw [hf (φ ω) (φ ω') fun g hg => Bool.eq_iff_iff.2 (e g hg)]; exact id
  refine key.mono (by omega) ?_
  rintro P (hP | ⟨P, hP, rfl⟩)
  · exact ⟨P, .inl hP, by simp⟩
  · obtain ⟨g, hg, e⟩ := h' P hP
    exact ⟨_, .inr ⟨g, hg, rfl⟩, fun ω hω => e _ (hφ ω hω)⟩

lemma Has.union (h : Has n inp D s A) (h' : Has n inp D s' B) : Has n inp D (s + s') (A ∪ B) := by
  simpa using h.subst h' le_rfl id (fun _ => id) fun _ => .inl

end Has

/-- Structure for property circuits with fields including `same`, `fan`, `size`, `inp`. See `Seed.Circ.Proj.id`. -/
class Ctx (Ω : Type) where
  /-- Field of `Ctx` used by `Seed.Circ.dom`. -/
  same : Ω → Ω → Prop
  /-- Field of `Ctx` used by `Seed.Circ.Joint`. -/
  fan : Ω → ℕ
  /-- Field of `Ctx` used by `Seed.Circ.dom`, `Seed.Circ.Tame`. -/
  size : Ω → ℕ
  /-- Field of `Ctx` used by `Seed.Circ.Joint`. -/
  inp : Set (Ω → Bool)
  two_le_fan : ∀ ω, 2 ≤ fan ω
  two_le_size : ∀ ω, 2 ≤ size ω

open Ctx

variable [Ctx Ω] [Ctx Ω']

instance : Ctx (Ω × ℕ) where
  same x y := same x.1 y.1 ∧ y.2 = x.2
  fan x := fan x.1
  size x := max (size x.1) x.2
  inp := (· ∘ Prod.fst) '' inp
  two_le_fan x := two_le_fan x.1
  two_le_size x := le_max_of_le_left (two_le_size x.1)

/-- Structure for property circuits with fields `old`, `val`. See `Seed.Circ.Proj.old`. -/
structure With (Ω : Type) where
  /-- Field of `With` used by `Seed.Circ.Proj.old`, `Seed.Circ.Easy.iterate`. -/
  old : Ω
  /-- Field of `With` used by `Seed.Circ.Easy.val`, `Seed.Circ.Easy.iterate`. -/
  val : ℕ

instance : Ctx (With Ω) where
  same x y := same x.old y.old
  fan x := fan x.old
  size x := max (size x.old) x.val.size
  inp := (· ∘ With.old) '' inp ∪ Set.range fun k x => x.val.testBit k
  two_le_fan x := two_le_fan x.old
  two_le_size x := le_max_of_le_left (two_le_size x.old)

/-- `{ω | same ω₀ ω ∧ size ω ≤ L}`, as used in `Seed.Circ.Joint`. -/
def dom (ω₀ : Ω) (L : ℕ) : Set Ω := {ω | same ω₀ ω ∧ size ω ≤ L}

/-- Predicate for property circuits used in `Seed.Circ.Joint.range`, `Seed.Circ.Joint.weaken`. -/
def Joint (A : Set (Ω → Prop)) : Prop := ∃ K, ∀ (ω₀ : Ω) L, size ω₀ ≤ L → Has (fan ω₀) inp (dom ω₀ L) (L ^ K) A

/-- `Joint {P}`, as used in `Seed.Circ.Test.fixed`, `Seed.Circ.Test.const`. -/
def Test (P : Ω → Prop) : Prop := Joint {P}

/-- `∃ K, ∀ ω, q ω ≤ size ω ^ K`, as used in `Seed.Circ.Tame.add`, `Seed.Circ.Tame.mul`. -/
def Tame (q : Ω → ℕ) : Prop := ∃ K, ∀ ω, q ω ≤ size ω ^ K

/-- In the treatment of property circuits, `bits` denotes `Set.range fun j ω => (f ω).testBit j = true`. -/
def bits (f : Ω → ℕ) : Set (Ω → Prop) := Set.range fun j ω => (f ω).testBit j = true

/-- Conditions for property circuits with fields `tame`, `joint`. See `Seed.Circ.Easy.weaken`. -/
structure Easy (f : Ω → ℕ) : Prop where
  tame : Tame fun ω => (f ω).size
  joint : Joint (bits f)

/-- Conditions for property circuits with fields `tame`, `easy`. See `Seed.Circ.Short.weaken`. -/
structure Short (q : Ω → ℕ) : Prop where
  tame : Tame q
  easy : Easy q

/-- Conditions for property circuits with fields `eq`. See `Seed.Circ.Fixed.app`. -/
structure Fixed (f : Ω → α) : Prop where
  eq : ∀ ω₀ ω, same ω₀ ω → f ω = f ω₀

/-- Conditions for property circuits with fields `same`, `fan`, `size`, `inp`. See `Seed.Circ.Proj.id`. -/
structure Proj (π : Ω → Ω') : Prop where
  same : ∀ ω₀ ω, same ω₀ ω → same (π ω₀) (π ω)
  fan : ∀ ω, fan (π ω) ≤ fan ω
  size : ∀ ω, size (π ω) ≤ size ω
  inp : ∀ g ∈ inp, g ∘ π ∈ inp

lemma Proj.id : Proj fun ω : Ω => ω := ⟨fun _ _ h => h, fun _ => le_rfl, fun _ => le_rfl, fun _ h => h⟩

lemma Proj.fst {π : Ω → Ω' × ℕ} (h : Proj π) : Proj fun ω => (π ω).1 :=
  ⟨fun _ _ e => (h.same _ _ e).1, h.fan, fun ω => le_of_max_le_left (h.size ω), fun g hg => h.inp _ ⟨g, hg, rfl⟩⟩

lemma Proj.old {π : Ω → With Ω'} (h : Proj π) : Proj fun ω => (π ω).old :=
  ⟨h.same, h.fan, fun ω => le_of_max_le_left (h.size ω), fun g hg => h.inp _ (.inl ⟨g, hg, rfl⟩)⟩

lemma Proj.pair {Ω'' : Type} [Ctx Ω''] {π : Ω → Ω'} {σ : Ω → Ω'' × ℕ} (h : Proj π) (h' : Proj σ) :
    Proj fun ω => (π ω, (σ ω).2) :=
  ⟨fun _ _ e => ⟨h.same _ _ e, (h'.same _ _ e).2⟩, h.fan, fun ω => max_le (h.size ω) (le_of_max_le_right (h'.size ω)),
    by rintro _ ⟨g, hg, rfl⟩; exact h.inp g hg⟩

lemma Fixed.const (c : α) : Fixed fun _ : Ω => c := ⟨fun _ _ _ => rfl⟩

lemma Fixed.app {f : Ω → α → β} {a : Ω → α} (hf : Fixed f) (ha : Fixed a) : Fixed fun ω => f ω (a ω) :=
  ⟨fun _ _ e => by rw [hf.eq _ _ e, ha.eq _ _ e]⟩

lemma Fixed.comp (f : α → β) {a : Ω → α} (ha : Fixed a) : Fixed fun ω => f (a ω) := (Fixed.const f).app ha

lemma Fixed.snd {π : Ω → Ω' × ℕ} (h : Proj π) : Fixed fun ω => (π ω).2 := ⟨fun _ _ e => (h.same _ _ e).2⟩

variable {π : Ω → Ω'} {P Q : Ω → Prop} {q r : Ω → ℕ}

lemma Fixed.weaken {f : Ω' → α} (hf : Fixed f) (h : Proj π) : Fixed fun ω => f (π ω) :=
  ⟨fun _ _ e => hf.eq _ _ (h.same _ _ e)⟩

lemma Tame.weaken {f : Ω' → ℕ} (hf : Tame f) (h : Proj π) : Tame fun ω => f (π ω) :=
  hf.imp fun _ hK ω => (hK _).trans (Nat.pow_le_pow_left (h.size ω) _)

lemma Joint.weaken {A : Set (Ω' → Prop)} (hA : Joint A) (h : Proj π) : Joint ((· ∘ π) '' A) :=
  hA.imp fun K hK ω₀ L hL => by
    simpa using (Has.empty (inp := inp) (D := dom ω₀ L)).subst (hK (π ω₀) L ((h.size _).trans hL)) (h.fan ω₀) π
      (fun ω hω => ⟨h.same _ _ hω.1, (h.size _).trans hω.2⟩) fun g hg => .inl (h.inp g hg)

lemma Test.weaken {P : Ω' → Prop} (hP : Test P) (h : Proj π) : Test fun ω => P (π ω) := by
  have := Joint.weaken hP h
  rwa [Set.image_singleton] at this

lemma Easy.weaken {f : Ω' → ℕ} (hf : Easy f) (h : Proj π) : Easy fun ω => f (π ω) :=
  ⟨hf.tame.weaken h, by have := hf.joint.weaken h; rwa [bits, ← Set.range_comp] at this⟩

lemma Short.weaken {f : Ω' → ℕ} (hf : Short f) (h : Proj π) : Short fun ω => f (π ω) :=
  ⟨hf.tame.weaken h, hf.easy.weaken h⟩

lemma pow_add_pow_le {L : ℕ} (hL : 2 ≤ L) (a b : ℕ) : L ^ a + L ^ b ≤ L ^ (a + b + 1) := by
  have h1 : L ^ a ≤ L ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : L ^ b ≤ L ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (L ^ (a + b)) hL]

lemma Tame.of_le (h : Tame q) (hr : ∀ ω, r ω ≤ q ω) : Tame r := h.imp fun _ h ω => (hr ω).trans (h ω)

lemma Tame.const (c : ℕ) : Tame fun _ : Ω => c :=
  ⟨c, fun ω => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (two_le_size ω) _)⟩

lemma Tame.add : Tame q → Tame r → Tame fun ω => q ω + r ω :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun ω => (add_le_add (ha ω) (hb ω)).trans (pow_add_pow_le (two_le_size ω) _ _)⟩

lemma Tame.mul : Tame q → Tame r → Tame fun ω => q ω * r ω :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun ω => by rw [pow_add]; exact Nat.mul_le_mul (ha ω) (hb ω)⟩

lemma Tame.snd {π : Ω → Ω' × ℕ} (h : Proj π) : Tame fun ω => (π ω).2 :=
  ⟨1, fun ω => by rw [pow_one]; exact le_of_max_le_right (h.size ω)⟩

lemma Joint.subset {A B : Set (Ω → Prop)} (h : Joint A) (hB : B ⊆ A) : Joint B :=
  h.imp fun _ h ω₀ L hL => (h ω₀ L hL).subset le_rfl hB

lemma Test.congr (h : Test P) (e : ∀ ω, P ω ↔ Q ω) : Test Q := funext (fun ω => propext (e ω)) ▸ h

lemma Easy.congr (h : Easy q) (e : ∀ ω, q ω = r ω) : Easy r := funext e ▸ h

lemma Short.congr (h : Short q) (e : ∀ ω, q ω = r ω) : Short r := funext e ▸ h

lemma Test.fixed (h : Fixed P) : Test P :=
  ⟨0, fun ω₀ L _ => (Has.empty.gate (P := P) [] (by simp) (by simp) fun ω hω ω' hω' _ => by
    rw [h.eq _ _ hω.1, h.eq _ _ hω'.1]; exact fun h => h).subset (by simp) (by simp)⟩

lemma Test.const (c : Prop) : Test fun _ : Ω => c := .fixed (.const c)

lemma Test.binary (op : Prop → Prop → Prop) : Test P → Test Q → Test fun ω => op (P ω) (Q ω) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b + 1 + 0 + 1, fun ω₀ L hL => ?_⟩
  have h2 := (two_le_size ω₀).trans hL
  refine (((ha ω₀ L hL).union (hb ω₀ L hL)).gate (P := fun ω => op (P ω) (Q ω)) [P, Q] (by simp) (two_le_fan ω₀)
    fun ω _ ω' _ e => ?_).subset ?_ (by simp)
  · rw [e P (by simp), e Q (by simp)]; exact fun h => h
  · exact (Nat.add_le_add_right (pow_add_pow_le h2 a b) 1).trans (pow_add_pow_le h2 _ 0)

lemma Joint.range {P : Ω → ℕ → Prop} (hP : Test fun x : Ω × ℕ => P x.1 x.2) (hq : Tame q)
    (h : ∀ ω j, P ω j → j < q ω) : Joint (insert (fun ω => ∃ j, P ω j) (Set.range fun j ω => P ω j)) := by
  obtain ⟨K, hK⟩ := hP
  obtain ⟨k, hk⟩ := hq
  refine ⟨(k + 1) * (2 + (K + 1) + 1), fun ω₀ L hL => ?_⟩
  have h2 := (two_le_size ω₀).trans hL
  have hN : L ≤ L ^ (k + 1) := Nat.le_self_pow (by omega) _
  have hb (ω) (hω : ω ∈ dom ω₀ L) (j) (hj : P ω j) : j < L ^ (k + 1) :=
    (h ω j hj).trans_le ((hk ω).trans (pow_le_pow hω.2 (by omega) (by omega)))
  rw [pow_mul]
  generalize L ^ (k + 1) = N at *
  have key (m) (hm : m ≤ N + 1) : Has (fan ω₀) inp (dom ω₀ L) (m * (N ^ K + 1) + 1)
      (insert (fun ω => ∃ j < m, P ω j) ((fun j ω => P ω j) '' Set.Iio m)) := by
    induction m with
    | zero => simpa using Has.empty.gate (P := fun _ => False) [] (by simp) (by simp) (by simp)
    | succ m ih =>
      have := (ih (by omega)).subst (hK (ω₀, m) N (max_le (hL.trans hN) (by simpa using hm))) le_rfl (·, m)
        (fun ω hω => ⟨⟨hω.1, rfl⟩, max_le (hω.2.trans hN) (by simpa using hm)⟩) (by rintro _ ⟨g, hg, rfl⟩; exact .inl hg)
      rw [Set.image_singleton] at this
      refine (this.gate (P := fun ω => ∃ j < m + 1, P ω j) [fun ω => ∃ j < m, P ω j, fun ω => P ω m]
        (by simp [Function.comp_def]) (two_le_fan ω₀) fun ω _ ω' _ e => ?_).subset (by ring_nf; rfl)
        (Set.insert_subset_insert ?_)
      · simp only [List.forall_mem_cons] at e
        simp only [Nat.exists_lt_succ_right, e.1, e.2.1, imp_self]
      · rintro _ ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inl (.inr ⟨j, hj, rfl⟩)
        · exact .inr rfl
  refine (key _ le_rfl).mono ?_ ?_
  · have h2 : 2 ≤ N := by omega
    refine le_trans (Nat.add_le_add_right ?_ 1) (pow_add_pow_le h2 (2 + (K + 1)) 0)
    rw [pow_add N 2]
    exact Nat.mul_le_mul (by nlinarith) (pow_add_pow_le h2 K 0)
  · rintro _ (rfl | ⟨j, rfl⟩)
    · exact ⟨_, .inl rfl, fun ω hω => exists_congr fun j => and_iff_right_of_imp fun hj => (hb ω hω j hj).trans (by simp)⟩
    · refine ⟨_, .inr ⟨min j N, by simp, rfl⟩, fun ω hω => ?_⟩
      rcases le_total j N with hj | hj
      · simp [hj]
      · simp only [min_eq_right hj]
        exact iff_of_false (fun h => (hb ω hω _ h).false) fun h => (hb ω hω _ h).not_ge hj

end GaussianFoundations.Seed.Circ
