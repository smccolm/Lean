-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Machines

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack

/-- `if v = 0 then 0 else g (v - 1)`, as used in `Seed.Pack.Packed.sum_items_eq_sum_range`, `Seed.Pack.easy_opt`. -/
def opt {M : Type} [Zero M] (g : ℕ → M) (v : ℕ) : M := if v = 0 then 0 else g (v - 1)

variable (S : System)

/-- Construction for line used in `Seed.Pack.easy_size`, `Seed.Pack.Setup.size_le`. -/
def size : ℕ → ℕ := opt fun a => S.item.deg a + 1

/-- Construction for line used in `Seed.Pack.easy_rank`, `Seed.Pack.Setup.prefix_eq`. -/
def rank : ℕ → ℕ := opt fun a => S.key a + 1

/-- Predicate for line used in `Seed.Pack.Packed.valid`, `Seed.Pack.packed_place`. -/
def Packed (N : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ o < N, f o ≠ 0 → S.valid (f o - 1) ∧ ∑ p ∈ range o, size S (f p) = o ∧
    (range o).sup (fun p => rank S (f p)) ≤ S.key (f o - 1)

/-- `((range N).filter (f · ≠ 0)).image (f · - 1)`, as used in `Seed.Pack.mem_items_iff`, `Seed.Pack.items_place_eq`. -/
def items (N : ℕ) (f : ℕ → ℕ) : Finset ℕ := ((range N).filter (f · ≠ 0)).image (f · - 1)

/-- `∑ b ∈ R with S.key b < S.key a, (S.item.deg b + 1)`, as used in `Seed.Pack.offset_lt`, `Seed.Pack.place_offset`. -/
def offset (R : Finset ℕ) (a : ℕ) : ℕ := ∑ b ∈ R with S.key b < S.key a, (S.item.deg b + 1)

/-- `if h : ∃ a ∈ R, offset S R a = o then h.choose + 1 else 0`, as used in `Seed.Pack.place_spec`, `Seed.Pack.place_offset`. -/
def place (R : Finset ℕ) (o : ℕ) : ℕ := if h : ∃ a ∈ R, offset S R a = o then h.choose + 1 else 0

variable {S} {N o p a b : ℕ} {f : ℕ → ℕ} {R : Finset ℕ}

lemma mem_items_iff : a ∈ items N f ↔ ∃ o < N, f o ≠ 0 ∧ f o - 1 = a := by simp [items, and_assoc]

lemma Packed.key_lt (H : Packed S N f) (ho : o < N) (fo : f o ≠ 0) (fp : f p ≠ 0) (h : p < o) :
    S.key (f p - 1) < S.key (f o - 1) := by
  have := Finset.sup_le_iff.1 (H o ho fo).2.2 p (mem_range.2 h)
  rwa [rank, opt, ite_eq_right fp] at this

lemma Packed.key_lt_iff (H : Packed S N f) (ho : o < N) (hp : p < N) (fo : f o ≠ 0) (fp : f p ≠ 0) :
    S.key (f p - 1) < S.key (f o - 1) ↔ p < o := by
  refine ⟨fun h => ?_, H.key_lt ho fo fp⟩
  rcases lt_trichotomy p o with h' | rfl | h'
  · exact h'
  · omega
  · have := H.key_lt hp fp fo h'; omega

lemma Packed.sum_items_eq_sum_range {M : Type} [AddCommMonoid M] (H : Packed S N f) (g : ℕ → M) :
    ∑ a ∈ items N f, g a = ∑ o ∈ range N, opt g (f o) := by
  rw [items, sum_image, sum_filter]
  · simp [opt]
  · intro o ho p hp e
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ho hp e
    have h1 := H.key_lt_iff ho.1 hp.1 ho.2 hp.2
    have h2 := H.key_lt_iff hp.1 ho.1 hp.2 ho.2
    rw [e] at h1 h2; omega

lemma Packed.offset_eq (H : Packed S N f) (ho : o < N) (fo : f o ≠ 0) : offset S (items N f) (f o - 1) = o := by
  refine Eq.trans ?_ (H o ho fo).2.1
  rw [offset, sum_filter, H.sum_items_eq_sum_range, show range o = (range N).filter (· < o) by ext; simp; omega, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  by_cases fp : f p = 0
  · simp [opt, size, fp]
  · simp [opt, size, fp, H.key_lt_iff ho (mem_range.1 hp) fo fp]

lemma Packed.valid (H : Packed S N f) (ha : a ∈ items N f) : S.valid a := by
  obtain ⟨o, ho, fo, rfl⟩ := mem_items_iff.1 ha
  exact (H o ho fo).1

lemma Packed.place_items_eq (H : Packed S N f) (h0 : ∀ o, f o ≠ 0 → o < N) : place S (items N f) = f := by
  ext o
  unfold place
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h.choose_spec
    generalize h.choose = a at *
    obtain ⟨p, hp, fp, rfl⟩ := mem_items_iff.1 h1
    rw [H.offset_eq hp fp] at h2
    subst h2; omega
  · by_contra fo
    have fo := Ne.symm fo
    exact h ⟨_, mem_items_iff.2 ⟨o, h0 o fo, fo, rfl⟩, H.offset_eq (h0 o fo) fo⟩

lemma offset_lt (ha : a ∈ R) (h : S.key a < S.key b) : offset S R a < offset S R b :=
  sum_lt_sum_of_subset (i := a) (fun c => by simp only [mem_filter]; exact fun hc => ⟨hc.1, hc.2.trans h⟩)
    (by simp [ha, h]) (by simp) (by omega) (by simp)

lemma offset_lt_sum (ha : a ∈ R) : offset S R a < ∑ b ∈ R, (S.item.deg b + 1) :=
  sum_lt_sum_of_subset (filter_subset _ _) ha (by simp) (by omega) (by simp)

lemma offset_lt_iff (ha : a ∈ R) (hb : b ∈ R) : offset S R a < offset S R b ↔ S.key a < S.key b := by
  refine ⟨fun h => ?_, offset_lt ha⟩
  rcases lt_trichotomy (S.key a) (S.key b) with h' | h' | h'
  · exact h'
  · simp [offset, h'] at h
  · have := offset_lt hb h'; omega

lemma place_spec (h : place S R o ≠ 0) : place S R o - 1 ∈ R ∧ offset S R (place S R o - 1) = o := by
  unfold place at h ⊢
  split_ifs at h ⊢ with h'
  · exact h'.choose_spec
  · exact absurd rfl h

lemma place_offset (hR : Set.InjOn S.key R) (ha : a ∈ R) : place S R (offset S R a) = a + 1 := by
  have h : ∃ b ∈ R, offset S R b = offset S R a := ⟨a, ha, rfl⟩
  rw [place, dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have := offset_lt_iff (S := S) ha h1
  have := offset_lt_iff (S := S) h1 ha
  exact congrArg (· + 1) (hR h1 ha (by omega))

lemma items_place_eq (hR : Set.InjOn S.key R) (hN : ∑ b ∈ R, (S.item.deg b + 1) ≤ N) : items N (place S R) = R := by
  ext a
  rw [mem_items_iff]
  constructor
  · rintro ⟨o, -, h, rfl⟩; exact (place_spec h).1
  · exact fun ha => ⟨_, (offset_lt_sum ha).trans_le hN, by simp [place_offset hR ha]⟩

lemma packed_place (hR : Set.InjOn S.key R) (hv : ∀ a ∈ R, S.valid a) : Packed S N (place S R) := by
  intro o _ fo
  obtain ⟨ha, e⟩ := place_spec fo
  generalize place S R o - 1 = a at *
  subst e
  refine ⟨hv a ha, ?_, Finset.sup_le fun p hp => ?_⟩
  · refine (sum_of_injOn (s := R.filter (S.key · < S.key a)) (f := fun b => S.item.deg b + 1) (offset S R)
      ?_ ?_ ?_ ?_).symm
    · intro b hb c hc e
      have := place_offset hR (mem_filter.1 hb).1
      rw [e, place_offset hR (mem_filter.1 hc).1] at this
      omega
    · exact fun b hb => mem_range.2 (offset_lt (mem_filter.1 hb).1 (mem_filter.1 hb).2)
    · intro p hp h
      by_cases fp : place S R p = 0
      · simp [size, opt, fp]
      · obtain ⟨hb, e⟩ := place_spec fp
        exact (h ⟨_, mem_filter.2 ⟨hb, (offset_lt_iff hb ha).1 (by rw [e]; exact mem_range.1 hp)⟩, e⟩).elim
    · intro b hb
      simp [place_offset hR (mem_filter.1 hb).1, size, opt]
  · by_cases fp : place S R p = 0
    · simp [rank, opt, fp]
    · obtain ⟨hb, e⟩ := place_spec fp
      rw [rank, opt, ite_eq_right fp]
      exact (offset_lt_iff hb ha).1 (by rw [e]; exact mem_range.1 hp)

/-- `a / 2 ^ (W * j) % 2 ^ W`, as used in `Seed.Pack.fld_lt`, `Seed.Pack.fld_succ`. -/
def fld (W a j : ℕ) : ℕ := a / 2 ^ (W * j) % 2 ^ W

/-- `∑ j ∈ range n, g j * 2 ^ (W * j)`, as used in `Seed.Pack.encode_add`, `Seed.Pack.fld_encode`. -/
def enc (W n : ℕ) (g : ℕ → ℕ) : ℕ := ∑ j ∈ range n, g j * 2 ^ (W * j)

variable {W n : ℕ} {g : ℕ → ℕ}

lemma fld_lt (W a j : ℕ) : fld W a j < 2 ^ W := Nat.mod_lt _ (by positivity)

lemma fld_succ (j : ℕ) : fld W a (j + 1) = fld W (a / 2 ^ W) j := by
  rw [fld, fld, Nat.div_div_eq_div_mul]; congr 2; ring

lemma encode_succ : enc W (n + 1) g = g 0 + 2 ^ W * enc W n fun j => g (j + 1) := by
  rw [enc, enc, sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun _ _ => by ring

lemma encode_add (g g' : ℕ → ℕ) : enc W n g + enc W n g' = enc W n fun j => g j + g' j := by
  simp [enc, add_mul, sum_add_distrib]

lemma encoding_lt_two_pow (h : ∀ j < n, g j < 2 ^ W) : enc W n g < 2 ^ (W * n) := by
  induction n generalizing g with
  | zero => simp [enc]
  | succ n ih =>
    have := ih (g := fun j => g (j + 1)) fun j hj => h _ (by omega)
    rw [encode_succ, mul_add, pow_add, mul_one]
    nlinarith [h 0 (by omega)]

lemma fld_encode (h : ∀ j < n, g j < 2 ^ W) {j : ℕ} (hj : j < n) : fld W (enc W n g) j = g j := by
  induction n generalizing g j with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [encode_succ]
    cases j with
    | zero => simp [fld, Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [fld_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun j hj => h _ (by omega)) (by omega)

lemma encode_fld (ha : a < 2 ^ (W * n)) (h : ∀ j < n, fld W a j = g j) : enc W n g = a := by
  induction n generalizing g a with
  | zero => simp [enc] at ha ⊢; omega
  | succ n ih =>
    rw [encode_succ, ih (a := a / 2 ^ W), ← h 0 (by omega)]
    · simp [fld, Nat.mod_add_div]
    · exact Nat.div_lt_of_lt_mul (ha.trans_eq (by ring))
    · exact fun j hj => (fld_succ j).symm.trans (h _ (by omega))

end GaussianFoundations.Seed.Pack
