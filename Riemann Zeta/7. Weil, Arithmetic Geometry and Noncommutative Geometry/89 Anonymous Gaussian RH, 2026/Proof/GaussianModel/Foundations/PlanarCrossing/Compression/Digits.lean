-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Compression.FrameSums

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Round

variable {T ι : Type}

/-- Construction for digits used in `Seed.Round.push_add`, `Seed.Round.sum_push`. -/
def push (a b d e : ℤ) (c : Counter) : Counter
  | 0 => c 0 + a
  | 1 => c 1 + b
  | 2 => d
  | 3 => e
  | i + 4 => c i

lemma push_add (a b d e a' b' d' e' : ℤ) (c c' : Counter) :
    push a b d e c + push a' b' d' e' c' = push (a + a') (b + b') (d + d') (e + e') (c + c') := by
  ext (_ | _ | _ | _ | i) <;> simp [push] <;> ring

lemma push_zero : push 0 0 0 0 0 = 0 := by ext (_ | _ | _ | _ | i) <;> rfl

lemma smul_push (n : ℕ) (a b d e : ℤ) (c : Counter) :
    n • push a b d e c = push (n * a) (n * b) (n * d) (n * e) (n • c) := by
  ext (_ | _ | _ | _ | i) <;> simp [push, mul_add]

lemma sum_map_push (R : Multiset T) (a b d e : T → ℤ) (c : T → Counter) :
    (R.map fun t => push (a t) (b t) (d t) (e t) (c t)).sum =
      push (R.map a).sum (R.map b).sum (R.map d).sum (R.map e).sum (R.map c).sum := by
  induction R using Multiset.induction with
  | empty => exact push_zero.symm
  | cons t R ih => simp [ih, push_add]

lemma sum_push (s : Finset T) (a b d e : T → ℤ) (c : T → Counter) : ∑ t ∈ s, push (a t) (b t) (d t) (e t) (c t) =
    push (∑ t ∈ s, a t) (∑ t ∈ s, b t) (∑ t ∈ s, d t) (∑ t ∈ s, e t) (∑ t ∈ s, c t) := sum_map_push ..

lemma push_nonneg {a b d e : ℤ} {c : Counter} :
    0 ≤ push a b d e c ↔ 0 ≤ c ∧ 0 ≤ c 0 + a ∧ 0 ≤ c 1 + b ∧ 0 ≤ d ∧ 0 ≤ e :=
  ⟨fun h => ⟨fun i => h (i + 4), h 0, h 1, h 2, h 3⟩, fun ⟨h, h0, h1, h2, h3⟩ => by
    rintro (_ | _ | _ | _ | i); exacts [h0, h1, h2, h3, h i]⟩

/-- `push (-τ.j - τ.ν) τ.neg.toNat (c 0 - τ.j) (-τ.error.toNat) c`, as used in `Seed.Round.agree_prod`, `Seed.Round.agree_frame`. -/
def tagCount (τ : Term) (c : Counter) : Counter := push (-τ.j - τ.ν) τ.neg.toNat (c 0 - τ.j) (-τ.error.toNat) c

lemma two_zpow_sum (s : Finset T) (f : T → ℤ) : (2 : ℝ) ^ ∑ t ∈ s, f t = ∏ t ∈ s, 2 ^ f t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, prod_cons, zpow_add₀ two_ne_zero, ih]

lemma zpow_mem_bot {a : ℝ} (ha : a ∈ (⊥ : Subring ℝ)) {n : ℤ} (hn : 0 ≤ n) : a ^ n ∈ (⊥ : Subring ℝ) := by
  lift n to ℕ using hn; exact pow_mem ha n

/-- Conditions for digits with fields `sum`, `int`, `le`. See `Seed.Round.agree_prod`. -/
structure Digits {s : ℕ} (τ : Fin s → Term) (ys : List ℕ) (F : ℕ) (β D : ℝ) : Prop where
  sum : (F : ℝ) = ∑ i, 2 ^ (τ i).j * (τ i).value ys
  int : ∀ j, ∃ z : ℤ, ∑ i with (τ i).j = j, (τ i).value ys = z
  le : ∑ i, |(τ i).value ys| * β ^ (τ i).error.toNat ≤ D

lemma agree_prod [Fintype ι] {s : ι → ℕ} (τ : ∀ t, Fin (s t) → Term) (ys : ι → List ℕ) (F : ι → ℕ) (cnt : ι → Counter)
    {β D : ℝ} (hβ : 1 ≤ β) (H : ∀ t, Digits (τ t) (ys t) (F t) β D) (c₀ : Counter) (E : ℕ) :
    Agree (if 0 ≤ c₀ + ∑ t, cnt t then D ^ Fintype.card ι / β ^ E else 0)
      (eval (push 0 0 (c₀ 0) E c₀) (∏ t, ∑ i, (τ t i).N (ys t) • mono (tagCount (τ t i) (cnt t))))
      (eval c₀ (∏ t, F t • mono (cnt t))) := by
  simp only [Fintype.prod_sum, map_sum, prod_smul, prod_mono, map_nsmul, eval_mono]
  let J (σ : ∀ t, Fin (s t)) : ℕ := ∑ t, (τ t (σ t)).j
  let ν (σ : ∀ t, Fin (s t)) : ℤ := ∑ t, (τ t (σ t)).ν
  let sg (σ : ∀ t, Fin (s t)) : ℕ := ∑ t, (τ t (σ t)).neg.toNat
  let er (σ : ∀ t, Fin (s t)) : ℕ := ∑ t, (τ t (σ t)).error.toNat
  let N (σ : ∀ t, Fin (s t)) : ℕ := ∏ t, (τ t (σ t)).N (ys t)
  let v (σ : ∀ t, Fin (s t)) : ℝ := ∏ t, (τ t (σ t)).value (ys t)
  generalize hc : c₀ + ∑ t, cnt t = c
  have e1 (σ : ∀ t, Fin (s t)) : push 0 0 (c₀ 0) E c₀ + ∑ t, tagCount (τ t (σ t)) (cnt t) =
      push (-J σ - ν σ) (sg σ) (c 0 - J σ) (E - er σ) c := by
    simp only [tagCount, sum_push, push_add, ← hc]
    congr 1 <;> simp [J, ν, sg, er] <;> ring
  simp only [e1]
  split_ifs with h0
  swap
  · simpa [weight, push_nonneg, h0] using Agree.refl 0
  have h1 : 0 ≤ c 1 := h0 1
  have hv (σ) : v σ = (-1) ^ sg σ * 2 ^ ν σ * N σ := by
    simp only [v, Term.value, prod_mul_distrib, prod_pow_eq_pow_sum, ν, two_zpow_sum, N, Nat.cast_prod, sg]
  let W (σ) : ℝ := (-1) ^ c 1 * 2 ^ (J σ - c 0) * v σ
  have e2 (σ) : N σ • weight (push (-J σ - ν σ) (sg σ) (c 0 - J σ) (E - er σ) c) =
      if J σ ≤ c 0 ∧ J σ + ν σ ≤ c 0 ∧ er σ ≤ E then W σ else 0 := by
    simp only [weight, push_nonneg, h0, true_and, smul_ite, smul_zero]
    refine if_congr (by omega) ?_ rfl
    simp only [push, W, hv]
    rw [show -(c 0 + (-J σ - ν σ)) = J σ - c 0 + ν σ by ring, zpow_add₀ two_ne_zero, zpow_add₀ (by norm_num)]
    simp; ring
  have e3 : (∏ t, F t) • weight c = ∑ σ, W σ := by
    simp only [nsmul_eq_mul, Nat.cast_prod, fun t => (H t).sum, Fintype.prod_sum, sum_mul, weight, h0, ↓reduceIte]
    refine sum_congr rfl fun σ _ => ?_
    simp only [prod_mul_distrib, prod_pow_eq_pow_sum, W, sub_eq_add_neg, zpow_add₀ (two_ne_zero (α := ℝ)), zpow_natCast, J, v]
    ring
  have two : (2 : ℝ) ∈ (⊥ : Subring ℝ) := ofNat_mem _ 2
  have neg : (-1 : ℝ) ∈ (⊥ : Subring ℝ) := neg_mem (one_mem _)
  have i1 : ∑ σ, (if J σ ≤ c 0 then 0 else W σ) ∈ (⊥ : Subring ℝ) := by
    rw [← sum_fiberwise_of_maps_to (g := fun (σ : ∀ t, Fin (s t)) t => (τ t (σ t)).j) fun σ => mem_image_of_mem _]
    refine sum_mem fun j _ => ?_
    rw [sum_congr rfl (g := fun σ => (if (∑ t, j t : ℕ) ≤ c 0 then 0 else (-1) ^ c 1 * 2 ^ ((∑ t, j t : ℕ) - c 0)) * v σ),
      ← mul_sum]
    · refine mul_mem ?_ ?_
      · split; exact zero_mem _; exact mul_mem (zpow_mem_bot neg h1) (zpow_mem_bot two (by omega))
      · have : ∏ t, ∑ i with (τ t i).j = j t, (τ t i).value (ys t) ∈ (⊥ : Subring ℝ) :=
          prod_mem fun t _ => Subring.mem_bot.2 (((H t).int _).imp fun _ => Eq.symm)
        rw [prod_univ_sum] at this
        convert this using 2; ext σ; simp [funext_iff]
    · intro σ hσ; obtain rfl := (mem_filter.1 hσ).2; simp only [ite_mul, zero_mul, W, J]
  have i2 : ∑ σ, (if J σ ≤ c 0 ∧ ¬ J σ + ν σ ≤ c 0 then W σ else 0) ∈ (⊥ : Subring ℝ) := by
    refine sum_mem fun σ _ => ?_
    split
    · rw [show W σ = (-1) ^ c 1 * 2 ^ (J σ - c 0 + ν σ) * (-1) ^ sg σ * N σ by
        simp only [W, hv, zpow_add₀ (two_ne_zero (α := ℝ))]; ring]
      exact mul_mem (mul_mem (mul_mem (zpow_mem_bot neg h1) (zpow_mem_bot two (by omega))) (pow_mem neg _))
        (natCast_mem _ _)
    · exact zero_mem _
  obtain ⟨z, hz⟩ := Subring.mem_bot.1 (add_mem i1 i2)
  refine ⟨-z, ?_⟩
  rw [sum_congr rfl fun σ _ => e2 σ, e3, Int.cast_neg, hz, sub_neg_eq_add, ← sum_sub_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  calc _ ≤ ∑ σ, |v σ| * β ^ er σ / β ^ E := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    _ = (∏ t, ∑ i, |(τ t i).value (ys t)| * β ^ (τ t i).error.toNat) / β ^ E := by
      simp only [Fintype.prod_sum, sum_div, prod_mul_distrib, prod_pow_eq_pow_sum, v, er, abs_prod]
    _ ≤ (∏ t : ι, D) / β ^ E := by gcongr with t; exact (H t).le
    _ = _ := by simp
  have pos : 0 ≤ |v σ| * β ^ er σ / β ^ E := by positivity
  by_cases a : J σ ≤ c 0; swap; simpa [a] using pos
  by_cases b : J σ + ν σ ≤ c 0; swap; simpa [a, b] using pos
  by_cases d : er σ ≤ E; simpa [a, b, d] using pos
  calc _ = 2 ^ (J σ - c 0) * |v σ| := by simp [a, b, d, W]
    _ ≤ |v σ| := mul_le_of_le_one_left (abs_nonneg _) (zpow_le_one_of_nonpos₀ one_le_two (by omega))
    _ ≤ _ := by rw [le_div_iff₀ (by positivity)]; gcongr; omega

lemma agree_multiset {s : T → ℕ} (τ : ∀ t, Fin (s t) → Term) (ys : T → List ℕ) (F : T → ℕ) (cnt : T → Counter)
    {β D : ℝ} (hβ : 1 ≤ β) (H : ∀ t, Digits (τ t) (ys t) (F t) β D) (c : Counter) (E : ℕ) (R : Multiset T) :
    Agree (if 0 ≤ c + (R.map cnt).sum then D ^ R.card / β ^ E else 0)
      (eval (push 0 0 (c 0) E c) (R.map fun t => ∑ i, (τ t i).N (ys t) • mono (tagCount (τ t i) (cnt t))).prod)
      (eval c (R.map fun t => F t • mono (cnt t)).prod) := by
  obtain ⟨n, f, rfl⟩ : ∃ (n : ℕ) (f : Fin n → T), univ.val.map f = R :=
    ⟨_, R.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  simp only [Multiset.map_map, Multiset.card_map]
  exact agree_prod (fun i => τ (f i)) (ys ∘ f) (F ∘ f) (cnt ∘ f) hβ (fun i => H _) c E

lemma agree_frame {S : Box (ℕ × ℕ)} {h w : ℕ} (hS : ∀ y, (S.diagrams (legWords (numLegs h w) y)).Finite)
    {s : S.Tile → ℕ} (τ : ∀ t, Fin (s t) → Term) (ys : S.Tile → List ℕ) (F : S.Tile → ℕ) (cnt : S.Tile → Counter)
    {β D A U : ℕ} (H : ∀ t, Digits (τ t) (ys t) (F t) (2 ^ β) (2 ^ D)) (hA : Fintype.card S.Tile ≤ 2 ^ A) (c : Counter)
    (hU : ∀ R : Multiset S.Tile, 0 ≤ c + (R.map cnt).sum → R.card ≤ U) (E n : ℕ)
    (hn : (D + A + 1) * U + (w * h + 1) * 2 ^ h + n ≤ β * E) (x : ℕ → ℕ) :
    Agree (2⁻¹ ^ n)
      (eval (push 0 0 (c 0) E c) (frameSum S h w x fun t => ∑ i, (τ t i).N (ys t) • mono (tagCount (τ t i) (cnt t))))
      (eval c (frameSum S h w x fun t => F t • mono (cnt t))) := by
  let z : ℝ := (2 ^ (A + 1))⁻¹
  have hz := frameSum_const_le hS x (z := z) (by positivity) (by
    rw [mul_inv_le_iff₀ (by positivity), pow_succ]
    linarith [show (Fintype.card S.Tile : ℝ) ≤ 2 ^ A by exact_mod_cast hA])
  refine Agree.mono (ε := (2 ^ (D + A + 1)) ^ U / (2 ^ β) ^ E * frameSum S h w x fun _ => z) ?_ ?_
  · simp only [frameSum_eq hS, map_sum, mul_sum]
    refine Agree.sum fun y _ => Agree.sum fun R _ => ?_
    generalize ∑ i, R i = R
    refine (agree_multiset τ ys F cnt (one_le_pow₀ one_le_two) H c E R).mono ?_
    rw [Multiset.map_const', Multiset.prod_replicate]
    split_ifs with h0
    · rw [show (2 : ℝ) ^ D = 2 ^ (D + A + 1) * z by simp only [z]; field_simp; ring, mul_pow, mul_div_right_comm]
      gcongr; exacts [one_le_pow₀ one_le_two, hU R h0]
    · positivity
  · grw [hz]
    rw [div_mul_eq_mul_div, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [← pow_mul, ← pow_add, one_mul]
    exact pow_le_pow_right₀ one_le_two hn

end GaussianFoundations.Seed.Round
