-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Division.Stage

open Finset

namespace GaussianFoundations.Seed.Division

lemma step_congr {g N t x : ℕ} {X Y : Finset ℕ} {own own' : ℕ → ℕ → ℕ} {nb nb' : ℕ → ℕ → ℕ → ℕ} (f : ℕ → ℕ)
    (hf : Set.InjOn f X) (hY : ∀ y ∈ X, f y ∈ Y) (ho : ∀ y ∈ X, ∀ u ≤ t + 1, own y u = own' (f y) u)
    (hn : ∀ y ∈ X, ∀ j < 3, ∀ u ≤ t + 1, nb y j u = nb' (f y) j u) (hx : x ∈ X)
    (all : ∀ v ∈ Y, own' v t % N = own' (f x) t % N → ∃ y ∈ X, f y = v) :
    Step g N X own nb t x ↔ Step g N Y own' nb' t (f x) := by
  have hm : mass g N X own nb t (own' (f x) t % N) = mass g N Y own' nb' t (own' (f x) t % N) := by
    refine sum_of_injOn f hf hY (fun v hv h => ite_eq_right fun e => h (all v hv e)) fun y hy => ?_
    rw [ho y hy t t.le_succ, sum_congr rfl fun j hj => by rw [hn y hy j (mem_range.1 hj) t t.le_succ]]
  have hp (B) : pull N X own nb t (own' (f x) t % N) B = pull N Y own' nb' t (own' (f x) t % N) B := by
    refine sum_of_injOn f hf hY (fun v hv h => ite_eq_right fun e => h (all v hv e)) fun y hy => ?_
    rw [ho y hy t t.le_succ, sum_congr rfl fun j hj => by
      rw [hn y hy j (mem_range.1 hj) t t.le_succ, hn y hy j (mem_range.1 hj) _ le_rfl]]
  simp only [Step, Choice, ho x hx t t.le_succ, ho x hx _ le_rfl, hm, hp]

namespace Cubic

variable {Γ : Cubic} {g N t : ℕ} {r r' : ℕ → ℕ → ℕ} {c π : ℕ → ℕ}

variable (Γ g N t r) in
/-- Predicate for ranks used in `Seed.Division.Cubic.Move.steps`, `Seed.Division.Cubic.Steps.unique`. -/
def Steps : Prop := ∀ v ∈ Γ.G, Step g N Γ.G r (fun v j => r (Γ.n v j)) t v

lemma mass_eq (h : ∀ v ∈ Γ.G, r v t % N = c v) (A : ℕ) :
    mass g N Γ.G r (fun v j => r (Γ.n v j)) t A = Γ.colourClassMass g c A := by
  refine sum_congr rfl fun v hv => ?_
  dsimp only
  rw [h v hv, sum_congr rfl fun j hj => by rw [h _ (Γ.mem v hv j (mem_range.1 hj))]]

lemma Steps.unique (h : Γ.Steps g N t r) (h' : Γ.Steps g N t r') (e : ∀ v ∈ Γ.G, r v t % N = r' v t % N) :
    ∀ v ∈ Γ.G, r v t = r' v t ∧ r v (t + 1) % N = r' v (t + 1) % N := by
  have e1 (v) (hv : v ∈ Γ.G) : r v t = r' v t := by
    refine Nat.ext_div_mod (n := N) ?_ (e v hv)
    rw [(h v hv).1, (h' v hv).1, mass_eq e, mass_eq fun _ _ => rfl, e v hv]
  refine fun v hv => ⟨e1 v hv, ?_⟩
  by_contra bad
  obtain ⟨v, hv, top⟩ := exists_max_image (Γ.G.filter fun v => r v (t + 1) % N ≠ r' v (t + 1) % N) (r · t)
    ⟨v, mem_filter.2 ⟨hv, bad⟩⟩
  obtain ⟨hv, bad⟩ := mem_filter.1 hv
  have key (B) (hB : r v t ≤ B) : Choice g N Γ.G r (fun v j => r (Γ.n v j)) t v B ↔
      Choice g N Γ.G r' (fun v j => r' (Γ.n v j)) t v B := by
    obtain rfl | hB := hB.eq_or_lt
    · exact iff_of_true (.inl rfl) (.inl (e1 v hv))
    have (A : ℕ) : pull N Γ.G r (fun v j => r (Γ.n v j)) t A B = pull N Γ.G r' (fun v j => r' (Γ.n v j)) t A B := by
      refine sum_congr rfl fun u hu => if_congr (by rw [e u hu]) (sum_congr rfl fun j hj => if_congr ?_ rfl rfl) rfl
      have hn := Γ.mem u hu j (mem_range.1 hj)
      dsimp only
      rw [← e1 _ hn]
      refine and_congr_right fun eB => ?_
      rw [show r (Γ.n u j) (t + 1) % N = r' (Γ.n u j) (t + 1) % N from
        by_contra fun ne => (top _ (mem_filter.2 ⟨hn, ne⟩)).not_gt (eB ▸ hB)]
    rw [Choice, Choice, this, mass_eq e, mass_eq fun _ _ => rfl, e1 v hv]
  obtain ⟨B, c1, n1, m1⟩ := (h v hv).2
  obtain ⟨B', c2, n2, m2⟩ := (h' v hv).2
  have l1 := m2 B ((key B (m1 _ (.inl rfl))).1 c1)
  have l2 := m1 B' ((key B' (m2 _ (.inl (e1 v hv)))).2 c2)
  exact bad (by rw [n1, n2, le_antisymm l1 l2])

lemma Move.steps (h : Γ.Move g N c π) (hN : ∀ A ∈ Γ.G.image c, A < N) (h0 : ∀ v, r v t = Γ.rk g N c (c v))
    (h1 : ∀ v ∈ Γ.G, r v (t + 1) % N = π (c v)) : Γ.Steps g N t r := by
  have nm (v) (hv : v ∈ Γ.G) : r v t % N = c v := by rw [h0, rk_mod (hN _ (mem_image_of_mem c hv))]
  have hp (A B) (hB : B ∈ Γ.G.image c) :
      pull N Γ.G r (fun v j => r (Γ.n v j)) t A (Γ.rk g N c B) = if π B = B then Γ.link c A B else 0 := by
    simp only [pull, link, ite_sum_zero]
    refine sum_congr rfl fun v hv => sum_congr rfl fun j hj => ?_
    have hn := Γ.mem v hv j (mem_range.1 hj)
    have := rk_inj (Γ := Γ) (g := g) (c := c) (hN _ (mem_image_of_mem c hn)) (hN B hB)
    rw [nm v hv]; simp only [h0, h1 _ hn, rk_mod (hN B hB)]; clear * - this; grind
  intro v hv
  have hA := mem_image_of_mem c hv
  have hB := h.mem _ hA
  simp only [Step, Choice, mass_eq nm, nm v hv]
  refine ⟨?_, Γ.rk g N c (π (c v)), ?_, by rw [h1 v hv, rk_mod (hN _ hB)], ?_⟩
  · rw [h0, rk, add_comm, Nat.add_mul_div_right _ _ (hN _ hA).pos, Nat.div_eq_of_lt (hN _ hA), zero_add]
  · rw [hp _ _ hB, ite_eq_left (h.idem _ hA), h0]
    exact (eq_or_ne (π (c v)) (c v)).imp (congrArg _) (h.leans _ hA)
  · rintro B (rfl | l)
    · exact h0 v ▸ h.le _ hA
    have pos := Nat.pos_of_mul_pos_left ((Γ.colourClassMass_pos g c hA).trans_le l)
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Γ.G, r u t = B := by
      by_contra no
      refine pos.ne' (sum_eq_zero fun u hu => ite_eq_right_iff.2 fun _ => sum_eq_zero fun j hj => ite_eq_right fun e => ?_)
      exact no ⟨_, Γ.mem u hu j (mem_range.1 hj), e.1⟩
    have hC := mem_image_of_mem c hu
    rw [h0, hp _ _ hC] at pos l
    split_ifs at pos l with e
    · exact h0 u ▸ h.best _ hA _ hC e l
    · omega

variable (Γ) (p : Par)

/-- Conditions for ranks with fields `first`, `steps`, `last`. See `Seed.Division.Cubic.IsTrue.toSolves`. -/
structure Solves (r : ℕ → ℕ → ℕ) : Prop where
  first : ∀ v ∈ Γ.G, r v 0 % 2 ^ p.a = v
  steps : ∀ t < p.s, Γ.Steps (2 ^ p.k) (2 ^ p.a) t r
  last : ∀ v ∈ Γ.G, r v p.s < 2 ^ p.a

/-- Structure for ranks with fields including `lt`, `inside`, `conn`, `card_le`. See `Seed.Division.Cubic.exists_true`. -/
structure IsTrue (γ : ℕ) (r : ℕ → ℕ → ℕ) : Prop extends Γ.Solves p r where
  lt : ∀ v ∈ Γ.G, ∀ t, r v t < 2 ^ p.d
  inside : ∀ v ∈ Γ.G, ∀ t ≤ p.s, r v t % 2 ^ p.a ∈ Γ.G ∧ r (r v t % 2 ^ p.a) p.s = r v p.s
  conn : Γ.Conn (r · p.s)
  card_le : ∀ A, #{v ∈ Γ.G | r v p.s = A} ≤ p.Q
  cut_le : 2 ^ p.k * Γ.cut (r · p.s) ≤ 2 * Γ.G.card + γ * p.Q

variable {Γ p}

theorem Solves.unique (h : Γ.Solves p r) (h' : Γ.Solves p r') : ∀ v ∈ Γ.G, ∀ t ≤ p.s, r v t = r' v t := by
  have key (t) (ht : t ≤ p.s) : ∀ v ∈ Γ.G, r v t % 2 ^ p.a = r' v t % 2 ^ p.a := by
    induction t with
    | zero => exact fun v hv => by rw [h.first v hv, h'.first v hv]
    | succ t ih => exact fun v hv => ((h.steps t ht).unique (h'.steps t ht) (ih (by omega)) v hv).2
  intro v hv t ht
  obtain rfl | lt := ht.eq_or_lt
  · simpa only [Nat.mod_eq_of_lt (h.last v hv), Nat.mod_eq_of_lt (h'.last v hv)] using key _ ht v hv
  · exact ((h.steps t lt).unique (h'.steps t lt) (key t ht) v hv).1

theorem exists_true {γ : ℕ} (hG : ∀ v ∈ Γ.G, v < 2 ^ p.a) (hs : ∀ c, Γ.Conn c → Γ.Sparse c γ) : ∃ r, Γ.IsTrue p γ r := by
  have hN {c} (hc : Γ.Conn c) : ∀ A ∈ Γ.G.image c, A < 2 ^ p.a := forall_mem_image.2 fun v hv => hG _ (hc.mem v hv)
  choose! π hπ using fun c (hc : Γ.Conn c) => exists_move (g := 2 ^ p.k) (hN hc)
  obtain ⟨c, c0, cs⟩ : ∃ c : ℕ → ℕ → ℕ, c 0 = id ∧ ∀ t, c (t + 1) = π (c t) ∘ c t :=
    ⟨fun t => Nat.rec id (fun _ c => π c ∘ c) t, rfl, fun _ => rfl⟩
  have conn (t) : Γ.Conn (c t) := by
    induction t with
    | zero => rw [c0]; exact ⟨fun _ h => h, fun _ _ => rfl, fun _ _ _ _ => .rfl⟩
    | succ t ih => exact cs t ▸ (hπ _ ih).conn ih
  have three (P : ℕ → Prop) [DecidablePred P] : ∑ j ∈ range 3, (if P j then 0 else 1) ≤ 3 :=
    sum_le_card_nsmul (range 3) _ 1 fun _ _ => by split_ifs <;> simp
  have grow (t A) : Γ.colourClassMass (2 ^ p.k) (c t) A ≤ 2 ^ (p.k + 2 + 4 * t) := by
    induction t with
    | zero =>
      simp only [c0, colourClassMass, id, sum_ite_eq']
      split_ifs
      · rw [mul_zero, add_zero, pow_add]; nlinarith [three (Γ.n A · = A), Nat.two_pow_pos p.k]
      · exact Nat.zero_le _
    | succ t ih =>
      have := (hπ _ (conn t)).colourClassMass_comp_le A
      rw [cs, mul_add, ← add_assoc, pow_add]; omega
  have hQ (t) (ht : t ≤ p.s) (A) : Γ.colourClassMass (2 ^ p.k) (c t) A ≤ p.Q :=
    (grow t A).trans (Nat.pow_le_pow_right two_pos (by rw [Par.s] at ht; omega))
  have shrink (t) (ht : t ≤ p.s) : 24 ^ t * (2 ^ p.k * Γ.cut (c t)) ≤
      23 ^ t * 2 ^ (p.k + 2) * Γ.G.card + 24 ^ t * (Γ.G.card + γ * p.Q) := by
    induction t with
    | zero =>
      have : Γ.cut (c 0) ≤ Γ.G.card * 3 := sum_le_card_nsmul _ _ 3 fun v _ => three _
      refine le_add_right ?_
      rw [pow_add]; nlinarith [Nat.two_pow_pos p.k]
    | succ t ih =>
      have := Nat.mul_le_mul_left (24 ^ t) ((hπ _ (conn t)).cut_le (hN (conn t)) (hs _ (conn t)) (hQ t (by omega)))
      rw [cs, pow_succ 24, pow_succ 23]; linarith [ih (by omega)]
  have lt (t v) (hv : v ∈ Γ.G) : c t v < 2 ^ p.a := hG _ ((conn t).mem v hv)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ → ℕ, ∀ v t, r v t = if t < p.s then Γ.rk (2 ^ p.k) (2 ^ p.a) (c t) (c t v) else c t v :=
    ⟨_, fun _ _ => rfl⟩
  have nm (t v) (hv : v ∈ Γ.G) : r v t % 2 ^ p.a = c t v := by
    rw [hr]; split_ifs
    exacts [rk_mod (lt t v hv), Nat.mod_eq_of_lt (lt t v hv)]
  have rs (v) : r v p.s = c p.s v := by simp [hr]
  refine ⟨r, ⟨fun v hv => by rw [nm _ v hv, c0, id], fun t ht => ?_, fun v hv => rs v ▸ lt _ v hv⟩, fun v hv t => ?_,
    fun v hv t ht => ?_, by simpa only [rs] using conn p.s, fun A => ?_, ?_⟩
  · exact (hπ _ (conn t)).steps (hN (conn t)) (fun v => by rw [hr, ite_eq_left ht]) fun v hv => by rw [nm _ v hv, cs]; rfl
  · have : 2 ^ p.d = 2 ^ p.a * p.Q * 2 := by rw [Par.d, Par.Q, pow_succ, pow_add]
    have pos : 0 < p.Q := Nat.two_pow_pos _
    rw [hr, this, rk]; split_ifs with ht
    · nlinarith [hQ t ht.le (c t v), lt t v hv]
    · nlinarith [lt t v hv]
  · rw [nm t v hv, rs, rs]
    refine ⟨(conn t).mem v hv, ?_⟩
    generalize p.s = s at ht
    induction s, ht using Nat.le_induction with
    | base => exact (conn t).idem v hv
    | succ s _ ih => simp only [cs, Function.comp, ih]
  · simpa only [rs] using (Γ.card_le_colourClassMass _ _ A).trans (hQ _ le_rfl A)
  · have : 23 ^ p.s * 2 ^ (p.k + 2) ≤ 24 ^ p.s := by
      rw [Par.s, pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) _
    simp only [rs]
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by norm_num : 0 < 24) p.s)
    linarith [shrink _ le_rfl, Nat.mul_le_mul_right Γ.G.card this]

end Cubic

end GaussianFoundations.Seed.Division
