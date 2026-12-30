-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Volumes.ConvexDuality

namespace GaussianFoundations.Cube
variable {M : Type*} [AddCommMonoid M]

theorem exists_mean (h : M → ℝ) (h0 : ∀ a z, h z ≤ h (a + z)) (hb : ∀ a, ∃ t, ∀ z, h (a + z) ≤ h z + t) :
    ∃ H : M →+ ℝ, ∀ a b t, (∀ z, h (a + z) ≤ h (b + z) + t) → H a ≤ H b + t := by
  let Rl (a b : M) (t : ℝ) := ∀ z, h (a + z) ≤ h (b + z) + t
  have add {a b t a' b' t'} (r : Rl a b t) (r' : Rl a' b' t') : Rl (a + a') (b + b') (t + t') := fun z => by
    have := r (a' + z); have := r' (b + z); grind
  have smul {a b t} (r : Rl a b t) (n : ℕ) : Rl (n • a) (n • b) (n * t) := by
    induction n with
    | zero => simp [Rl]
    | succ n ih => simpa [succ_nsmul, add_mul] using add ih r
  let S (a : M) := {t : ℝ | ∃ n : ℕ, 0 < n ∧ Rl (n • a) 0 (n * t)}
  have le {a t} (m : t ∈ S a) : sInf (S a) ≤ t := csInf_le ⟨0, fun t ⟨n, hn, r⟩ =>
    nonneg_of_mul_nonneg_right (by simpa using (h0 _ 0).trans (r 0)) (Nat.cast_pos.2 hn)⟩ m
  have ge {a x} (m : ∀ t ∈ S a, x ≤ t) : x ≤ sInf (S a) :=
    le_csInf ((hb a).imp fun t r => ⟨1, one_pos, by simpa [Rl]⟩) m
  have rule {a b t} (r : Rl a b t) : sInf (S a) ≤ sInf (S b) + t :=
    sub_le_iff_le_add.1 <| ge fun s ⟨n, hn, r'⟩ => sub_le_iff_le_add.2 <|
      le ⟨n, hn, fun z => by linarith [smul r n z, r' z]⟩
  obtain ⟨H, -, hH⟩ := CubeVolumes.exists_additive (fun a => sInf (S a)) (fun a b =>
    sub_le_iff_le_add.1 <| ge fun s ⟨n, hn, r⟩ => sub_le_comm.1 <| ge fun t ⟨m, hm, r'⟩ => sub_le_iff_le_add'.2 <|
      le ⟨m * n, by positivity, by convert add (smul r m) (smul r' n) using 1 <;> push_cast <;> first | module | ring⟩)
    (fun n a => by
      obtain rfl | pos := n.eq_zero_or_pos
      · simpa using (le (a := 0) (t := 0) ⟨1, by simp [Rl]⟩).antisymm (ge fun t ⟨n, hn, r⟩ => by simpa [hn] using r 0)
      have pos' : (0 : ℝ) < n := by simpa
      refine le_antisymm ((div_le_iff₀' pos').1 <| ge fun t ⟨m, hm, r⟩ => (div_le_iff₀' pos').2 <| le ⟨m, hm, ?_⟩)
        (ge fun t ⟨m, hm, r⟩ => (le_div_iff₀' pos').1 <| le ⟨m * n, by positivity, ?_⟩)
      · simpa [smul_comm m, mul_left_comm] using smul r n
      · simpa [mul_smul, mul_assoc, mul_div_cancel₀ _ pos'.ne'] using r)
    (fun a z => by simpa using rule (a := z) (b := a + z) (t := 0) fun y => by simpa [add_assoc] using h0 a _) 0
  exact ⟨H, fun a b t r => hH a b t fun z => rule fun y => by simpa [add_assoc] using r (z + y)⟩

theorem exists_height (Bd : M → ℝ → Prop) (S : Set M) (add : ∀ c ∈ S, ∀ c' ∈ S, c + c' ∈ S)
    (nonneg : ∀ x t, Bd x t → 0 ≤ t) (mono : ∀ a z t, Bd (a + z) t → Bd z t) (const : ∀ c ∈ S, Bd c 0)
    (dom : ∀ a, ∃ c ∈ S, ∃ t, ∀ z s, Bd (c + z) s → Bd (a + z) (s + t)) :
    ∃ H : M →+ ℝ, (∀ a, 0 ≤ H a) ∧ (∀ c ∈ S, H c = 0) ∧
      ∀ a b t, (∀ z s, Bd (b + z) s → Bd (a + z) (s + t)) → H a ≤ H b + t := by
  let T (x : M) := {t | ∀ c ∈ S, Bd (x + c) t}
  have rule {a b t} (r : ∀ s ∈ T b, s + t ∈ T a) : sInf (T a) ≤ sInf (T b) + t := by
    obtain ⟨c, hc, s, hs⟩ := dom b
    exact sub_le_iff_le_add.1 <| le_csInf ⟨_, fun c' hc' => hs _ _ (const _ (add _ hc _ hc'))⟩ fun s m =>
      sub_le_iff_le_add.2 <| csInf_le ⟨0, fun t ht => nonneg _ _ (ht c hc)⟩ (r s m)
  have rule' {a b t} (r : ∀ z s, Bd (b + z) s → Bd (a + z) (s + t)) z : sInf (T (a + z)) ≤ sInf (T (b + z)) + t :=
    rule fun s m c hc => add_assoc a z c ▸ r _ _ (add_assoc b z c ▸ m c hc)
  have h0 a z : sInf (T z) ≤ sInf (T (a + z)) + 0 := rule fun s m c hc => mono a _ _ (by simpa [add_assoc] using m c hc)
  have h1 c (hc : c ∈ S) z : sInf (T (c + z)) ≤ sInf (T z) + 0 :=
    rule fun s m c' hc' => by convert m _ (add _ hc _ hc') using 1 <;> abel
  obtain ⟨H, hH⟩ := exists_mean (fun x => sInf (T x)) (by simpa using h0) fun a => by
    obtain ⟨c, hc, t, r⟩ := dom a
    exact ⟨t, fun z => by linarith [rule' r z, h1 c hc z]⟩
  have pos a : 0 ≤ H a := by simpa using hH 0 a 0 (by simpa using h0 a)
  exact ⟨H, pos, fun c hc => le_antisymm (by simpa using hH c 0 0 (by simpa using h1 c hc)) (pos c),
    fun a b t r => hH a b t (rule' r)⟩

end GaussianFoundations.Cube
