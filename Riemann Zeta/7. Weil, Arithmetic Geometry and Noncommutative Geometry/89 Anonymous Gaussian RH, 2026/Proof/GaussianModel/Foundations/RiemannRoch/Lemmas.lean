-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Regular
import GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Lin.Sub Filter Topology Equiv
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {Q Q' : L.Sub Unit} {S : Set Site}

/-- Local notation for `((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)`. -/
scoped notation "𝓤ₙ" => ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

theorem excess_comap_eq (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : exc X (Y.comap f) = exc (X.map f) Y := by
  rw [excess_eq_rank_sub_rank_inf₂, exc]; linarith [rk_fibre f X Y]

theorem excess_inf_self (X Y : L.Sub ι) : exc X (X ⊓ Y) = exc X Y := by simp [excess_eq_rank_sub_rank_inf₂]
theorem excess_inf_of_le₃ {Z : L.Sub ι} (l : X ≤ Z) : exc X (Y ⊓ Z) = exc X Y := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order

theorem sup_pow_inf (i : Indep X Q) (i' : Indep X Q') : X ⊔ (Q ⊓ Q').pow ι = (X ⊔ Q.pow ι) ⊓ (X ⊔ Q'.pow ι) := by
  refine eq_of_le_of_rk_le (by rw [pow_inf]; order) ?_
  have := rk_sup_add_inf (X ⊔ Q.pow ι) (X ⊔ Q'.pow ι)
  rw [← sup_sup_distrib_left, ← pow_sup, rk_sup_pow i, rk_sup_pow i', rk_sup_pow (i.sup_right i')] at this
  rw [rk_sup_pow (i.inf_right i')]
  linarith [congrArg ((Nat.card ι - rk X) * ·) (rk_sup_add_inf Q Q')]

theorem sup_pow_finsetInf {d : Finset ℕ} {Q : ℕ → L.Sub Unit} (i : ∀ j, Indep X (Q j)) : X ⊔ (d.inf Q).pow ι = d.inf fun j => X ⊔ (Q j).pow ι := by
  induction d using Finset.cons_induction with
  | empty => simp
  | cons j d _ h => rw [Finset.inf_cons, Finset.inf_cons, sup_pow_inf (i j) (Indep.symm ((Apart X).finsetInf fun j _ => (i j).symm)), h]

theorem finsetInf_sup_pow {d : Finset ℕ} {X : ℕ → L.Sub ι} (i : ∀ j, Indep (X j) Q) : d.inf X ⊔ Q.pow ι = d.inf fun j => X j ⊔ Q.pow ι := by
  induction d using Finset.cons_induction with
  | empty => simp
  | cons j d _ h => rw [Finset.inf_cons, Finset.inf_cons, inf_sup_pow (i j) ((Apart Q).finsetInf fun j _ => i j), h]

/-- `s.Nonempty ∧ DirectedOn (· ≤ ·) s`, as used in `RiemannRochFamily.Rising.le`, `RiemannRochFamily.Rising.spec`. -/
def Rising (s : Set (L.Sub ι)) : Prop := s.Nonempty ∧ DirectedOn (· ≤ ·) s

/-- Construction for lemmas used in `RiemannRochFamily.Rising.lub_le`, `RiemannRochFamily.Rising.le`. -/
def lub (s : Set (L.Sub ι)) : L.Sub ι := Classical.epsilon fun X => X ∈ closure s ∧ ∀ Y ∈ s, Y ≤ X

namespace Rising
variable {s : Set (L.Sub ι)} (h : Rising s)
include h

theorem spec : lub s ∈ closure s ∧ ∀ Y ∈ s, Y ≤ lub s := by
  refine Classical.epsilon_spec (p := fun X => X ∈ closure s ∧ ∀ Y ∈ s, Y ≤ X) ?_
  have b : BddAbove (rk '' s) := ⟨_, Set.forall_mem_image.2 fun X _ => rk_le_card X⟩
  obtain ⟨r, mono, t, m⟩ := exists_seq_tendsto_sSup (h.1.image rk) b
  choose X m e using m
  have key Y (hY : Y ∈ s) n : exc Y (X n) ≤ sSup (rk '' s) - r n := by
    obtain ⟨Z, z, l, l'⟩ := h.2 Y hY _ (m n)
    rw [exc, e]; linarith [rk_mono (sup_le l l'), le_csSup b ⟨Z, z, rfl⟩]
  have t := t.const_sub (sSup (rk '' s))
  rw [sub_self] at t
  obtain ⟨Z, z⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := X) _
    (fun n k l => add_le_add ((key _ (m n) k).trans (sub_le_sub_left (mono l) _)) (key _ (m k) n)) (by simpa using t.add t)
  exact ⟨Z, mem_closure_of_tendsto z (.of_forall m), fun Y hY => excess_eq_zero₂.1 <| le_antisymm
    (le_of_tendsto_of_tendsto' (((continuous_excess₃ continuous_const continuous_id).tendsto Z).comp z) t (key Y hY)) (by simp)⟩

theorem le (m : Y ∈ s) : Y ≤ lub s := h.spec.2 Y m
theorem induction {p : L.Sub ι → Prop} (c : IsClosed {X | p X}) (m : ∀ X ∈ s, p X) : p (lub s) := c.closure_subset_iff.2 m h.spec.1
theorem lub_le (m : ∀ X ∈ s, X ≤ Y) : lub s ≤ Y := h.induction isClosed_Iic m

end Rising

theorem diag {T : ℕ → Type} {q : ∀ n, T n → Prop} {p : ℕ → ∀ n, T n → Prop} (x₀ : ∀ n, ∃ x, q n x) (h : ∀ k, ∀ᶠ n in 𝓤ₙ, ∃ x, q n x ∧ p k n x) :
    ∃ (x : ∀ n, T n) (k : ℕ → ℕ), (∀ n, q n (x n)) ∧ Tendsto k 𝓤ₙ atTop ∧ ∀ᶠ n in 𝓤ₙ, p (k n) n (x n) := by
  obtain ⟨k, t, e⟩ := exists_slow h
  have : ∀ n, ∃ x, q n x ∧ ((∃ x, q n x ∧ p (k n) n x) → p (k n) n x) := fun n => by have := x₀ n; grind
  choose x a b using this
  exact ⟨x, k, a, t, e.mono fun n h => b n (h _ le_rfl)⟩

theorem exists_worst (f : ℕ → ℕ → ℝ) (d : ℕ → Finset ℕ) : ∃ i : ℕ → ℕ, ∀ n, ∑ j ∈ d n, f n j ≤ (d n).card * f n (i n) := by
  refine Classical.skolem (p := fun n i => ∑ j ∈ d n, f n j ≤ (d n).card * f n i).1 fun n => ?_
  obtain e | e := (d n).eq_empty_or_nonempty
  · simp [e]
  obtain ⟨i, -, h⟩ := (d n).exists_max_image (f n) e
  exact ⟨i, by simpa using Finset.sum_le_card_nsmul _ _ _ h⟩

theorem regular_off {I : Type*} {C : Constants L} {A : I → L.Sub Unit} (s : S.Countable) (P : Class L) (closed : P.Closed) (steps : P.HasSteps)
    (copy : ∀ {ι : Type} [Finite ι] (g : Perm Site) (X : L.Sub ι), (∀ s ∈ S, g s = s) → P X → P (perm g X))
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → On Sᶜ X → P X) (gen : ∀ i, ∃ g, On Sᶜ (perm g (A i)) ∧ P (perm g (A i)))
    (h : C.regular A X) (o : On Sᶜ X) : P X := by
  have key {ι : Type} [Finite ι] {X : L.Sub ι} g (o : On Sᶜ (perm g X)) (p : P (perm g X)) g' (o' : On Sᶜ (perm g' X)) : P (perm g' X) := by
    have e : perm g' X = perm (g' * g⁻¹) (perm g X) := by simp [perm_mul]
    rw [e] at o' ⊢
    obtain ⟨T, l, t, o⟩ := On.exists_countable (On.inter o (on_perm.1 o'))
    obtain ⟨k, a, b⟩ := Site.exists_glue₂ s t 1 (g' * g⁻¹) (Set.disjoint_right.2 fun _ m => (l m).1)
      (Set.disjoint_right.2 (by rintro _ ⟨x, m, rfl⟩; simpa using (l m).2))
    exact On.congr o b ▸ copy k _ a p
  have two {ι κ : Type} [Finite ι] [Finite κ] (X : L.Sub ι) (Y : L.Sub κ) : ∃ g, On Sᶜ (perm g X) ∧ On Sᶜ (perm g Y) :=
    (exists_on_compl s (X.prod Y)).imp fun g h => ⟨by simpa using Class.map _ (f := .fst) h, by simpa using Class.map _ (f := .snd) h⟩
  let Q : Class L :=
    { Mem X := ∀ g, On Sᶜ (perm g X) → P (perm g X)
      top := by simp
      inf {_ _ X Y} h h' := by
        obtain ⟨g, o, o'⟩ := two X Y
        apply key g <;> rw [Hom.map_inf]
        exacts [Class.inf _ o o', P.inf (h g o) (h' g o')]
      map {_ _ _ _ f X} h := by
        obtain ⟨g, o⟩ := exists_on_compl s X
        apply key g <;> rw [Hom.map_map]
        exacts [Class.map _ o, P.map (h g o)]
      comap {_ _ _ _ f X} h := by
        obtain ⟨g, o⟩ := exists_on_compl s X
        apply key g <;> rw [Hom.map_comap]
        exacts [Class.comap _ o, P.comap (h g o)] }
  suffices C.regular A ≤ Q by simpa using this h 1 (by simpa using o)
  refine C.regular_le (fun ι _ => IsSeqClosed.isClosed fun X Y m t => ?_) (fun ι _ X Y q h h' a => ?_)
    (fun ι _ X h g => const _ (C.perm g h)) fun g i g' => ?_
  · obtain ⟨T, c, o⟩ := exists_on_family X
    obtain ⟨g, d⟩ := Site.exists_disjoint c s
    have o n := On.compl (On.image (o n) g) d
    have t := ((perm g).continuous.tendsto _).comp t
    exact key g (On.of_tendsto t (.of_forall o)) (closed.of_tendsto t (.of_forall fun n => m n g (o n)))
  · obtain ⟨g, o, o'⟩ := two X Y
    apply key g <;> rw [← step_perm g q]
    exacts [on_step (q.perm g) o o' a, steps (q.perm g) (h g o) (h' g o') a]
  · obtain ⟨k, o, p⟩ := gen i
    rw [← perm_mul]; exact key k o p _

end GaussianFoundations.RiemannRochFamily
