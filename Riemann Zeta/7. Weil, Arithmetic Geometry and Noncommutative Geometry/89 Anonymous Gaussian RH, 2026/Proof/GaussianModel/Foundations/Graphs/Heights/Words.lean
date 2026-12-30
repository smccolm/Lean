-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.WordSheaves
import GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations.Heights
open Finset Lin.Sub Sheaf Places
variable {L : Lin} [World L] [Sheaves L] {m k : ℕ} {U : ℕ → Set Site}

/-- Construction for words used in `Heights.mem_pairs`, `Heights.swap_mem_pairs`. -/
def pairs (m k : ℕ) : Finset (Finset ℕ × Finset ℕ) := {p ∈ (range m).powerset ×ˢ (range m).powerset | Disjoint p.1 p.2 ∧ k ≤ #p.1 + #p.2}

theorem mem_pairs {p} : p ∈ pairs m k ↔ p.1 ⊆ range m ∧ p.2 ⊆ range m ∧ Disjoint p.1 p.2 ∧ k ≤ #p.1 + #p.2 := by
  simp [pairs, and_assoc]

theorem swap_mem_pairs {p} (h : p ∈ pairs m k) : p.swap ∈ pairs m k := by
  obtain ⟨a, b, c, d⟩ := mem_pairs.1 h
  exact mem_pairs.2 ⟨b, a, c.symm, d.trans (add_comm ..).le⟩

theorem sup_pairs_swap {α : Type*} [SemilatticeSup α] [OrderBot α] (f : Finset ℕ → Finset ℕ → α) :
    ((pairs m k).sup fun p => f p.1 p.2) = (pairs m k).sup fun p => f p.2 p.1 := by
  apply le_antisymm <;> exact Finset.sup_le fun p h => le_sup_of_le (swap_mem_pairs h) le_rfl

theorem subset_mem_pairs {p S d} (h : p ∈ pairs m (k + d)) (l : S ⊆ p.1) (c : #(p.1 \ S) ≤ d) : (S, p.2) ∈ pairs m k := by
  obtain ⟨a, b, e, _⟩ := mem_pairs.1 h
  exact mem_pairs.2 ⟨l.trans a, b, e.mono_left l, by have := card_sdiff_add_card_eq_card l; dsimp only; omega⟩

theorem words_eq_sup {B Y : ℕ → L.Sub Unit} (hU : Pairwise fun i j => Disjoint (U i) (U j)) (oB : ∀ i, On (U i) (B i))
    (oY : ∀ i, On (U i) (Y i)) (hB : ∀ i, Bdl (B i)) (hY : ∀ i, Bdl (Y i)) (m k) :
    words (fun i => sheaf (B i) ⊔ sheaf (Y i)) m k = (pairs m k).sup fun p => sheaf (p.1.inf B ⊓ p.2.inf Y) := by
  have E (S S' : Finset ℕ) : sheaf (S.inf B ⊓ S'.inf Y) = (S.inf fun i => sheaf (B i)) ⊓ S'.inf fun i => sheaf (Y i) := by
    rw [sheaf_inf (by in_class) (by in_class), sheaf_finsetInf fun i _ => hB i, sheaf_finsetInf fun i _ => hY i]
  simp only [E]
  have Z m : ⊤ = (pairs m 0).sup fun p => (p.1.inf fun i => sheaf (B i)) ⊓ p.2.inf fun i => sheaf (Y i) :=
    (top_le_iff.1 (le_sup_of_le (b := (∅, ∅)) (by simp [mem_pairs]) (by simp))).symm
  induction m generalizing k with
  | zero =>
    obtain _ | k := k
    · exact Z 0
    · simp +contextual [words, eq_comm (a := (⊥ : L.Sheaf Unit)), mem_pairs]
  | succ m ih =>
    obtain _ | k := k
    · exact Z _
    have A {X : L.Sub Unit} (h : On (U m) X) : Sheaf.Apart (words (fun i => sheaf (B i) ⊔ sheaf (Y i)) m k) (sheaf X) :=
      apart_words (fun i l => Lies.apart ((Lies _).sup (lies_sheaf (oB i)) (lies_sheaf (oY i))) (lies_sheaf h) (hU l.ne)) k
    have A' {X : L.Sub Unit} (h : On (U m) X) p (hp : p ∈ pairs m k) :
        Sheaf.Apart ((p.1.inf fun i => sheaf (B i)) ⊓ p.2.inf fun i => sheaf (Y i)) (sheaf X) := by
      obtain ⟨a, b, -⟩ := mem_pairs.1 hp
      exact (Lies.apart_compl (lies_sheaf h) ((Lies _).inf
        ((Lies _).finsetInf fun i l => lies_sheaf (On.compl (oB i) (hU (mem_range.1 (a l)).ne')))
        ((Lies _).finsetInf fun i l => lies_sheaf (On.compl (oY i) (hU (mem_range.1 (b l)).ne'))))).symm
    rw [words, (A (oB m)).mul_sup (A (oY m)), ih, ih, Sheaf.mul_def, Sheaf.mul_def, finsetSup_smul (A' (oB m)), finsetSup_smul (A' (oY m))]
    refine le_antisymm (_root_.sup_le ?_ (_root_.sup_le ?_ ?_)) ?_ <;> refine Finset.sup_le fun ⟨S, S'⟩ hp => ?_ <;>
      obtain ⟨a, b, c, d⟩ := mem_pairs.1 hp <;> simp only [disjoint_left, subset_iff, mem_range] at a b c d
    · exact le_sup_of_le (b := (S, S')) (by simp only [mem_pairs, disjoint_left, subset_iff]; grind) le_rfl
    · refine le_sup_of_le (b := (insert m S, S')) (by simp only [mem_pairs, disjoint_left, subset_iff]; grind) ((mul_le_inf ..).trans ?_)
      simp only [inf_insert]; order
    · refine le_sup_of_le (b := (S, insert m S')) (by simp only [mem_pairs, disjoint_left, subset_iff]; grind) ((mul_le_inf ..).trans ?_)
      simp only [inf_insert]; order
    by_cases h : m ∈ S
    · have q : (S.erase m, S') ∈ pairs m k := by simp only [mem_pairs, disjoint_left, subset_iff]; grind
      refine le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le q ?_))
      rw [smul_sheaf (A' (oB m) _ q), pow_unit]
      exact _root_.le_inf (inf_le_of_left_le (inf_le h)) (inf_le_inf_right _ (inf_mono (erase_subset ..)))
    by_cases h' : m ∈ S'
    · have q : (S, S'.erase m) ∈ pairs m k := by simp only [mem_pairs, disjoint_left, subset_iff]; grind
      refine le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le q ?_))
      rw [smul_sheaf (A' (oY m) _ q), pow_unit]
      exact _root_.le_inf (inf_le_of_right_le (inf_le h')) (inf_le_inf_left _ (inf_mono (erase_subset ..)))
    · exact le_sup_of_le_left (le_sup_of_le (b := (S, S')) (by simp only [mem_pairs, disjoint_left, subset_iff]; grind) le_rfl)

end GaussianFoundations.Heights
