-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.UniversalSystem.System

open Finset

noncomputable section

namespace GaussianFoundations.Seed.Universal

/-- Structure for runs with fields `pos`, `e`, `range`. See `Seed.Universal.Uses.spec`. -/
structure Uses (h : ℕ) (x : ℕ → ℕ) (A : Type) where
  pos : 1 ≤ h
  /-- Field of `Uses` used by `Seed.Universal.Uses.spec`, `Seed.Universal.Uses.sum_run'`. -/
  e : A ↪ ℕ × ℕ
  range : ∀ p, (∃ t, e t = p) ↔ p.1 ∈ table h x ∧ p.2 < 2 ^ h ∧ field h p.1 0 0 = 1

namespace Uses

variable {h : ℕ} {x : ℕ → ℕ} {A M : Type} [AddCommMonoid M] (U : Uses h x A) (X : Finset A)

/-- `X.map U.e ∪ (table h x).image (·, 2 ^ h)`, as used in `Seed.Universal.Uses.ends_le`, `Seed.Universal.Uses.ends_spec`. -/
def ends : Finset (ℕ × ℕ) := X.map U.e ∪ (table h x).image (·, 2 ^ h)

/-- Construction for runs used in `Seed.Universal.Uses.sum_run`, `Seed.Universal.Uses.run_mem`. -/
def run : Finset ℕ := (U.ends X).image fun p => item h p.1 (prev (U.ends X) p.1 p.2) p.2

/-- Predicate for runs used in `Seed.Universal.Uses.run_mem`, `Seed.Universal.Uses.value_eq`. -/
def Fit : Prop := ∀ f, ∑ i ∈ Finset.range (2 ^ h), flux f (nodePorts h (input h x i)) +
  ∑ t ∈ X, flux f (tilePorts h (U.e t).1 (U.e t).2) = 0

lemma spec (t) : (U.e t).1 ∈ table h x ∧ (U.e t).2 < 2 ^ h ∧ field h (U.e t).1 0 0 = 1 := (U.range _).1 ⟨t, rfl⟩

variable {U X} in
lemma ends_spec {p} (hp : p ∈ U.ends X) : p.1 ∈ table h x ∧ (p.2 = 2 ^ h ∨ p.2 < 2 ^ h ∧ field h p.1 0 0 = 1) := by
  simp only [ends, mem_union, mem_map, mem_image] at hp
  obtain ⟨t, -, rfl⟩ | ⟨u, hu, rfl⟩ := hp
  exacts [(U.spec t).imp_right .inr, ⟨hu, .inl rfl⟩]

variable {U X} in
lemma ends_le {p} (hp : p ∈ U.ends X) : p.2 ≤ 2 ^ h := by have := (ends_spec hp).2; omega

lemma image_run : (U.run X).image (fun a => (rowOf h a, nodeOf h a)) = U.ends X := by
  rw [run, image_image, image_congr (g := id), image_id]
  intro p hp
  simp [rowOf_prevOf_nodeOf_item U.pos _ (prev_le _ _ _) (ends_le hp)]

lemma sum_run (F : ℕ → ℕ → ℕ → M) : ∑ a ∈ U.run X, F (rowOf h a) (prevOf h a) (nodeOf h a) =
    ∑ p ∈ U.ends X, F p.1 (prev (U.ends X) p.1 p.2) p.2 := by
  have k {p} (hp : p ∈ U.ends X) := rowOf_prevOf_nodeOf_item U.pos p.1 (prev_le (U.ends X) p.1 _) (ends_le hp)
  rw [run, sum_image]
  · exact sum_congr rfl fun p hp => by simp only [k hp]
  · intro p hp q hq e
    simpa only [k hp, k hq] using congrArg (fun a => (rowOf h a, nodeOf h a)) e

lemma sum_run' (F : ℕ → ℕ → M) (hF : ∀ u, F u (2 ^ h) = 0) :
    ∑ a ∈ U.run X, F (rowOf h a) (nodeOf h a) = ∑ t ∈ X, F (U.e t).1 (U.e t).2 := by
  rw [U.sum_run X fun u _ i => F u i, ends, ← sum_subset subset_union_left, sum_map]
  intro p hp hn
  obtain ⟨u, -, rfl⟩ := mem_image.1 ((mem_union.1 hp).resolve_left hn)
  exact hF u

lemma run_injective : Function.Injective U.run := by
  have k (X t) : U.e t ∈ U.ends X ↔ t ∈ X := by
    simp only [ends, mem_union, mem_map', mem_image, or_iff_left_iff_imp]
    rintro ⟨u, -, e⟩
    exact ((U.spec t).2.1.ne' (congrArg Prod.snd e)).elim
  intro X Y e
  ext t
  rw [← k, ← image_run, e, image_run, k]

lemma run_valid : ∀ a ∈ U.run X, (system h).valid a := by
  refine forall_mem_image.2 fun p hp => ?_
  simp only [valid_iff, rowOf_prevOf_nodeOf_item U.pos _ (prev_le _ _ _) (ends_le hp)]
  obtain ⟨i, -, e⟩ := mem_image.1 (ends_spec hp).1
  exact ⟨e ▸ Nat.mod_lt _ (by positivity), prev_le _ _ _, (ends_spec hp).2⟩

lemma tally_run : (system h).systemCounterSum h x (U.run X) =
    ∑ i ∈ Finset.range (2 ^ h), counters h (input h x i) 5 + ∑ t ∈ X, counters h (U.e t).1 3 := by
  simp only [System.systemCounterSum, system_item_count]
  rw [U.sum_run' X (fun u i => if i < 2 ^ h then counters h u 3 else 0) (by simp)]
  simp only [(U.spec _).2.1, ite_true]; rfl

lemma card_run : #(U.run X) ≤ #X + 2 ^ h :=
  card_image_le.trans <| (card_union_le _ _).trans <|
    add_le_add (card_map _).le (card_image_le.trans (card_image_le.trans (card_range _).le))

lemma run_mem : U.run X ∈ (system h).runs h x ↔ 0 ≤ (system h).systemCounterSum h x (U.run X) ∧ U.Fit X := by
  refine (and_iff_right (U.run_valid X)).trans (and_congr_right' ?_)
  rw [paired_split U.pos (U.run_valid X), and_iff_right]
  · refine forall_congr' fun f => ?_
    rw [U.sum_run' X (fun u i => flux f (tilePorts h u i)) (by simp [tilePorts, tileDeg])]
  · intro g
    rw [U.sum_run X fun u p i => g u (i + 1) - g u p]
    exact telescope (fun p hp => ⟨(ends_spec hp).1, ends_le hp⟩) (fun u hu => mem_union_right _ (mem_image_of_mem _ hu)) g

lemma exists_run {R} (hR : R ∈ (system h).runs h x) : ∃ X, U.run X = R := by
  have hv (a ha) := valid_iff.1 (hR.1 a ha)
  obtain ⟨h1, h2⟩ := chain_unique (rowOf h) (prevOf h) (nodeOf h) (fun a ha => (hv a ha).2.1)
    ((paired_split U.pos hR.1).1 hR.2.2).1
  obtain ⟨X, e⟩ : ∃ X, U.ends X = R.image fun a => (rowOf h a, nodeOf h a) := by
    refine ⟨(R.image fun a => (rowOf h a, nodeOf h a)).preimage U.e U.e.injective.injOn, ext fun p => ?_⟩
    simp only [ends, mem_union, mem_map, mem_preimage, mem_image]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ht
      · obtain ⟨a, ha, rfl, _⟩ := h2 u hu
        exact ⟨a, ha, congrArg _ (by have := hv a ha; omega)⟩
    · rintro ⟨a, ha, rfl⟩
      rcases (hv a ha).2.2 with e | e
      · exact .inr ⟨_, (h1 a ha).1, by rw [e]⟩
      · obtain ⟨t, ht⟩ := (U.range (rowOf h a, nodeOf h a)).2 ⟨(h1 a ha).1, e⟩
        exact .inl ⟨t, ⟨a, ha, ht.symm⟩, ht⟩
  refine ⟨X, ?_⟩
  rw [run, e, image_image, image_congr (g := id), image_id]
  intro a ha
  simp only [Function.comp_apply, ← (h1 a ha).2, item_rowOf_prevOf_nodeOf, id]

theorem value_eq : (system h).value h x = ∑ᶠ X ∈ {X | U.Fit X}, weight ((system h).systemCounterSum h x (U.run X)) := by
  rw [← finsum_mem_image (f := fun R => weight ((system h).systemCounterSum h x R)) U.run_injective.injOn]
  refine finsum_mem_inter_support_eq' _ _ _ fun R hR => ⟨fun H => ?_, ?_⟩
  · obtain ⟨X, rfl⟩ := U.exists_run H
    exact ⟨X, ((U.run_mem X).1 H).2, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact (U.run_mem X).2 ⟨by_contra fun e => hR (by simp only [weight, ite_eq_right e]), hX⟩

end GaussianFoundations.Seed.Universal.Uses
