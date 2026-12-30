-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed

variable {T A : Type} {h w b : ℕ}

lemma Agree.mono {ε ε' a b : ℝ} (h : Agree ε a b) (hε : ε ≤ ε') : Agree ε' a b := h.imp fun _ h => h.trans hε

lemma Agree.refl (a : ℝ) : Agree 0 a a := ⟨0, by simp⟩

lemma Agree.add {ε ε' a b a' b' : ℝ} (h : Agree ε a b) (h' : Agree ε' a' b') : Agree (ε + ε') (a + a') (b + b') := by
  obtain ⟨z, h⟩ := h
  obtain ⟨z', h'⟩ := h'
  refine ⟨z + z', ?_⟩
  rw [abs_le] at *; push_cast; constructor <;> linarith

lemma Agree.trans {ε ε' a b c : ℝ} (h : Agree ε a b) (h' : Agree ε' b c) : Agree (ε + ε') a c :=
  (h.add h').imp fun z h => by convert h using 2; ring

lemma Agree.sum {s : Finset T} {ε a b : T → ℝ} (h : ∀ t ∈ s, Agree (ε t) (a t) (b t)) :
    Agree (∑ t ∈ s, ε t) (∑ t ∈ s, a t) (∑ t ∈ s, b t) := by
  induction s using Finset.cons_induction with
  | empty => exact .refl _
  | cons a s ha ih => rw [forall_mem_cons] at h; simp only [sum_cons]; exact h.1.add (ih h.2)

namespace Round

lemma finite_card_le [Finite T] (M : ℕ) : {R : Multiset T | R.card ≤ M}.Finite :=
  ((List.finite_length_le T M).image Multiset.ofList).subset fun R hR => ⟨R.toList, by simpa using hR, by simp⟩

lemma expand_diagram {S : Box ℕ} {m : ℕ} {x} {R} (hR : R ∈ (S.expand m).diagrams (legWords b x)) :
    R.map Sigma.fst ∈ S.diagrams (List.range b) := by
  let f : Port ((ℕ × ℕ) ⊕ (S.expand m).Edge) → Port (ℕ ⊕ S.Edge) := fun d => (d.1.map Prod.fst Prod.fst, d.2)
  have e1 (t) : ((S.expand m).ports t).map f = S.ports t.1 := by
    have (v : List (Port (ℕ ⊕ S.Edge))) : ∀ ys : List ℕ, ys.length = v.length → (List.zipWith addIndex v ys).map
        (fun d => (d.1.map Prod.fst Prod.fst, d.2)) = v := by
      induction v with
      | nil => simp
      | cons d v ih =>
        rintro (_ | ⟨y, ys⟩) h
        · simp at h
        · rw [List.zipWith_cons_cons, List.map_cons, ih ys (by simpa using h)]
          obtain ⟨_ | _, _⟩ := d <;> rfl
    exact this _ _ (by simp)
  have e2 : (outerVertex (List.range b) ::ₘ (R.map Sigma.fst).map S.ports) =
      (outerVertex (legWords b x) ::ₘ R.map (S.expand m).ports).map (List.map f) := by
    rw [Multiset.map_cons]; congr 1
    · simp [outerVertex, legWords, f]; exact fun _ _ => rfl
    · exact (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun t _ => (e1 t).symm).trans (Multiset.map_map ..).symm)
  have e3 (G : Net _) : allPorts (G.map (List.map f)) = (allPorts G).map f := by
    simp [allPorts, Multiset.bind_map, Multiset.map_bind]
  change Paired _
  rw [e2, Paired, e3]
  conv_rhs => rw [← show _ = _ from hR]
  simp only [Multiset.map_map]; rfl

/-- Construction for frame sums used in `Seed.Round.frameSum_eq`, `Seed.Round.frameSum_const_le`. -/
def frameSum [CommSemiring A] (S : Box (ℕ × ℕ)) (h w : ℕ) (x : ℕ → ℕ) (wt : S.Tile → A) : A :=
  ∑ y : Setting h w, ∏ i, S.total (legWords (numLegs h w) (nodeBits x y i)) wt

lemma frameSum_eq [CommSemiring A] {S : Box (ℕ × ℕ)} (hS : ∀ y, (S.diagrams (legWords (numLegs h w) y)).Finite)
    (x : ℕ → ℕ) (wt : S.Tile → A) : frameSum S h w x wt =
    ∑ y : Setting h w, ∑ R ∈ Fintype.piFinset fun i => (hS (nodeBits x y i)).toFinset, ((∑ i, R i).map wt).prod := by
  refine sum_congr rfl fun y _ => ?_
  simp only [Box.total, finsum_mem_eq_finite_toFinset_sum _ (hS _), prod_univ_sum]
  exact sum_congr rfl fun R _ => by rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]

/-- Construction for frame sums used in `Seed.Round.eval_mono`, `Seed.Round.value_eq`. -/
def eval (c : Counter) : Series →+ ℝ := AddMonoidAlgebra.liftNC (Nat.castAddMonoidHom ℝ) fun d => weight (c + d.toAdd)

@[simp] lemma eval_mono (c d : Counter) : eval c (mono d) = weight (c + d) := by
  simp [eval, mono, AddMonoidAlgebra.liftNC_single]

lemma prod_map_mono (R : Multiset T) (c : T → Counter) : (R.map fun t => mono (c t)).prod = mono (R.map c).sum := by
  induction R using Multiset.induction with
  | empty => rfl
  | cons t R ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih]; simp [mono]

lemma prod_mono (s : Finset T) (c : T → Counter) : ∏ t ∈ s, mono (c t) = mono (∑ t ∈ s, c t) := prod_map_mono ..

lemma sum_map_sum {ι M : Type} [AddCommMonoid M] (s : Finset ι) (R : ι → Multiset T) (c : T → M) :
    ((∑ i ∈ s, R i).map c).sum = ∑ i ∈ s, ((R i).map c).sum := by
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.sum_sum]

lemma sum_tally (P : CountedTileSet) (R : Fin (2 ^ h) → Multiset P.Tile) :
    ∑ i, P.diagramCounter (R i) = 2 ^ h • P.start + ((∑ i, R i).map P.count).sum := by
  simp only [CountedTileSet.diagramCounter, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_map_sum]

lemma value_eq {P : CountedTileSet} {M : ℕ} (hP : ∀ y, P.Good (legWords (numLegs h w) y) M) (x : ℕ → ℕ) :
    P.value h w x = eval (2 ^ h • P.start) (frameSum P.toBox h w x fun t => mono (P.count t)) := by
  have hS (y) : (P.diagrams (legWords (numLegs h w) y)).Finite := (finite_card_le M).subset fun R hR => (hP y R hR).1
  have hF : (P.fillings h w x).Finite := (Set.finite_univ.prod (Set.Finite.pi fun _ => finite_card_le M)).subset
    fun p hp => ⟨trivial, fun i _ => (hP _ _ (hp i)).1⟩
  rw [frameSum_eq hS, CountedTileSet.value, finsum_mem_eq_finite_toFinset_sum _ hF]
  simp only [map_sum, prod_map_mono, eval_mono, sum_tally]
  exact sum_finset_product _ _ _ (by simp [CountedTileSet.fillings])

lemma sum_pow_card_le [Fintype T] (s : Finset (Multiset T)) {z : ℝ} (hz : 0 ≤ z) (h : Fintype.card T * z ≤ 1 / 2) :
    ∑ R ∈ s, z ^ R.card ≤ 2 := by
  rw [← sum_fiberwise_of_maps_to' (t := range (s.sup Multiset.card + 1)) (g := Multiset.card)
    (fun R hR => mem_range_succ_iff.2 (le_sup hR)) (z ^ ·)]
  refine (sum_le_sum fun k _ => ?_).trans (sum_geometric_two_le _)
  have : #{R ∈ s | R.card = k} ≤ Fintype.card T ^ k := by
    rw [← card_vector]
    exact card_le_card_of_surjOn (fun v : List.Vector T k => (v.1 : Multiset T)) fun R hR =>
      ⟨⟨R.toList, by simpa using (mem_filter.1 hR).2⟩, mem_univ _, by simp⟩
  calc _ ≤ (Fintype.card T : ℝ) ^ k * z ^ k := by rw [sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast this
    _ ≤ _ := by rw [← mul_pow]; gcongr

lemma frameSum_const_le {S : Box (ℕ × ℕ)} (hS : ∀ y, (S.diagrams (legWords (numLegs h w) y)).Finite) (x : ℕ → ℕ)
    {z : ℝ} (hz : 0 ≤ z) (hc : Fintype.card S.Tile * z ≤ 1 / 2) :
    frameSum S h w x (fun _ => z) ≤ 2 ^ ((w * h + 1) * 2 ^ h) := by
  simp only [frameSum, Box.total, finsum_mem_eq_finite_toFinset_sum _ (hS _), Multiset.map_const',
    Multiset.prod_replicate]
  calc _ ≤ ∑ y : Setting h w, ∏ i : Fin (2 ^ h), (2 : ℝ) := by gcongr; exact sum_pow_card_le _ hz hc
    _ = _ := by simp [Setting]; ring

end Round

end GaussianFoundations.Seed
