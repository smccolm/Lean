-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Drawing.TagSubstitution
import GaussianModel.Foundations.PlanarCrossing.Drawing.Contraction

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Draw

/-- Construction for drawing used in `Seed.Draw.total_fill`, `Seed.Draw.covers_fill`. -/
abbrev fill (S : Box ℕ) (bd : ℕ ⊕ S.Edge → ℕ) (T : S.Tile → List ℕ → Bool) : Box (ℕ × ℕ) where
  Edge := S.Edge × ℕ
  Tile := Σ s, ↥({ys ∈ words bd (S.ports s) | T s ys} : Finset _)
  ports t := List.zipWith addIndex (S.ports t.1) t.2
  legs t l h := S.legs t.1 l.1 <| by
    rw [← map_zip (length_of_mem (mem_filter.1 t.2.2).1)]; exact List.mem_map_of_mem h

section
variable (S : Box ℕ) (bd : ℕ ⊕ S.Edge → ℕ) (T : S.Tile → List ℕ → Bool) {b M m : ℕ}

lemma covers_fill : Covers (fill S bd T) S Sigma.fst :=
  ⟨Prod.fst, fun t => map_zip (length_of_mem (mem_filter.1 t.2.2).1)⟩

lemma covers_expand (m : ℕ) : Covers (S.expand m) S Sigma.fst :=
  ⟨Prod.fst, fun t => map_zip (by rw [List.length_map, t.2.2])⟩

lemma sum_sigma_fst {ι A : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)] [AddCommMonoid A] (i : ι)
    (f : Sigma κ → A) : (∑ t, if t.1 = i then f t else 0) = ∑ j, f ⟨i, j⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j hj => by simp [hj]]; simp

lemma total_fill (hS : S.Good (List.range b) M) (w : S.Tile → Series) (x) :
    (fill S bd T).total (legWords b x) (fun t => w t.1) = ∑ G ∈ (finite_of_good hS).toFinset,
      close ((G.map fun s => w s • arr bd (S.ports s) fun ys => (T s ys).toNat).prod *
        mon (.ofList (outerVertex (legWords b x)))) := by
  have e {W} (l : List (Port W)) : l.map (ren id) = l := List.map_id l
  refine ((covers_fill S bd T).total hS x _ Function.injective_id fun s => ?_).trans (by rw [e])
  refine Eq.trans ?_ (sum_sigma_fst s _).symm
  simp only [e]
  refine Eq.trans ?_ (sum_coe_sort _ fun ys => w s • mon (lab (S.ports s) ys)).symm
  rw [arr, smul_sum, sum_filter]
  exact sum_congr rfl fun ys _ => by cases T s ys <;> simp

lemma contraction_eq {E : Type} {f : S.Edge → E} (hf : f.Injective) (bd : ℕ ⊕ E → ℕ)
    (hb : ∀ e, bd (Sum.map id f e) = m) (hS : S.Good (List.range b) M) (F : S.Tile → List ℕ → Series) (x) :
    S.contraction m F b x = ∑ G ∈ (finite_of_good hS).toFinset,
      close ((G.map fun s => ∑ ys ∈ words bd ((S.ports s).map (ren (Sum.map id f))),
        F s ys • mon (lab ((S.ports s).map (ren (Sum.map id f))) ys)).prod *
        mon (.ofList (outerVertex (legWords b x)))) := by
  let ρ : (ℕ × ℕ) ⊕ S.Edge × ℕ → (ℕ × ℕ) ⊕ E × ℕ := Sum.map id (Prod.map f id)
  have hρ : ρ.Injective := Function.injective_id.sumMap (hf.prodMap Function.injective_id)
  have er : (outerVertex (legWords b x)).map (ren ρ) = outerVertex (legWords b x) := by simp [outerVertex, ren, ρ, Function.comp_def]
  have el (l ys) : (List.zipWith addIndex l ys).map (ren ρ) = List.zipWith addIndex (l.map (ren (Sum.map id f))) ys := by
    rw [List.map_zipWith, List.zipWith_map_left]
    congr; funext d y; obtain ⟨_ | _, _⟩ := d <;> rfl
  rw [← er]
  refine (covers_expand S m).total hS x _ hρ fun s => ?_
  refine Eq.trans (Eq.symm ?_) (sum_sigma_fst (κ := fun s => List.Vector (Fin m) (S.ports s).length) s _).symm
  have mem (ys) : ys ∈ words bd ((S.ports s).map (ren (Sum.map id f))) ↔ Below m (S.ports s).length ys := by
    rw [mem_words_const (List.forall_mem_map.2 fun d _ => hb d.1), List.length_map]
  refine sum_bij (fun v _ => v.1.map Fin.val)
    (fun v _ => (mem _).2 ⟨by rw [List.length_map, v.2], List.forall_mem_map.2 fun i _ => i.2⟩)
    (fun v _ v' _ e => Subtype.ext (Fin.val_injective.list_map e)) (fun ys hy => ?_) fun v _ => ?_
  · obtain ⟨len, lt⟩ := (mem _).1 hy
    lift ys to List (Fin m) using lt
    exact ⟨⟨ys, by simpa using len⟩, mem_univ _, rfl⟩
  · rw [lab, ← el]; rfl

end

theorem draw : DrawClaim := by
  intro S b M m m' K Tag _ shape count k N hb hm hmm hS hT hN
  let E := S.Edge ⊕ Tag × ℕ
  let emb : ℕ ⊕ S.Edge → ℕ ⊕ E := Sum.map id .inl
  let bd : ℕ ⊕ E → ℕ := Sum.elim (fun _ => m) (Sum.elim (fun _ => m) fun _ => m')
  let X (τ : Tag) : Set (ℕ ⊕ E) := freshEdgesFrom (fun j => .inr (τ, j)) 0
  let l (τ : Tag) := (S.ports (shape τ)).map (ren emb)
  have bd_le : ∀ e, bd e ≤ m' := by rintro (_ | _ | _); exacts [hmm, hmm, le_rfl]
  have hX (τ τ' e) : e ∈ X τ → e ∈ X τ' → τ = τ' := by rintro ⟨j, -, rfl⟩ ⟨j', -, ⟨⟩⟩; rfl
  have hl (τ τ') : ∀ d ∈ l τ', d.1 ∉ X τ := List.forall_mem_map.2 (by rintro ⟨_ | _, _⟩ - ⟨j, -, ⟨⟩⟩)
  have g (τ) : PlaneDrawingGadget bd (X τ) (l τ) (N τ) (k τ) :=
    (nonempty_planeDrawingGadget (by rintro i j ⟨⟩; rfl) bd_le (fun _ => rfl) (hN τ).2 0 (l τ) (List.length_map _) (hl τ τ)).some
  have legs (τ i) : (.inl i, false) ∉ l τ := fun h => by
    obtain ⟨⟨_ | _, _⟩, h, ⟨⟩⟩ := List.mem_map.1 h; exact S.legs _ _ h
  let S' : Box ℕ := ⟨E, Vertex g, vertexPorts g, fun t i h => (mem_vertexPorts g h).elim (legs _ _) (by rintro ⟨j, -, ⟨⟩⟩)⟩
  have paired (ls) (G : Multiset Tag) : Paired (outerVertex ls ::ₘ G.map l) ↔ G.map shape ∈ S.diagrams ls := by
    refine Iff.trans ?_ (balanced_map_iff (f := emb) (Function.injective_id.sumMap Sum.inl_injective))
    rw [← allPorts_map, Multiset.map_cons, Multiset.map_map, Multiset.map_map,
      show (outerVertex ls).map (ren emb) = outerVertex ls by simp [outerVertex, ren, emb, Function.comp_def]]
    rfl
  have dia (ls) (R : Multiset (Vertex g)) : R ∈ S'.diagrams ls ↔ ∃ G, G.map shape ∈ S.diagrams ls ∧ blow g G = R := by
    change Paired (outerVertex ls ::ₘ R.map (vertexPorts g)) ↔ _
    simp only [← paired, paired_iff, allPorts_cons, ← balanced_blow g]
    refine ⟨fun h => ?_, fun ⟨G, h, e⟩ => e ▸ h⟩
    obtain ⟨G, rfl⟩ := exists_blow g hX hl (fun τ d hd => by
      obtain ⟨i, -, rfl⟩ := mem_outerVertex.1 hd; rintro ⟨j, -, ⟨⟩⟩) h
    exact ⟨G, h, rfl⟩
  have card (G : Multiset Tag) : (blow g G).card ≤ (G.map k).sum := by
    rw [blow, Multiset.card_bind]
    exact Multiset.sum_map_le_sum_map _ _ fun τ _ => by simpa using (g τ).lt
  have good : S'.Good (List.range b) (K * M) := fun R hR => by
    obtain ⟨G, hG, rfl⟩ := (dia _ R).1 hR
    obtain ⟨h1, h2⟩ := hS _ hG
    constructor
    · refine (card G).trans ((Multiset.sum_le_card_nsmul _ K (Multiset.forall_mem_map_iff.2 fun τ _ => (hN τ).1)).trans ?_)
      rw [Multiset.card_map] at h1 ⊢
      rw [smul_eq_mul, mul_comm]; gcongr
    · let back : ℕ ⊕ E → ℕ ⊕ S.Edge := Sum.elim .inl (Sum.elim .inr fun _ => .inl 0)
      have e (τ) : (l τ).map (ren back) = S.ports (shape τ) := by
        rw [List.map_map]; exact List.map_id'' (by rintro ⟨_ | _, _⟩ <;> rfl) _
      have := isDisc_blow g hX hl (ls := List.range b) ((nodup_of_good hS hG).of_map _) 0 (by simp)
      simp only [add_zero] at this
      exact this (isDisc_of_map back (ls := List.range b) (by simp [outerVertex, ren, back, Function.comp_def])
        ((paired _ _).2 hG) (fun i => by simp [mem_allPorts, legs])
        (by simpa only [Multiset.map_map, Function.comp_def, e] using h2))
  have tight : S'.Tight id b := fun ls R hR => by obtain ⟨G, hG, -⟩ := (dia _ R).1 hR; exact hT ls _ hG
  let T (t : Vertex g) := (g t.1).table t.2
  let c (t : Vertex g) := if t.2 = 0 then count t.1 else 0
  have cov := covers_fill S' bd T
  refine ⟨fill S' bd T, fun t => c t.1, cov.good good, cov.tight tight, ?_, fun t => ⟨?_, ?_⟩, fun x R hR => ?_, fun x => ?_⟩
  · refine Fintype.card_sigma.trans_le ((sum_le_card_nsmul _ _ (m' ^ 3) fun t _ => ?_).trans (Nat.mul_le_mul_right _ ?_))
    · exact (Fintype.card_coe _).trans_le ((card_filter_le _ _).trans ((card_words_le bd_le).trans
        (Nat.pow_le_pow_right (by omega) ((g t.1).deg t.2))))
    · exact (Fintype.card_sigma (α := fun τ => Fin ((g τ).n + 1))).trans_le
        (sum_le_card_nsmul _ _ K fun τ _ => by simpa using (g τ).lt.trans_le (hN τ).1)
  · exact List.length_zipWith.trans_le ((min_le_left _ _).trans ((g t.1.1).deg t.1.2))
  · exact (ite_eq_or_eq ..).symm.imp id fun h => ⟨_, h⟩
  · obtain ⟨G, hG, e⟩ := (dia _ _).1 (cov.mem hR)
    refine ⟨G, legWords_fst b x ▸ hG, ?_, (Multiset.card_map _ R).symm.trans_le (e ▸ card G)⟩
    have := sum_blow g c G
    rw [e] at this
    exact (congrArg _ (Multiset.map_map ..).symm).trans (this.trans (congrArg _ (Multiset.map_congr rfl
      fun τ _ => (Fintype.sum_eq_single 0 fun j hj => ite_eq_right hj).trans (ite_eq_left rfl))))
  · refine (total_fill S' bd T good (fun t => mono (c t)) x).trans ?_
    rw [contraction_eq S (f := (.inl : S.Edge → E)) Sum.inl_injective bd (by rintro (_ | _) <;> rfl) hS]
    have e (s) : ∑ ys ∈ words bd ((S.ports s).map (ren (Sum.map id .inl))),
        (∑ τ, if shape τ = s then N τ ys • mono (count τ) else 0) •
          mon (lab ((S.ports s).map (ren (Sum.map id .inl))) ys) =
        ∑ τ, if shape τ = s then mono (count τ) • arr bd (l τ) (N τ) else 0 := by
      simp only [sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun τ _ => ?_
      split_ifs with h
      · subst h; rw [arr, smul_sum]; exact sum_congr rfl fun ys _ => by rw [smul_assoc, smul_comm]
      · simp
    simp only [e]
    symm
    rw [sum_congr rfl fun G hG => by
      rw [← sum_fib (A := Arr ((ℕ × ℕ) ⊕ E × ℕ)) shape (fun τ => mono (count τ) • arr bd (l τ) (N τ))
        (nodup_of_good hS ((Set.Finite.mem_toFinset _).1 hG)), sum_mul, map_sum], sum_sigma']
    have mem (p : Σ _ : Multiset S.Tile, Multiset Tag) : p ∈ (finite_of_good hS).toFinset.sigma (fib shape) ↔
        p.2.map shape ∈ S.diagrams (List.range b) ∧ p.2.map shape = p.1 := by
      rw [mem_sigma, Set.Finite.mem_toFinset, mem_fib]; exact and_congr_left fun h => h ▸ Iff.rfl
    refine sum_bij (fun p _ => blow g p.2)
      (fun p hp => (Set.Finite.mem_toFinset _).2 ((dia _ _).2 ⟨_, ((mem p).1 hp).1, rfl⟩)) (fun p hp q hq e => ?_)
      (fun R hR => ?_) fun p hp => ?_
    · have e := blow_injective g e
      exact Sigma.ext (by rw [← ((mem p).1 hp).2, ← ((mem q).1 hq).2, e]) (heq_of_eq e)
    · obtain ⟨G, hG, e⟩ := (dia _ R).1 ((Set.Finite.mem_toFinset _).1 hR)
      exact ⟨⟨G.map shape, G⟩, (mem _).2 ⟨hG, rfl⟩, e⟩
    · exact (close_blow g hX hl ((nodup_of_good hS ((mem p).1 hp).1).of_map _) count fun τ => mon_mem fun d hd => by
        obtain ⟨i, -, rfl⟩ := mem_outerVertex.1 hd; rintro ⟨j, -, ⟨⟩⟩).symm

end GaussianFoundations.Seed.Draw
