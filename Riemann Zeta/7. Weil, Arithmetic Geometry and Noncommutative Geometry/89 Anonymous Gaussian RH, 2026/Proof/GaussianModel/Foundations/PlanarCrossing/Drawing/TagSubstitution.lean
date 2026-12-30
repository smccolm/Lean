-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Drawing.DrawnNetworksGadget

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {E Tag A : Type} {bd : ℕ ⊕ E → ℕ} {X : Tag → Set (ℕ ⊕ E)} {l : Tag → List (Port (ℕ ⊕ E))}
  {N : Tag → List ℕ → ℕ} {k : Tag → ℕ} (g : ∀ τ, PlaneDrawingGadget bd (X τ) (l τ) (N τ) (k τ))

/-- `Σ τ, Fin ((g τ).n + 1)`, as used in `Seed.Draw.prod_blow`, `Seed.Draw.count_blow`. -/
abbrev Vertex := Σ τ, Fin ((g τ).n + 1)

/-- `(g t.1).v t.2`, as used in `Seed.Draw.mem_vertexPorts`, `Seed.Draw.vertexPorts_off`. -/
def vertexPorts (t : Vertex g) : List (Port (ℕ ⊕ E)) := (g t.1).v t.2

/-- Construction for tag substitution used in `Seed.Draw.prod_blow`, `Seed.Draw.count_blow`. -/
def blow (G : Multiset Tag) : Multiset (Vertex g) := G.bind fun τ => univ.val.map fun j => ⟨τ, j⟩

@[to_additive] lemma prod_blow [CommMonoid A] (f : Vertex g → A) (G) :
    ((blow g G).map f).prod = (G.map fun τ => ∏ j, f ⟨τ, j⟩).prod := by
  simp only [blow, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]; rfl

lemma count_blow (G) (t : Vertex g) : (blow g G).count t = G.count t.1 := by
  induction G using Multiset.induction with
  | empty => rfl
  | cons τ G ih =>
    rw [blow, Multiset.cons_bind, Multiset.count_add, ← blow, ih, Multiset.count_cons, add_comm]
    congr 1
    split_ifs with h
    · subst h
      exact Multiset.count_eq_one_of_mem (univ.nodup.map fun i j e => by simpa using e)
        (Multiset.mem_map_of_mem _ (mem_univ t.2))
    · exact Multiset.count_eq_zero.2 fun ht => by obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 ht; exact h rfl

lemma blow_injective : (blow g).Injective := fun G H e => Multiset.ext' fun τ => by
  simpa only [count_blow] using congrArg (Multiset.count (⟨τ, 0⟩ : Vertex g)) e

lemma map_blow_cons (τ G) : (blow g (τ ::ₘ G)).map (vertexPorts g) = ∑ j, {(g τ).v j} + (blow g G).map (vertexPorts g) := by
  rw [blow, Multiset.cons_bind, Multiset.map_add, Multiset.map_map, ← Multiset.bind_singleton]; rfl

lemma mem_vertexPorts {t : Vertex g} {d} (h : d ∈ vertexPorts g t) : d ∈ l t.1 ∨ d.1 ∈ X t.1 := by
  obtain ⟨I, -, -, hI, e⟩ := (g t.1).ports
  have : d ∈ ∑ j, ((g t.1).v j : Multiset (Port (ℕ ⊕ E))) := Multiset.mem_sum.2 ⟨t.2, mem_univ _, h⟩
  exact (Multiset.mem_add.1 (e ▸ this)).imp id (hI d)

lemma balanced_blow (G D) : Bal (D + allPorts ((blow g G).map (vertexPorts g))) ↔ Bal (D + allPorts (G.map l)) := by
  induction G using Multiset.induction generalizing D with
  | empty => rfl
  | cons τ G ih =>
    obtain ⟨I, hI, -, -, e⟩ := (g τ).ports
    have (s : Finset (Fin ((g τ).n + 1))) : allPorts (∑ j ∈ s, {(g τ).v j}) = ∑ j ∈ s, ((g τ).v j : Multiset _) := by
      induction s using cons_induction with
      | empty => rfl
      | cons j s hj ih => rw [sum_cons, sum_cons, Multiset.singleton_add, allPorts_cons, ih]
    rw [map_blow_cons, allPorts_add, ← add_assoc, ih, this, e, Multiset.map_cons, allPorts_cons, ← hI.add_iff (D := D + (_ + allPorts _))]
    exact iff_of_eq (congrArg Bal (by abel))

variable (hX : ∀ τ τ' e, e ∈ X τ → e ∈ X τ' → τ = τ') (hl : ∀ τ τ', ∀ d ∈ l τ', d.1 ∉ X τ)
include hX hl

lemma vertexPorts_off {τ} {t : Vertex g} (ne : t.1 ≠ τ) : ∀ d ∈ vertexPorts g t, d.1 ∉ X τ := fun d hd h =>
  (mem_vertexPorts g hd).elim (fun hd => hl _ _ d hd h) fun h' => ne (hX _ _ _ h' h)

lemma count_inner {t : Vertex g} {d} (hd : d ∈ vertexPorts g t) (hx : d.1 ∈ X t.1) (R : Multiset (Vertex g)) :
    (allPorts (R.map (vertexPorts g))).count d = R.count t := by
  obtain ⟨τ, j⟩ := t
  obtain ⟨I, -, nd, -, e⟩ := (g τ).ports
  have le : ∑ j, Multiset.count d (vertexPorts g ⟨τ, j⟩) ≤ 1 := by
    rw [← Multiset.count_sum']
    simp only [vertexPorts]
    rw [e, Multiset.count_add, Multiset.count_eq_zero.2 fun h => hl _ _ d h hx, zero_add]
    exact Multiset.nodup_iff_count_le_one.1 nd d
  have pos : 0 < Multiset.count d (vertexPorts g ⟨τ, j⟩) := Multiset.count_pos.2 hd
  rw [← add_sum_erase _ _ (mem_univ j)] at le
  induction R using Multiset.induction with
  | empty => rfl
  | cons t R ih =>
    rw [Multiset.map_cons, allPorts_cons, Multiset.count_add, ih, Multiset.count_cons, add_comm]
    congr 1
    split_ifs with h
    · subst h; omega
    obtain ⟨τ', j'⟩ := t
    obtain rfl | ne := eq_or_ne τ' τ
    · exact sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase j, Multiset.count d (vertexPorts g ⟨τ', j⟩) = 0 by omega) j'
        (mem_erase.2 ⟨fun e => h (e ▸ rfl), mem_univ _⟩)
    · exact Multiset.count_eq_zero.2 fun h => vertexPorts_off g hX hl (t := ⟨τ', j'⟩) ne d h hx

lemma exists_blow [Fintype Tag] {R : Multiset (Vertex g)} {D} (hD : ∀ τ, ∀ d ∈ D, d.1 ∉ X τ)
    (h : Bal (D + allPorts (R.map (vertexPorts g)))) : ∃ G, blow g G = R := by
  refine ⟨∑ τ, Multiset.replicate (R.count ⟨τ, 0⟩) τ, Multiset.ext' fun ⟨τ, j⟩ => ?_⟩
  rw [count_blow, (g τ).const (fun j => R.count ⟨τ, j⟩) (fun j j' d hd hx hd' => ?_) j]
  · simp [Multiset.count_sum', Multiset.count_replicate]
  have := Multiset.count_map_eq_count' mate (D + allPorts (R.map (vertexPorts g))) mate_injective d
  rwa [h, Multiset.count_add, Multiset.count_add, count_inner g hX hl (t := ⟨τ, j⟩) hd hx,
    count_inner g hX hl (t := ⟨τ, j'⟩) hd' hx, Multiset.count_eq_zero.2 fun h => hD τ d h hx,
    Multiset.count_eq_zero.2 fun h => hD τ (mate d) h hx, zero_add, zero_add, eq_comm] at this

lemma isDisc_blow {ls} {G : Multiset Tag} (nd : G.Nodup) (H : Net (ℕ ⊕ E))
    (hH : ∀ τ ∈ G, ∀ d ∈ allPorts H, d.1 ∉ X τ) (h : IsDisc ls (G.map l + H)) :
    IsDisc ls ((blow g G).map (vertexPorts g) + H) := by
  induction G using Multiset.induction generalizing H with
  | empty => exact h
  | cons τ G ih =>
    rw [Multiset.nodup_cons] at nd
    rw [Multiset.forall_mem_cons] at hH
    rw [Multiset.map_cons, Multiset.cons_add] at h
    rw [map_blow_cons, add_assoc, add_left_comm]
    refine ih nd.2 _ (fun τ' hτ' d hd => ?_) ?_
    · rw [allPorts_add] at hd
      refine (Multiset.mem_add.1 hd).elim (fun hd => ?_) (hH.2 τ' hτ' d)
      obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
      obtain ⟨j, -, hv⟩ := Multiset.mem_sum.1 hv
      obtain rfl := Multiset.mem_singleton.1 hv
      exact vertexPorts_off g hX hl (t := ⟨τ, j⟩) (fun e : τ = τ' => nd.1 (e ▸ hτ')) d hd
    · rw [add_left_comm]
      refine (g τ).disc ls _ (fun d hd => ?_) h
      rw [allPorts_add] at hd
      refine (Multiset.mem_add.1 hd).elim (fun hd => ?_) (hH.1 d)
      obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
      obtain ⟨τ', -, rfl⟩ := Multiset.mem_map.1 hv
      exact hl _ _ d hd

lemma close_blow {G : Multiset Tag} (nd : G.Nodup) (c : Tag → Counter) {r} (hr : ∀ τ, r ∈ Off (up (X τ))) :
    close (((blow g G).map fun t => mono (if t.2 = 0 then c t.1 else 0) •
      arr bd (vertexPorts g t) fun ys => ((g t.1).table t.2 ys).toNat).prod * r) =
    close ((G.map fun τ => mono (c τ) • arr bd (l τ) (N τ)).prod * r) := by
  have e (τ) : ∏ j : Fin ((g τ).n + 1), mono (if j = 0 then c τ else 0) = mono (c τ) := by
    rw [Fintype.prod_eq_single 0 fun j hj => by rw [ite_eq_right hj]; rfl, ite_eq_left rfl]
  have e' (τ) (f : Fin ((g τ).n + 1) → Arr ((ℕ × ℕ) ⊕ E × ℕ)) :
      ∏ j, mono (if j = 0 then c τ else 0) • f j = mono (c τ) • ∏ j, f j := by
    simp only [Algebra.smul_def, prod_mul_distrib, ← map_prod, e]
  rw [prod_blow]
  dsimp only
  simp only [e']
  apply eqv_prod nd (X := fun τ => up (X τ)) _ _ _ hr
  · intro τ r hr
    simp only [smul_mul_assoc, map_smul, vertexPorts]
    rw [(g τ).eqv r hr]
  · intro τ τ' ne
    rw [prod_eq_multiset_prod]
    apply Submodule.smul_mem
    exact off_prod fun j _ => arr_mem_off_up (vertexPorts_off g hX hl (t := ⟨τ', j⟩) ne) _
  · intro τ τ'
    apply Submodule.smul_mem
    exact arr_mem_off_up (hl τ τ') _

end GaussianFoundations.Seed.Draw
