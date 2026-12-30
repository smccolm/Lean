-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Kakutani.Defs

namespace GaussianFoundations.Places.Kakutani
open Cone Filter Set Topology TopologicalSpace

variable {D : Type} [Cone D] {J K E : D}

scoped instance instCanonicallyOrderedAdd_gaussianModel : CanonicallyOrderedAdd D where
  exists_add_of_le := Cone.le_iff_exists_add.1
  le_self_add _ K := Cone.le_iff_exists_add.2 ⟨K, rfl⟩
  le_add_self _ K := Cone.le_iff_exists_add.2 ⟨K, add_comm _ _⟩

scoped instance instIsOrderedCancelAddMonoid_gaussianModel : IsOrderedCancelAddMonoid D where
  add_le_add_left J K h E := by
    obtain ⟨F, rfl⟩ := exists_add_of_le h
    rw [add_right_comm]
    exact le_self_add
  le_of_add_le_add_left _ _ _ := Cone.le_of_add_le_add

@[simp] theorem size_zero : size (0 : D) = 0 := by simpa using size_add (0 : D) 0

theorem size_nonneg (J : D) : 0 ≤ size J := size_zero (D := D) ▸ size_strictMono.monotone zero_le

theorem eq_of_size_le (h : J ≤ K) (hs : size K ≤ size J) : J = K :=
  h.eq_of_not_lt fun h => (size_strictMono h).not_ge hs

theorem le_of_le_add (h : E ≤ J + K) (h0 : E ⊓ J = 0) : E ≤ K := by
  have : E ≤ (K + E) ⊓ (K + J) := le_inf le_add_self (add_comm J K ▸ h)
  rwa [← Cone.add_inf, h0, add_zero] at this

theorem exists_lub {A : Set D} (h : BddAbove A) : ∃ K, IsLUB A K := by
  have hb : BddBelow (size '' upperBounds A) := ⟨0, forall_mem_image.2 fun J _ => size_nonneg J⟩
  obtain ⟨u, -, hu, hA⟩ := exists_seq_tendsto_sInf (Nonempty.image size h) hb
  choose L hL hLu using hA
  let M (n : ℕ) := (Finset.Iic n).inf' Finset.nonempty_Iic L
  have hM (n) : M n ∈ upperBounds A := fun E hE => Finset.le_inf' _ _ fun i _ => hL i hE
  obtain ⟨K, hK, ht⟩ := complete (J := M) fun m n h => Finset.inf'_mono _ (Finset.Iic_subset_Iic.2 h) _
  have hKA : K ∈ upperBounds A := fun E hE => right_eq_sup.1 <| eq_of_size_le le_sup_right <|
    ge_of_tendsto' ht fun n => size_strictMono.monotone (sup_le (hM n hE) (hK n))
  refine ⟨K, hKA, fun F hF => inf_eq_left.1 (eq_of_size_le inf_le_left ?_)⟩
  refine (le_of_tendsto_of_tendsto' ht hu fun n => ?_).trans (csInf_le hb ⟨_, fun E hE => le_inf (hKA hE) (hF hE), rfl⟩)
  exact hLu n ▸ size_strictMono.monotone (Finset.inf'_le _ (by simp))

/-- Structure for ultrafilter space with fields `carrier`, `infClosed`, `mem_iff`. See `Places.Kakutani.isBasis`. -/
structure Point (D : Type) [Cone D] where
  /-- Field of `Point` used by `Places.Kakutani.supp`. -/
  carrier : Set D
  infClosed : InfClosed carrier
  mem_iff {J : D} : J ∈ carrier ↔ ∀ E ∈ carrier, E ⊓ J ≠ 0

/-- `{v | J ∈ v.carrier}`, as used in `Places.Kakutani.supp_inf`, `Places.Kakutani.supp_add`. -/
def supp (J : D) : Set (Point D) := {v | J ∈ v.carrier}

variable {v : Point D} {s : Set (Point D)}

theorem notMem_supp : v ∉ supp J ↔ ∃ E, v ∈ supp E ∧ E ⊓ J = 0 := v.mem_iff.not.trans (by simp [supp])

theorem supp_mono (h : J ≤ K) : supp J ⊆ supp K := fun v hv => v.mem_iff.2 fun E hE h0 =>
  v.mem_iff.1 hv E hE (nonpos_iff_eq_zero.1 (h0 ▸ inf_le_inf_left E h))

@[simp] theorem supp_zero : supp (0 : D) = ∅ :=
  eq_empty_of_forall_notMem fun v h => v.mem_iff.1 h 0 h (inf_idem _)

theorem exists_mem_supp (v : Point D) : ∃ J, v ∈ supp J := ((notMem_supp (J := 0)).1 (by simp)).imp fun _ => And.left

theorem supp_inf (J K : D) : supp (J ⊓ K) = supp J ∩ supp K :=
  (subset_inter (supp_mono inf_le_left) (supp_mono inf_le_right)).antisymm fun v h => v.infClosed h.1 h.2

theorem supp_add (J K : D) : supp (J + K) = supp J ∪ supp K := by
  refine Subset.antisymm (fun v hv => or_iff_not_imp_left.2 fun h => ?_)
    (union_subset (supp_mono le_self_add) (supp_mono le_add_self))
  obtain ⟨E, hE, h0⟩ := notMem_supp.1 h
  exact supp_mono (le_of_le_add inf_le_right (by rw [inf_right_comm, h0]; simp)) (v.infClosed hE hv)

theorem exists_point {J : ℕ → D} (h : Antitone J) (h0 : ∀ n, J n ≠ 0) : ∃ v, ∀ n, v ∈ supp (J n) := by
  obtain ⟨s, hJ, hs⟩ := zorn_subset_nonempty {s : Set D | 0 ∉ s ∧ InfClosed s} (fun c hc hch _ => by
    refine ⟨⋃₀ c, ⟨fun ⟨s, hs, h⟩ => (hc hs).1 h, ?_⟩, fun _ => subset_sUnion_of_mem⟩
    rintro J ⟨s, hs, hJ⟩ K ⟨t, ht, hK⟩
    obtain ⟨u, hu, hsu, htu⟩ := hch.directedOn s hs t ht
    exact ⟨u, hu, (hc hu).2 (hsu hJ) (htu hK)⟩) (range J)
    ⟨by simpa using h0, by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; exact ⟨_, h.map_sup m n⟩⟩
  refine ⟨⟨s, hs.1.2, fun {K} => ⟨fun hK E hE h => hs.1.1 (h ▸ hs.1.2 hE hK), fun hK => ?_⟩⟩, fun n => hJ ⟨n, rfl⟩⟩
  refine hs.2 (y := {F | ∃ E ∈ s, E ⊓ K ≤ F}) ⟨by simpa using hK, ?_⟩ (fun E hE => ⟨E, hE, inf_le_left⟩)
    ⟨_, hJ ⟨0, rfl⟩, inf_le_right⟩
  rintro F ⟨E, hE, hF⟩ F' ⟨E', hE', hF'⟩
  exact ⟨_, hs.1.2 hE hE', inf_inf_distrib_right E E' K ▸ inf_le_inf hF hF'⟩

theorem supp_nonempty : (supp J).Nonempty ↔ J ≠ 0 :=
  ⟨by rintro h rfl; simp at h, fun h => (exists_point antitone_const fun _ => h).imp fun _ h => h 0⟩

theorem disjoint_supp : Disjoint (supp J) (supp K) ↔ J ⊓ K = 0 := by
  rw [← not_iff_not, not_disjoint_iff_nonempty_inter, ← supp_inf, supp_nonempty]

instance : TopologicalSpace (Point D) := generateFrom (range supp)

theorem isBasis : IsTopologicalBasis (range (supp (D := D))) where
  exists_subset_inter := by rintro _ ⟨J, rfl⟩ _ ⟨K, rfl⟩ v h; exact ⟨_, ⟨_, supp_inf J K⟩, h, le_rfl⟩
  sUnion_eq := eq_univ_of_forall fun v => by simpa using exists_mem_supp v
  eq_generateFrom := rfl

theorem isOpen_supp (J : D) : IsOpen (supp J) := isBasis.isOpen ⟨J, rfl⟩

theorem exists_le_supp_subset (hs : IsOpen s) (h : (supp J ∩ s).Nonempty) : ∃ E ≤ J, E ≠ 0 ∧ supp E ⊆ s := by
  obtain ⟨v, hJ, hv⟩ := h
  obtain ⟨_, ⟨E, rfl⟩, hE, h⟩ := isBasis.exists_subset_of_mem_open hv hs
  exact ⟨J ⊓ E, inf_le_left, supp_nonempty.1 ⟨v, v.infClosed hJ hE⟩, (supp_mono inf_le_right).trans h⟩

instance : BaireSpace (Point D) where
  baire_property s ho hd := by
    refine isBasis.dense_iff.2 ?_
    rintro _ ⟨J, rfl⟩ hJ
    choose! F hle h0 hF using fun n (J : D) (h : J ≠ 0) =>
      exists_le_supp_subset (ho n) ((hd n).inter_open_nonempty _ (isOpen_supp J) (supp_nonempty.2 h))
    let K (n : ℕ) : D := n.rec J F
    have hK (n) : K n ≠ 0 := n.rec (supp_nonempty.1 hJ) fun n => h0 n _
    obtain ⟨v, hv⟩ := exists_point (antitone_nat_of_succ_le (f := K) fun n => hle n _ (hK n)) hK
    exact ⟨v, hv 0, mem_iInter.2 fun n => hF n _ (hK n) (hv (n + 1))⟩

theorem exists_split_open (J : D) (hs : IsOpen s) : ∃ K L, J = K + L ∧ supp K ⊆ closure s ∧ Disjoint (supp L) s := by
  obtain ⟨K, hK⟩ := exists_lub (A := {E | E ≤ J ∧ supp E ⊆ s}) ⟨J, fun _ h => h.1⟩
  obtain ⟨L, hL⟩ := exists_add_of_le (hK.2 fun _ h => h.1)
  refine ⟨K, L, hL, ?_, ?_⟩ <;> by_contra h
  · obtain ⟨F, hFK, h0, hF⟩ := exists_le_supp_subset isClosed_closure.isOpen_compl (not_subset.1 h)
    obtain ⟨M, rfl⟩ := exists_add_of_le hFK
    have : F + M ≤ M := hK.2 fun E hE => le_of_le_add (hK.1 hE) <|
      disjoint_supp.1 (disjoint_compl_right.mono (hE.2.trans subset_closure) hF)
    exact h0 (by simpa using this)
  · obtain ⟨F, hFL, h0, hF⟩ := exists_le_supp_subset hs (not_disjoint_iff.1 h)
    obtain ⟨M, rfl⟩ := exists_add_of_le (hK.1 ⟨hL ▸ le_add_left hFL, hF⟩)
    have : F + M ≤ M := hK.2 fun E hE => Cone.le_of_add_le_add <|
      hK.1 ⟨by rw [hL, add_comm F E]; exact add_le_add (hK.1 hE) hFL, supp_add F E ▸ union_subset hF hE.2⟩
    exact h0 (by simpa using this)

instance : ExtremallyDisconnected (Point D) where
  open_closure s hs := isOpen_iff_forall_mem_open.2 fun v hv => by
    obtain ⟨J, hJ⟩ := exists_mem_supp v
    obtain ⟨K, L, rfl, hK, hL⟩ := exists_split_open J hs
    rw [supp_add] at hJ
    exact ⟨_, hK, isOpen_supp K, hJ.resolve_right (disjoint_right.1 (hL.closure_right (isOpen_supp L)) hv)⟩

theorem exists_continuous_residual {X : Type*} [TopologicalSpace X] [BaireSpace X] [ExtremallyDisconnected X]
    {f : X → ENNReal} (hf : ∀ t, BaireMeasurableSet {x | f x < t}) : ∃ g, Continuous g ∧ ∀ᶠ x in residual X, f x = g x := by
  have (t : ENNReal) : ∃ C, IsClopen C ∧ ∀ᶠ x in residual X, f x < t ↔ x ∈ C := by
    obtain ⟨u, hu, h⟩ := (hf t).residualEq_isOpen
    exact ⟨_, ⟨isClosed_closure, ExtremallyDisconnected.open_closure u hu⟩,
      (h.trans (closure_residualEq hu.isLocallyClosed).symm).mem_iff⟩
  choose C hC hfC using this
  have mono {a b} (h : a ≤ b) : C a ⊆ C b := by
    by_contra hn
    obtain ⟨x, hx, ha, hb⟩ := (dense_of_mem_residual ((hfC a).and (hfC b))).inter_open_nonempty _
      ((hC a).2.sdiff (hC b).1) (not_subset.1 hn)
    exact hx.2 (hb.1 ((ha.2 hx.1).trans_le h))
  let g (x) := sInf {t | x ∈ C t}
  have le {x t} (h : x ∈ C t) : g x ≤ t := sInf_le h
  have ge {x t} (h : x ∉ C t) : t ≤ g x := le_sInf fun a ha => le_of_not_ge fun hat => h (mono hat ha)
  refine ⟨g, continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨t, hat, ht⟩ := exists_between ha
    filter_upwards [(hC t).compl.2.mem_nhds fun h => (le h).not_gt ht] with y hy using hat.trans_le (ge hy)
  · obtain ⟨t, ht, hat⟩ := exists_between ha
    filter_upwards [(hC t).2.mem_nhds (by_contra fun h => (ge h).not_gt ht)] with y hy using (le hy).trans_lt hat
  · obtain ⟨Q, hQ, hd⟩ := exists_countable_dense ENNReal
    filter_upwards [(eventually_countable_ball hQ).2 fun t _ => hfC t] with x hx
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_) <;> obtain ⟨t, ht, h1, h2⟩ := hd.exists_between h
    · exact (ge (mt (hx t ht).2 h2.not_gt)).not_gt h1
    · exact (le ((hx t ht).1 h1)).not_gt h2

variable (D) in
theorem exists_units : ∃ S : Set D, S.PairwiseDisjoint supp ∧ Dense (⋃ E : S, supp E.1) := by
  obtain ⟨S, hS⟩ := zorn_subset {S : Set D | S.PairwiseDisjoint supp} fun c hc hch =>
    ⟨⋃₀ c, (pairwiseDisjoint_sUnion hch.directedOn).2 hc, fun _ => subset_sUnion_of_mem⟩
  refine ⟨S, hS.1, isBasis.dense_iff.2 ?_⟩
  rintro _ ⟨J, rfl⟩ hJ
  rw [← not_disjoint_iff_nonempty_inter, disjoint_iUnion_right]
  exact fun h => hJ.ne_empty <| disjoint_self.1 <| h ⟨J, hS.mem_of_prop_insert (PairwiseDisjoint.insert hS.1 fun E hE _ => h ⟨E, hE⟩)⟩

end GaussianFoundations.Places.Kakutani
