-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Drawing.Basic

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {W T S A L : Type}

lemma finite_card_le (T : Type) [Finite T] (n : ℕ) : {R : Multiset T | R.card ≤ n}.Finite :=
  ((List.finite_length_le T n).image fun l : List T => (l : Multiset T)).subset fun R h =>
    ⟨R.toList, by simpa using h, by simp⟩

/-- `{R ∈ (finite_card_le T G.card).toFinset | R.map π = G}`, as used in `Seed.Draw.mem_fib`, `Seed.Draw.sum_fib`. -/
def fib [Finite T] (π : T → S) (G : Multiset S) : Finset (Multiset T) :=
  {R ∈ (finite_card_le T G.card).toFinset | R.map π = G}

@[simp] lemma mem_fib [Finite T] {π : T → S} {G R} : R ∈ fib π G ↔ R.map π = G := by
  simp only [fib, mem_filter, and_iff_right_iff_imp]; rintro rfl; simp

lemma sum_fib [Fintype T] [CommSemiring A] (π : T → S) (w : T → A) {G : Multiset S} (h : G.Nodup) :
    ∑ R ∈ fib π G, (R.map w).prod = (G.map fun s => ∑ t, if π t = s then w t else 0).prod := by
  induction G using Multiset.induction with
  | empty => rw [show fib π 0 = {0} by ext; simp]; simp
  | cons s G ih =>
    rw [Multiset.nodup_cons] at h
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih h.2, ← sum_filter, sum_mul_sum, ← sum_product']
    refine (sum_bij (fun p _ => p.1 ::ₘ p.2) (fun p hp => ?_) (fun p hp q hq e => ?_) (fun R hR => ?_) (by simp)).symm
    · simp at hp; simp [hp]
    · simp at hp hq
      obtain e' | e' := Multiset.mem_cons.1 (e ▸ Multiset.mem_cons_self p.1 p.2)
      · exact Prod.ext e' (by simpa [e'] using e)
      · exact (h.1 (hq.2 ▸ hp.1 ▸ Multiset.mem_map_of_mem π e')).elim
    · obtain ⟨t, ht, e1, e2⟩ := (Multiset.map_eq_cons ..).2 (mem_fib.1 hR)
      exact ⟨(t, R.erase t), by simp [e1, e2], Multiset.cons_erase ht⟩

/-- `AddMonoidAlgebra Series (Multiset (Port W))`, as used in `Seed.Draw.mon_add`, `Seed.Draw.mon_mem`. -/
abbrev Arr (W : Type) := AddMonoidAlgebra Series (Multiset (Port W))

/-- `AddMonoidAlgebra.single D 1`, as used in `Seed.Draw.mon_add`, `Seed.Draw.mon_mem`. -/
def mon (D : Multiset (Port W)) : Arr W := AddMonoidAlgebra.single D 1

lemma mon_zero : mon (0 : Multiset (Port W)) = 1 := rfl

lemma mon_add (D D' : Multiset (Port W)) : mon (D + D') = mon D * mon D' := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

/-- Construction for sums used in `Seed.Draw.close_mon`, `Seed.Draw.eqv_prod`. -/
def close : Arr W →ₗ[Series] Series := (AddMonoidAlgebra.basis _ Series).constr ℕ fun D => if Bal D then 1 else 0

lemma close_mon (D : Multiset (Port W)) : close (mon D) = if Bal D then 1 else 0 := by
  rw [mon, ← AddMonoidAlgebra.basis_apply, close, Module.Basis.constr_basis]

/-- `.span Series (mon '' {D | ∀ d ∈ D, d.1 ∉ X})`, as used in `Seed.Draw.mon_mem`, `Seed.Draw.off_mul`. -/
def Off (X : Set W) : Submodule Series (Arr W) := .span Series (mon '' {D | ∀ d ∈ D, d.1 ∉ X})

variable {X Y : Set W} {a b c : Arr W}

lemma mon_mem {D : Multiset (Port W)} (h : ∀ d ∈ D, d.1 ∉ X) : mon D ∈ Off X := Submodule.subset_span ⟨D, h, rfl⟩

lemma off_mul (ha : a ∈ Off X) (hb : b ∈ Off X) : a * b ∈ Off X := by
  have := Submodule.mul_mem_mul ha hb
  rw [Off, Submodule.span_mul_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨D, h, rfl⟩, _, ⟨D', h', rfl⟩, rfl⟩
  simp only [← mon_add]
  exact mon_mem fun d hd => (Multiset.mem_add.1 hd).elim (h d) (h' d)

lemma off_prod {G : Multiset T} {f : T → Arr W} (h : ∀ t ∈ G, f t ∈ Off X) : (G.map f).prod ∈ Off X :=
  Multiset.prod_induction (· ∈ Off X) _ (fun _ _ => off_mul) (mon_mem (D := 0) (by simp))
    (Multiset.forall_mem_map_iff.2 h)

/-- `∀ r ∈ Off X, close (a * r) = close (b * r)`, as used in `Seed.Draw.Eqv.mul`, `Seed.Draw.Eqv.mono`. -/
def Eqv (X : Set W) (a b : Arr W) : Prop := ∀ r ∈ Off X, close (a * r) = close (b * r)

lemma eqv_of_mon (h : ∀ D : Multiset (Port W), (∀ d ∈ D, d.1 ∉ X) → close (a * mon D) = close (b * mon D)) :
    Eqv X a b := fun r hr => by
  induction hr using Submodule.span_induction with
  | mem _ h' => obtain ⟨D, hD, rfl⟩ := h'; exact h D hD
  | zero => simp
  | add x y _ _ hx hy => simp only [mul_add, map_add, hx, hy]
  | smul s x _ hx => simp only [mul_smul_comm, map_smul, hx]

lemma Eqv.trans (h : Eqv X a b) (h' : Eqv X b c) : Eqv X a c := fun r hr => (h r hr).trans (h' r hr)

lemma Eqv.mono (h : Eqv X a b) (s : X ⊆ Y) : Eqv Y a b := fun r hr =>
  h r (Submodule.span_mono (Set.image_mono (by intro D h d hd hX; exact h d hd (s hX))) hr)

lemma Eqv.mul (h : Eqv X a b) (hc : c ∈ Off X) : Eqv X (c * a) (c * b) := fun r hr => by
  simpa only [mul_assoc, mul_left_comm c] using h _ (off_mul hc hr)

lemma eqv_prod {G : Multiset T} (nd : G.Nodup) {X : T → Set W} {a b : T → Arr W} (h : ∀ t, Eqv (X t) (a t) (b t))
    (ha : ∀ t t', t' ≠ t → a t' ∈ Off (X t)) (hb : ∀ t t', b t' ∈ Off (X t)) {r : Arr W} (hr : ∀ t, r ∈ Off (X t)) :
    close ((G.map a).prod * r) = close ((G.map b).prod * r) := by
  induction G using Multiset.induction generalizing r with
  | empty => rfl
  | cons t G ih =>
    rw [Multiset.nodup_cons] at nd
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_assoc]
    rw [h t _ (off_mul (off_prod fun t' ht' => ha t t' fun e => nd.1 (e ▸ ht')) (hr t)), mul_left_comm (b t),
      ih nd.2 fun t' => off_mul (hb t' t) (hr t'), mul_left_comm (b t)]

lemma finite_of_good {S : Box L} {ls M} (h : S.Good ls M) : (S.diagrams ls).Finite :=
  (finite_card_le _ M).subset fun R hR => (h R hR).1

lemma nodup_of_good {S : Box L} {ls M} (h : S.Good ls M) {G} (hG : G ∈ S.diagrams ls) : G.Nodup := by
  have h := (h G hG).2
  rw [Multiset.nodup_iff_ne_cons_cons]
  rintro s G rfl
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (h.linked.ne (S.ports s) (by simp))
  have := h.nodup
  simp only [Multiset.map_cons, allPorts_cons] at this
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 this).2.2 hd (Multiset.mem_add.2 (.inl hd))

/-- Predicate for sums used in `Seed.Draw.Covers.mem`, `Seed.Draw.Covers.good`. -/
def Covers (P : Box (ℕ × ℕ)) (S : Box ℕ) (π : P.Tile → S.Tile) : Prop :=
  ∃ f : P.Edge → S.Edge, ∀ t, (P.ports t).map (ren (Sum.map Prod.fst f)) = S.ports (π t)

lemma map_ren_rim {E E' : Type} (f : E → E') (ls : List (ℕ × ℕ)) :
    (outerVertex ls).map (ren (Sum.map Prod.fst f)) = outerVertex (ls.map Prod.fst) := by
  simp [outerVertex, ren, Function.comp_def]

lemma legWords_fst (b x) : (legWords b x).map Prod.fst = List.range b := by simp [legWords, Function.comp_def]

namespace Covers
variable {P : Box (ℕ × ℕ)} {S : Box ℕ} {π : P.Tile → S.Tile} {b M : ℕ}

lemma mem (h : Covers P S π) {ls R} (hR : R ∈ P.diagrams ls) : R.map π ∈ S.diagrams (ls.map Prod.fst) := by
  obtain ⟨f, h⟩ := h
  have := Bal.map hR (Sum.map Prod.fst f)
  rw [← allPorts_map] at this
  change Bal _
  simpa only [Multiset.map_cons, map_ren_rim, Multiset.map_map, Function.comp_def, h] using this

lemma good (h : Covers P S π) (hS : S.Good (List.range b) M) (x) : P.Good (legWords b x) M := fun R hR => by
  rw [← legWords_fst b x] at hS
  have := hS _ (h.mem hR)
  obtain ⟨f, h⟩ := h
  refine ⟨by simpa using this.1, isDisc_of_map _ (map_ren_rim f _) hR (fun l => by simp [mem_allPorts, P.legs]) ?_⟩
  simpa only [Multiset.map_map, Function.comp_def, h] using this.2

lemma tight (h : Covers P S π) (hS : S.Tight id b) : P.Tight Prod.fst b := fun ls R hR => by
  simpa only [List.map_id] using hS _ _ (h.mem hR)

lemma total (h : Covers P S π) (hS : S.Good (List.range b) M) (x) (w : P.Tile → Series) {ρ : (ℕ × ℕ) ⊕ P.Edge → W}
    (hρ : ρ.Injective) {Z : S.Tile → Arr W}
    (hZ : ∀ s, Z s = ∑ t, if π t = s then w t • mon ((P.ports t).map (ren ρ) : List _) else 0) :
    P.total (legWords b x) w = ∑ G ∈ (finite_of_good hS).toFinset,
      close ((G.map Z).prod * mon ((outerVertex (legWords b x)).map (ren ρ) : List _)) := by
  obtain rfl := funext hZ
  rw [Box.total, finsum_mem_eq_finite_toFinset_sum _ (finite_of_good (h.good hS x)),
    ← sum_fiberwise_of_maps_to (g := Multiset.map π) (t := (finite_of_good hS).toFinset)
      fun R hR => by simpa [legWords_fst] using h.mem ((Set.Finite.mem_toFinset _).1 hR)]
  refine sum_congr rfl fun G hG => ?_
  have pr (R : Multiset P.Tile) : (R.map fun t => w t • mon ((P.ports t).map (ren ρ) : List _)).prod =
      (R.map w).prod • mon ((allPorts (R.map P.ports)).map (ren ρ)) := by
    induction R using Multiset.induction with
    | empty => simp [mon_zero]
    | cons t R ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, allPorts_cons, Multiset.map_add, mon_add,
        smul_mul_smul_comm, Multiset.map_coe]
  have e := sum_fib (A := Arr W) π (fun t => w t • mon (Multiset.ofList ((P.ports t).map (ren ρ))))
    (nodup_of_good hS ((Set.Finite.mem_toFinset _).1 hG))
  rw [← e, sum_mul, map_sum]
  simp only [pr, smul_mul_assoc, map_smul, ← mon_add, close_mon]
  simp only [← Multiset.map_coe, ← Multiset.map_add, balanced_map_iff hρ, smul_eq_mul, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext R
  simp [Box.diagrams, paired_iff, add_comm, and_comm]

end Covers

end GaussianFoundations.Seed.Draw
