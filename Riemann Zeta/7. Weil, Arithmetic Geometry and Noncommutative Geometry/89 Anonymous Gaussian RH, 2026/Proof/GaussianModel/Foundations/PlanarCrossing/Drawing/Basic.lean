-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Classical

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {W W' L L' E E' : Type}

/-- `D.map mate = D`, as used in `Seed.Draw.Bal.mem`, `Seed.Draw.Bal.map`. -/
def Bal (D : Multiset (Port W)) : Prop := D.map mate = D

lemma paired_iff {G : Net W} : Paired G ↔ Bal (allPorts G) := Iff.rfl

section Bal
variable {D I : Multiset (Port W)} {d d' : Port W}

lemma eq_or_eq_mate (h : d'.1 = d.1) : d' = d ∨ d' = mate d := by
  obtain ⟨e, _ | _⟩ := d <;> obtain ⟨e', _ | _⟩ := d' <;> simp_all

lemma Bal.mem (h : Bal D) (hd : d ∈ D) (e : d'.1 = d.1) : d' ∈ D := by
  obtain rfl | rfl := eq_or_eq_mate e
  · exact hd
  · rw [← h]; exact Multiset.mem_map_of_mem _ hd

lemma Bal.add_iff (h : Bal I) : Bal (D + I) ↔ Bal D := by
  unfold Bal at *; rw [Multiset.map_add, h, add_left_inj]

lemma Bal.filter (h : Bal D) (p : W → Prop) : Bal (D.filter fun d => p d.1) := by
  unfold Bal at *
  conv_rhs => rw [← h, Multiset.filter_map]
  rfl

lemma balanced_add_iff (p : W → Prop) (hD : ∀ d ∈ D, ¬ p d.1) (hI : ∀ d ∈ I, p d.1) : Bal (D + I) ↔ Bal D ∧ Bal I := by
  refine ⟨fun h => ?_, fun h => h.2.add_iff.2 h.1⟩
  have := h.filter p
  rw [Multiset.filter_add, Multiset.filter_eq_nil.2 hD, Multiset.filter_eq_self.2 hI, zero_add] at this
  exact ⟨this.add_iff.1 h, this⟩

lemma balanced_both (I : Multiset (Port W)) : Bal (I + I.map mate) := by simp [Bal, add_comm]

/-- `(f d.1, d.2)`, as used in `Seed.Draw.rename_fst`, `Seed.Draw.map_rename_mate`. -/
def ren (f : W → W') (d : Port W) : Port W' := (f d.1, d.2)

@[simp] lemma rename_fst (f : W → W') (d : Port W) : (ren f d).1 = f d.1 := rfl

lemma rename_injective₂ {f : W → W'} (hf : f.Injective) : (ren f).Injective := hf.prodMap Function.injective_id

lemma map_rename_mate (f : W → W') : (D.map (ren f)).map mate = (D.map mate).map (ren f) := by
  simp only [Multiset.map_map]; rfl

lemma Bal.map (h : Bal D) (f : W → W') : Bal (D.map (ren f)) := by rw [Bal, map_rename_mate, h]

lemma balanced_map_iff {f : W → W'} (hf : f.Injective) : Bal (D.map (ren f)) ↔ Bal D := by
  rw [Bal, map_rename_mate]; exact (Multiset.map_injective (rename_injective₂ hf)).eq_iff

end Bal

lemma allPorts_map (f : Port W → Port W') (G : Net W) : allPorts (G.map (List.map f)) = (allPorts G).map f := by
  induction G using Multiset.induction <;> simp [*]

section Turns
variable {φ ψ : Port W → ZMod 2} {a b c : ZMod 2} {u v : List (Port W)} {f g : W → ZMod 2}

/-- Construction for drawing used in `Seed.Draw.flux_nil`, `Seed.Draw.flux_cons`. -/
def flux (f : W → ZMod 2) (v : List (Port W)) : ZMod 2 := (v.map fun d => f d.1).sum

@[simp] lemma flux_nil : flux f [] = 0 := rfl
@[simp] lemma flux_cons (d) : flux f (d :: v) = f d.1 + flux f v := rfl
@[simp] lemma flux_append_eq_add : flux f (u ++ v) = flux f u + flux f v := by simp [flux]
@[simp] lemma flux_reverse_eq : flux f v.reverse = flux f v := by simp [flux]
@[simp] lemma flux_map_mate : flux f (v.map mate) = flux f v := by simp [flux, Function.comp_def]
lemma flux_congr_of_eq (h : ∀ d ∈ v, f d.1 = g d.1) : flux f v = flux g v := congrArg _ (List.map_congr_left h)

lemma turns_append : Turns φ a (u ++ v) c ↔ ∃ b, Turns φ a u b ∧ Turns φ b v c := by
  induction u generalizing a <;> simp [Turns, and_assoc, *]

lemma turns_congr (h : Turns φ a v b) (e : ∀ d ∈ v, ∀ d', d'.1 = d.1 → ψ d' = φ d') : Turns ψ a v b := by
  induction v generalizing a with
  | nil => exact h
  | cons d v ih =>
    rw [List.forall_mem_cons] at e
    exact ⟨(e.1 d rfl).trans h.1, by rw [e.1 (mate d) rfl]; exact ih h.2 e.2⟩

lemma turns_map {φ : Port W' → ZMod 2} (f : W → W') : Turns φ a (v.map (ren f)) b ↔ Turns (φ ∘ ren f) a v b := by
  induction v generalizing a with
  | nil => rfl
  | cons d v ih => exact and_congr Iff.rfl ih

lemma turns_reverse (h : Turns φ a v b) : Turns φ b (v.map mate).reverse a := by
  induction v generalizing a with
  | nil => exact Eq.symm h
  | cons d v ih =>
    rw [List.map_cons, List.reverse_cons, turns_append]
    exact ⟨_, ih h.2, rfl, by rw [mate_mate]; exact h.1⟩

lemma eq_add_flux_of_turns (h : Turns φ a v b) (e : ∀ d ∈ v, f d.1 = φ d + φ (mate d)) : b = a + flux f v := by
  induction v generalizing a with
  | nil => simpa using Eq.symm h
  | cons d v ih =>
    rw [List.forall_mem_cons] at e
    rw [ih h.2 e.2, flux_cons, e.1, h.1]; grind

lemma turns_filter (p : Port W → Bool) (h : Turns φ a v b) (e : ∀ d ∈ v, ¬ p d → φ (mate d) = φ d) :
    Turns φ a (v.filter p) b := by
  induction v generalizing a with
  | nil => exact h
  | cons d v ih =>
    rw [List.forall_mem_cons] at e
    rw [List.filter_cons]; split_ifs with hp
    · exact ⟨h.1, ih h.2 e.2⟩
    · rw [← h.1, ← e.1 hp]; exact ih h.2 e.2

lemma exists_turns (f : W → ZMod 2) (h : (v.map Prod.fst).Nodup) (a : ZMod 2) :
    ∃ ψ, Turns ψ a v (a + flux f v) ∧ ∀ d, f d.1 = ψ d + ψ (mate d) := by
  induction v generalizing a with
  | nil => exact ⟨fun d => if d.2 then f d.1 else 0, by simp [Turns], by rintro ⟨e, _ | _⟩ <;> simp⟩
  | cons d v ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨ψ, h1, h2⟩ := ih h.2 (a + f d.1)
    refine ⟨fun d' => if d'.1 = d.1 then ψ d' + ψ d + a else ψ d', ⟨by grind, ?_⟩, fun d' => ?_⟩
    · convert turns_congr h1 fun d' hd' d'' e => ?_ using 1
      · simp [h2 d]; ring
      · simp [add_assoc]
      · exact ite_eq_right fun e' => h.1 (List.mem_map.2 ⟨d', hd', e.symm.trans e'⟩)
    · simp only [mate_fst, h2 d']; grind

end Turns

/-- `∀ f, IsCycle G f → IsBoundary G f`, as used in `Seed.Draw.flat_glue`, `Seed.Draw.flat_peel`. -/
def Flat (G : Net W) : Prop := ∀ f, IsCycle G f → IsBoundary G f

lemma mem_outerVertex {ls : List L} {d : Port (L ⊕ E)} : d ∈ outerVertex ls ↔ ∃ l ∈ ls, (.inl l, false) = d := by simp [outerVertex]

lemma isDisc_of_map (f : L' ⊕ E' → L ⊕ E) {ls' : List L'} {ls : List L} {G : Net (L' ⊕ E')}
    (hr : (outerVertex ls').map (ren f) = outerVertex ls) (hp : Paired (outerVertex ls' ::ₘ G)) (hl : ∀ l, (.inl l, false) ∉ allPorts G)
    (h : IsDisc ls (G.map (List.map (ren f)))) : IsDisc ls' G := by
  have nd := h.nodup
  rw [allPorts_map] at nd
  have tr (d) (hd : d ∈ allPorts (outerVertex ls' ::ₘ G)) : (d.1, true) ∈ allPorts G := by
    simpa [mem_outerVertex] using Bal.mem hp hd (d' := (d.1, true)) rfl
  have sub (d) (hd : d ∈ allPorts G) : d ∈ allPorts (outerVertex ls' ::ₘ G) := by simp [hd]
  have desc {α : Type} (c : L' ⊕ E' → α) (z : α) : ∃ c' : L ⊕ E → α,
      (∀ d ∈ allPorts (outerVertex ls' ::ₘ G), c' (f d.1) = c d.1) ∧
      ∀ w, (¬ ∃ d ∈ allPorts (outerVertex ls' ::ₘ G), f d.1 = w) → c' w = z := by
    refine ⟨fun w => if h : ∃ d ∈ allPorts (outerVertex ls' ::ₘ G), f d.1 = w then c h.choose.1 else z, fun d hd => ?_,
      fun w hw => dite_eq_right hw⟩
    have ex : ∃ d' ∈ allPorts (outerVertex ls' ::ₘ G), f d'.1 = f d.1 := ⟨d, hd, rfl⟩
    have := Multiset.inj_on_of_nodup_map nd _ (tr _ ex.choose_spec.1) _ (tr _ hd) (Prod.ext ex.choose_spec.2 rfl)
    exact (dite_eq_left ex).trans (congrArg c (Prod.mk.inj this).1)
  refine ⟨hp, nd.of_map _, hl, ⟨fun v hv => ?_, fun c hc d hd d' hd' => ?_⟩, fun g hg => ?_⟩
  · simpa using h.linked.ne _ (Multiset.mem_map_of_mem _ hv)
  · obtain ⟨c', e, -⟩ := desc c False
    rw [← e d (sub _ hd), ← e d' (sub _ hd')]
    have := h.linked.spread c'
    simp only [allPorts_map, Multiset.forall_mem_map_iff, List.forall_mem_map, rename_fst] at this
    refine this (fun v hv d hd d' hd' => ?_) d hd d' hd'
    rw [e d (sub _ (mem_allPorts.2 ⟨v, hv, hd⟩)), e d' (sub _ (mem_allPorts.2 ⟨v, hv, hd'⟩))]
    exact hc v hv d hd d' hd'
  · obtain ⟨g', e, z⟩ := desc g 0
    have pl := h.plane g'
    rw [← hr, ← Multiset.map_cons] at pl
    obtain ⟨φ, h1, h2⟩ := pl ⟨Multiset.forall_mem_map_iff.2 fun v hv => by
        rw [List.map_map, ← hg.even v hv]
        exact congrArg _ (List.map_congr_left fun d hd => e d (mem_allPorts.2 ⟨v, hv, hd⟩)),
      fun d hd => z _ fun ⟨d', hd', e⟩ => hd (by
        rw [allPorts_map]
        exact Multiset.mem_map.2 ⟨(d'.1, d.2), Bal.mem hp hd' rfl, Prod.ext e rfl⟩)⟩
    refine ⟨φ ∘ ren f, fun d hd => ?_, fun v hv => ?_⟩
    · rw [← e d hd]; exact h1 (ren f d) (by rw [allPorts_map]; exact Multiset.mem_map_of_mem _ hd)
    · simpa only [turns_map] using h2 _ (Multiset.mem_map_of_mem _ hv)

end GaussianFoundations.Seed.Draw
