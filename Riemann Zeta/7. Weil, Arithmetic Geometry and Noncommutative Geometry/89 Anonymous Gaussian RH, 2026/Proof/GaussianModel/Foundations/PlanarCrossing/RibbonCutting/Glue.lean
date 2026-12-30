-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Division.Defs

open Classical

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division

variable {W W' L E : Type}

/-- `D.map mate = D`, as used in `Seed.Narrow.Bal.map`, `Seed.Narrow.paired_iff`. -/
def Bal (D : Multiset (Port W)) : Prop := D.map mate = D

lemma paired_iff {G : Net W} : Paired G ↔ Bal (allPorts G) := Iff.rfl

lemma Bal.add_iff {A B : Multiset (Port W)} (h : Bal B) : Bal (A + B) ↔ Bal A := by
  unfold Bal at *; rw [Multiset.map_add, h, add_left_inj]

/-- `(f d.1, d.2)`, as used in `Seed.Narrow.loose_recode`, `Seed.Narrow.recode_recode`. -/
def recode (f : W → W') (d : Port W) : Port W' := (f d.1, d.2)

lemma Bal.map {D : Multiset (Port W)} (h : Bal D) (f : W → W') : Bal (D.map (recode f)) := by
  unfold Bal at *
  conv_rhs => rw [← h]
  simp only [Multiset.map_map]; rfl

lemma recode_recode {D : Multiset (Port W)} {f : W → W'} {g : W' → W} (h : ∀ d ∈ D, g (f d.1) = d.1) :
    (D.map (recode f)).map (recode g) = D := by
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun d hd => by simp [recode, h d hd]).trans (Multiset.map_id D)

lemma allPorts_recode {α : Type} (Y : Multiset α) (v : α → List (Port W)) (f : W → W') :
    allPorts (Y.map fun y => (v y).map (recode f)) = (allPorts (Y.map v)).map (recode f) := by
  induction Y using Multiset.induction <;> simp_all

lemma loose_recode {G : Net W} {G' : Net W'} {f : W → W'} (h : allPorts G' = (allPorts G).map (recode f)) :
    (loose G').card ≤ (loose G).card := by
  simp only [loose, h, Multiset.filter_map, Multiset.card_map]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun d h h' => h (Multiset.mem_map_of_mem _ h'))

lemma mem_loose {G : Net W} {d} : d ∈ loose G ↔ d ∈ allPorts G ∧ mate d ∉ allPorts G := Multiset.mem_filter

lemma loose_le (G : Net W) : loose G ≤ allPorts G := Multiset.filter_le ..

lemma exists_inner {G : Net W} (h : (allPorts G).Nodup) : ∃ B, Bal B ∧ allPorts G = loose G + B := by
  refine ⟨(allPorts G).filter fun d => mate d ∈ allPorts G, ?_, ?_⟩
  · refine (((h.filter _).map mate_injective).ext (h.filter _)).2 fun d => ?_
    conv_lhs => rw [← mate_mate d]
    rw [Multiset.mem_map_of_injective mate_injective]
    simp [and_comm]
  · rw [add_comm, loose]; convert (Multiset.filter_add_not _ _).symm

/-- Structure for glue with fields including `p`, `ports`, `ok`, `f`. See `Seed.Narrow.Setup.erase`. -/
structure Setup (L E : Type) where
  /-- Field of `Setup` used by `Seed.Narrow.Setup.nodup_net`, `Seed.Narrow.Setup.paired_erase`. -/
  p : Par
  /-- Field of `Setup` used by `Seed.Narrow.Setup.erase`, `Seed.Narrow.Setup.bal_iff`. -/
  ports : ℕ → List (Port (L ⊕ E))
  /-- Field of `Setup` used by `Seed.Narrow.Setup.bal_iff`, `Seed.Narrow.Setup.nodup_net`. -/
  ok : ℕ → Prop
  /-- Field of `Setup` used by `Seed.Narrow.Setup.net`, `Seed.Narrow.Setup.outside`. -/
  f : L ⊕ E × ℕ × ℕ → ℕ
  /-- Field of `Setup` with values in `ℕ → L ⊕ E × ℕ × ℕ`. -/
  g : ℕ → L ⊕ E × ℕ × ℕ
  inv : ∀ y, ok (p.vert y) → ∀ d ∈ p.labelledPorts ports y, g (f d.1) = d.1
  inv_leg : ∀ l, g (f (.inl l)) = .inl l
  deg : ∀ v, (ports v).length ≤ 3
  legs : ∀ v l, (.inl l, false) ∉ ports v
  lt : ∀ v, ok v → v < 2 ^ p.a

namespace Setup

variable (Z : Setup L E) {ls : List L} {γ : ℕ} {Y : Multiset ℕ}

/-- Construction for glue used in `Seed.Narrow.Setup.nodup_net`, `Seed.Narrow.Setup.bal_iff`. -/
def net (Y : Multiset ℕ) : Net ℕ := Y.map fun y => (Z.p.labelledPorts Z.ports y).map (recode Z.f)

/-- `(Multiset.ofList (outerVertex ls)).map (recode Z.f)`, as used in `Seed.Narrow.Setup.bal_iff`, `Seed.Narrow.Framed.outside_eq`. -/
def outside (ls : List L) : Multiset (Port ℕ) := (Multiset.ofList (outerVertex ls)).map (recode Z.f)

/-- Conditions for glue with fields `passes`, `card`, `ok`, `nodup`. See `Seed.Narrow.RibbonCuttingDef1.sound`. -/
structure Sound (X : Finset ℕ) : Prop where
  passes : Z.p.Passes Z.ports X
  card : X.card ≤ Z.p.Q
  ok : ∀ y ∈ X, Z.ok (Z.p.vert y)
  nodup : (allPorts (Z.net X.val)).Nodup

/-- Construction for glue used in `Seed.Narrow.Setup.Tame.onSurface`, `Seed.Narrow.RibbonCuttingDef1.bijOn`. -/
def graphs (ls : List L) : Set (Multiset ℕ) := {G | (∀ v ∈ G, Z.ok v) ∧ Paired (outerVertex ls ::ₘ G.map Z.ports)}

/-- Predicate for glue used in `Seed.Narrow.Setup.Tame.onSurface`, `Seed.Narrow.RibbonCuttingDef1.bijOn`. -/
def Tame (ls : List L) (γ : ℕ) : Prop :=
  ∀ G ∈ Z.graphs ls, (allPorts (G.map Z.ports)).Nodup ∧ Handles γ (G.map Z.ports) ∧
    ∀ G' ≤ G, Paired (G'.map Z.ports) → G' = 0

lemma erase (Y : Multiset ℕ) : allPorts ((Y.map Z.p.vert).map Z.ports) =
    (allPorts (Y.map (Z.p.labelledPorts Z.ports))).map (recode (Sum.map id Prod.fst)) := by
  rw [← allPorts_recode, Multiset.map_map]
  congr 2; funext y
  refine List.ext_getElem (by simp [Par.labelledPorts]) fun j h h' => ?_
  simp [Par.labelledPorts, recode, Function.comp_def]
  exact Prod.ext (by cases ((Z.ports (Z.p.vert y))[j]).1 <;> rfl) rfl

lemma bal_iff (h : ∀ y ∈ Y, Z.ok (Z.p.vert y)) :
    Bal (Z.outside ls + allPorts (Z.net Y)) ↔ Paired (outerVertex ls ::ₘ Y.map (Z.p.labelledPorts Z.ports)) := by
  rw [net, allPorts_recode, outside, ← Multiset.map_add, ← allPorts_cons, paired_iff]
  refine ⟨fun H => ?_, fun H => H.map _⟩
  have := H.map Z.g
  rwa [recode_recode] at this
  intro d hd
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  rcases Multiset.mem_cons.1 hv with rfl | hv
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hd; exact Z.inv_leg l
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hv; exact Z.inv y (h y hy) d hd

lemma paired_erase (h : Paired (outerVertex ls ::ₘ Y.map (Z.p.labelledPorts Z.ports))) :
    Paired (outerVertex ls ::ₘ (Y.map Z.p.vert).map Z.ports) := by
  have := Bal.map h (Sum.map id Prod.fst)
  rw [paired_iff, allPorts_cons, erase]
  simpa [outerVertex, Function.comp_def, recode] using this

lemma nodup_net (h : ∀ y ∈ Y, Z.ok (Z.p.vert y)) (H : (allPorts ((Y.map Z.p.vert).map Z.ports)).Nodup) :
    (allPorts (Z.net Y)).Nodup := by
  rw [erase] at H
  refine .of_map (recode Z.g) ?_
  rw [net, allPorts_recode, recode_recode]
  · exact H.of_map
  intro d hd
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hv
  exact Z.inv y (h y hy) d hd

lemma card_loose (Y : Multiset ℕ) : (loose (Z.net Y)).card ≤ (loose (Y.map (Z.p.labelledPorts Z.ports))).card :=
  loose_recode (allPorts_recode ..)

lemma card_loose_le (Y : Multiset ℕ) : (loose (Z.net Y)).card ≤ 3 * Y.card := by
  refine (Multiset.card_le_card (loose_le _)).trans ?_
  induction Y using Multiset.induction with
  | empty => simp [net]
  | cons y Y ih =>
    have := Z.deg (Z.p.vert y)
    simp [net, Par.labelledPorts] at ih ⊢; omega

variable {Z}

lemma Tame.onSurface (h : Z.Tame ls γ) {G} (hG : G ∈ Z.graphs ls) :
    ∃ G' : Finset ℕ, G'.val = G ∧ OnSurface Z.ports G' ls γ := by
  obtain ⟨h1, h2, h3⟩ := h G hG
  refine ⟨⟨G, Multiset.nodup_iff_ne_cons_cons.2 ?_⟩, rfl, fun v _ => Z.deg v, fun v _ => Z.legs v, h1, hG.2, h2⟩
  rintro v G rfl
  cases e : Z.ports v with
  | nil => simpa using h3 {v} (by simp) (by simp [Paired, allPorts, e])
  | cons d l =>
    simp only [Multiset.map_cons, allPorts_cons, Multiset.nodup_add, Multiset.disjoint_left] at h1
    obtain ⟨-, -, h1⟩ := h1
    exact @h1 d (by simp [e]) (by simp [e])

end Setup

/-- Structure for glue with fields including `valid`, `piece`, `report`, `bij`. See `Seed.Narrow.RibbonCuttingDef1.sound`. -/
structure RibbonCuttingDef1 (Z : Setup L E) where
  /-- Field of `RibbonCuttingDef1` used by `Seed.Narrow.RibbonCuttingDef1.sound`, `Seed.Narrow.RibbonCuttingDef1.inner`. -/
  valid : ℕ → Prop
  /-- Field of `RibbonCuttingDef1` used by `Seed.Narrow.RibbonCuttingDef1.sound`, `Seed.Narrow.RibbonCuttingDef1.passes`. -/
  piece : ℕ → Finset ℕ
  /-- Field of `RibbonCuttingDef1` used by `Seed.Narrow.RibbonCuttingDef1.report_ne`, `Seed.Narrow.RibbonCuttingDef1.sum_report`. -/
  report : ℕ → List (Port ℕ)
  bij : Set.BijOn piece {a | valid a} {X | Z.Sound X}
  report_eq : ∀ a, valid a → (report a : Multiset _) = loose (Z.net (piece a).val)

namespace RibbonCuttingDef1

variable {Z : Setup L E} (I : RibbonCuttingDef1 Z) {ls : List L} {γ : ℕ} {R : Finset ℕ}

/-- Construction for glue used in `Seed.Narrow.RibbonCuttingDef1.mem_complete`, `Seed.Narrow.RibbonCuttingDef1.bijOn`. -/
def complete (ls : List L) : Set (Finset ℕ) :=
  {R | (∀ a ∈ R, I.valid a) ∧ Bal (Z.outside ls + allPorts (R.val.map I.report))}

/-- `(R.val.map I.piece).bind Finset.val`, as used in `Seed.Narrow.RibbonCuttingDef1.ok_labelled`, `Seed.Narrow.RibbonCuttingDef1.inner`. -/
def labelled (R : Finset ℕ) : Multiset ℕ := (R.val.map I.piece).bind Finset.val

/-- `(I.labelled R).map Z.p.vert`, as used in `Seed.Narrow.RibbonCuttingDef1.graph_mem`, `Seed.Narrow.RibbonCuttingDef1.bijOn`. -/
def graph (R : Finset ℕ) : Multiset ℕ := (I.labelled R).map Z.p.vert

variable {I}

lemma sound {a} (h : I.valid a) : Z.Sound (I.piece a) := I.bij.mapsTo h

lemma ok_labelled (h : ∀ a ∈ R, I.valid a) : ∀ y ∈ I.labelled R, Z.ok (Z.p.vert y) := by
  intro y hy
  obtain ⟨a, ha, hy⟩ : ∃ a ∈ R, y ∈ I.piece a := by simpa [labelled] using hy
  exact (sound (h a ha)).ok y hy

lemma inner (h : ∀ a ∈ R, I.valid a) :
    ∃ B, Bal B ∧ allPorts (Z.net (I.labelled R)) = allPorts (R.val.map I.report) + B := by
  induction R using Finset.cons_induction with
  | empty => exact ⟨0, rfl, rfl⟩
  | cons a R ha ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨B, hB, e⟩ := ih h.2
    obtain ⟨B', hB', e'⟩ := exists_inner (sound h.1).nodup
    refine ⟨B + B', hB'.add_iff.2 hB, ?_⟩
    have : Z.net (I.labelled (R.cons a ha)) = Z.net (I.piece a).val + Z.net (I.labelled R) := by
      simp only [labelled, Finset.cons_val, Multiset.map_cons, Multiset.cons_bind, Setup.net, Multiset.map_add]
    rw [this, allPorts_add, e, e', Finset.cons_val, Multiset.map_cons, allPorts_cons, I.report_eq a h.1]
    abel

lemma mem_complete : R ∈ I.complete ls ↔
    (∀ a ∈ R, I.valid a) ∧ Paired (outerVertex ls ::ₘ (I.labelled R).map (Z.p.labelledPorts Z.ports)) := by
  refine and_congr_right fun h => ?_
  obtain ⟨B, hB, e⟩ := inner h
  rw [← Z.bal_iff (ok_labelled h), e, ← add_assoc, hB.add_iff]

lemma graph_mem (h : R ∈ I.complete ls) : I.graph R ∈ Z.graphs ls :=
  ⟨Multiset.forall_mem_map_iff.2 (ok_labelled h.1), Z.paired_erase (mem_complete.1 h).2⟩

lemma passes (h : R ∈ I.complete ls) : ∀ X ∈ R.val.map I.piece, Z.p.Passes Z.ports X :=
  Multiset.forall_mem_map_iff.2 fun a ha => (sound (h.1 a ha)).passes

theorem bijOn (hP : PiecesClaim) (hZ : Z.Tame ls γ) : Set.BijOn I.graph (I.complete ls) (Z.graphs ls) := by
  refine ⟨fun _ => graph_mem, ?_, fun G hG => ?_⟩
  · suffices ∀ R ∈ I.complete ls, ∀ R' ∈ I.complete ls, I.graph R = I.graph R' → R ⊆ R' from
      fun R h R' h' e => (this R h R' h' e).antisymm (this R' h' R h e.symm)
    intro R h R' h' e a ha
    obtain ⟨G, eG, hG⟩ := hZ.onSurface (graph_mem h)
    obtain ⟨H, hH, -⟩ := hP _ _ Z.p _ _ _ _ hG fun v hv => Z.lt v ((graph_mem h).1 v (eG ▸ hv))
    have e1 := (hH _).1 ⟨passes h, eG.symm, (mem_complete.1 h).2⟩
    have e2 := (hH _).1 ⟨passes h', (eG.trans e).symm, (mem_complete.1 h').2⟩
    have : I.piece a ∈ R'.val.map I.piece := by rw [e2, ← e1]; exact Multiset.mem_map_of_mem _ ha
    obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 this
    exact I.bij.injOn (h'.1 b hb) (h.1 a ha) e ▸ hb
  obtain ⟨G, rfl, hS⟩ := hZ.onSurface hG
  obtain ⟨H, hH, hQ, -⟩ := hP _ _ Z.p _ _ _ _ hS fun v hv => Z.lt v (hG.1 v hv)
  obtain ⟨h1, h2, h3⟩ := (hH _).2 rfl
  have ok : ∀ y ∈ H.val.bind Finset.val, Z.ok (Z.p.vert y) := Multiset.forall_mem_map_iff.1 (h2 ▸ hG.1)
  have nd := Z.nodup_net ok (h2 ▸ hS.nodup)
  have : ∀ X ∈ H, Z.Sound X := fun X hX => by
    refine ⟨h1 X hX, (hQ X hX).1, fun y hy => ok y (Multiset.mem_bind.2 ⟨X, hX, hy⟩), ?_⟩
    obtain ⟨H', e⟩ := Multiset.exists_cons_of_mem hX
    rw [e, Multiset.cons_bind, Setup.net, Multiset.map_add, allPorts_add] at nd
    exact (Multiset.nodup_add.1 nd).1
  obtain ⟨R, hR, rfl⟩ := Finset.subset_set_image_iff.1 fun X hX => I.bij.surjOn (this X hX)
  rw [Finset.image_val_of_injOn (I.bij.injOn.mono hR)] at h2 h3
  exact ⟨R, mem_complete.2 ⟨fun a ha => hR ha, h3⟩, h2⟩

lemma report_ne (hZ : Z.Tame ls γ) (h : R ∈ I.complete ls) {a} (ha : a ∈ R) : I.report a ≠ [] := by
  intro e
  have hX := sound (h.1 a ha)
  obtain ⟨B, hB, e'⟩ := exists_inner hX.nodup
  rw [← I.report_eq a (h.1 a ha), e] at e'
  have := Z.paired_erase ((Z.bal_iff (ls := []) (Y := (I.piece a).val) hX.ok).1
    (by simpa [e', Setup.outside, outerVertex] using hB))
  have := (hZ _ (graph_mem h)).2.2 ((I.piece a).val.map Z.p.vert)
    (Multiset.map_le_map (Multiset.le_bind _ (Multiset.mem_map_of_mem _ ha))) (by simpa [Paired, outerVertex] using this)
  exact hX.passes.nonempty.ne_empty (by simpa using this)

lemma eq_of_report (hZ : Z.Tame ls γ) (h : R ∈ I.complete ls) {a b d} (ha : a ∈ R) (hb : b ∈ R)
    (da : d ∈ I.report a) (db : d ∈ I.report b) : a = b := by
  have nd := Z.nodup_net (ok_labelled h.1) (hZ _ (graph_mem h)).1
  obtain ⟨B, -, e⟩ := inner h.1
  obtain ⟨R', e'⟩ := Multiset.exists_cons_of_mem ha
  rw [e, e', Multiset.map_cons, allPorts_cons] at nd
  rcases Multiset.mem_cons.1 (e' ▸ show b ∈ R.val from hb) with rfl | hb
  · rfl
  exact (Multiset.disjoint_left.1 (Multiset.nodup_add.1 (Multiset.nodup_add.1 nd).1).2.2 da
    (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ hb, db⟩)).elim

lemma sum_report (hP : PiecesClaim) (hZ : Z.Tame ls γ) (h : R ∈ I.complete ls) :
    2 ^ Z.p.k * ∑ a ∈ R, (I.report a).length ≤ 2 * (I.graph R).card + γ * Z.p.Q + 2 ^ Z.p.k * ls.length := by
  obtain ⟨G, eG, hG⟩ := hZ.onSurface (graph_mem h)
  obtain ⟨H, hH, -, hc⟩ := hP _ _ Z.p _ _ _ _ hG fun v hv => Z.lt v ((graph_mem h).1 v (eG ▸ hv))
  have e := (hH _).1 ⟨passes h, eG.symm, (mem_complete.1 h).2⟩
  rw [← eG]
  refine le_trans (Nat.mul_le_mul_left _ ?_) hc
  rw [Finset.sum_eq_multiset_sum H, ← e, Multiset.map_map]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← Multiset.coe_card, I.report_eq a (h.1 a ha)]
  exact Z.card_loose _

end RibbonCuttingDef1

end GaussianFoundations.Seed.Narrow
