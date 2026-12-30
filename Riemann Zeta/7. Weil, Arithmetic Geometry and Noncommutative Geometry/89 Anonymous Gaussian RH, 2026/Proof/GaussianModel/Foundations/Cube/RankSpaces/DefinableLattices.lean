-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.RankSpaces.Basic

noncomputable section
namespace GaussianFoundations.Cube.Space
open Matrix Space.Order
variable {Λ : Type} [Ring Λ] {ι ι' κ κ' μ μ' Ω : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype μ']

namespace Order
variable {o : Order Λ} {p m : Matrix ι κ Λ} {s : Matrix μ κ Λ} {p' : Matrix ι' κ' Λ} {s' : Matrix μ' κ' Λ}

omit [Fintype ι] [Fintype μ] in
theorem open_rows : o.Open (fromRows p s) ↔ o.Thick (o.cut p s) ∧ o.Thick (o.cut s p) := by
  refine ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, hz, fun y hy => ?_⟩, z, hz, fun y hy => ?_⟩, fun h => (h.1.thick_directSum h.2).mono fun y hy => ?_⟩
  · obtain ⟨x, hx, e⟩ := mem_span.1 (h (Sum.elim y 0) (by simp [hy]))
    exact mem_cut.2 ⟨x, hx, by simpa [funext_iff, and_comm] using e⟩
  · obtain ⟨x, hx, e⟩ := mem_span.1 (h (Sum.elim 0 y) (by simp [hy]))
    exact mem_cut.2 ⟨x, hx, by simpa [funext_iff] using e⟩
  · simp only [mem_directSumSubgroup, mem_cut] at hy
    obtain ⟨⟨x, h⟩, x', h'⟩ := hy
    exact mem_span.2 ⟨x + x', fun k => add_mem (h.1 k) (h'.1 k), by rw [act_fromRows]; simp [h, h']⟩

omit [Fintype μ] in
omit [Fintype ι] in
theorem Thick.open (h : o.Thick (o.cut s p)) : o.Open s :=
  h.mono fun _ hy => mem_span.2 ((mem_cut.1 hy).imp fun _ h => ⟨h.1, h.2.2⟩)

omit [Fintype ι] in
theorem Open.of_mul {a : Matrix κ κ' Λ} (ha : ∀ i j, a i j ∈ o.O) (h : o.Open (m * a)) : o.Open m :=
  Thick.mono h fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_span.1 hy
    exact mem_span.2 ⟨act a x, fun i => sum_mem fun k _ => o.smul_mem (ha i k) (hx k), by simp⟩

omit [Fintype ι] [Fintype ι'] in
theorem Open.reindex (h : o.Open m) (e : ι' ≃ ι) (e' : κ' ≃ κ) : o.Open (m.submatrix e e') := by
  obtain ⟨z, hz, h⟩ := h
  refine ⟨z, hz, fun y hy => ?_⟩
  obtain ⟨x, hx, h⟩ := mem_span.1 (h (y ∘ e.symm) fun _ => hy _)
  exact mem_span.2 ⟨x ∘ e', fun _ => hx _, funext fun i => by simpa [act_apply, ← e'.sum_comp] using congrFun h (e i)⟩

omit [Fintype μ] [Fintype μ'] in
omit [Fintype ι'] in
theorem thick_push (h : o.Thick (o.cut s p)) (h' : o.Thick (o.cut s' p')) (f : Matrix ι' ι Λ) :
    o.Thick (o.cut (fromBlocks s 0 0 s') (fromCols (f * p) p')) :=
  (h.thick_directSum h').mono fun y hy => by
    simp only [mem_directSumSubgroup, mem_cut] at hy ⊢
    obtain ⟨⟨x, h⟩, x', h'⟩ := hy; exact ⟨Sum.elim x x', by simp [h, h']⟩

omit [Fintype μ] in
omit [Fintype ι'] [Fintype μ'] in
theorem thick_pull (h : o.Thick (o.cut s p)) (h' : o.Thick (o.cut s' p')) (t : o.Thick (o.cut p' s')) (f : Matrix ι' ι Λ) :
    o.Thick (o.cut (fromRows (fromCols (f * p) p') (fromBlocks s 0 0 s')) (fromCols p 0)) :=
  (t.thick_directSum (h.thick_directSum h')).mono fun y hy => by
    simp only [mem_directSumSubgroup, mem_cut] at hy ⊢
    obtain ⟨⟨w, g⟩, ⟨x, h⟩, x', h'⟩ := hy
    exact ⟨Sum.elim x (w + x'), by simp [h, h', g, add_mem]⟩

end Order

/-- Predicate for definable lattices used in `Cube.Space.Def.bot`, `Cube.Space.Def.map`. -/
def Def (o : Ω → Order Λ) (S : Subring Λ) (X : Ω → AddSubgroup (ι → Univ Λ)) : Prop :=
  ∃ (μ κ : Type) (_ : Fintype μ) (_ : Fintype κ) (p : Matrix ι κ Λ) (s : Matrix μ κ Λ),
    (∀ i j, p i j ∈ S) ∧ (∀ i j, s i j ∈ S) ∧ ∀ ω, (o ω).Thick ((o ω).cut s p) ∧ X ω = (o ω).cut p s

namespace Def
variable {o : Ω → Order Λ} {S : Subring Λ} {X X' : Ω → AddSubgroup (ι → Univ Λ)} {Y : Ω → AddSubgroup (ι' → Univ Λ)}
  {f : Matrix ι' ι Λ}

omit [Fintype ι'] in
theorem span (hf : ∀ i j, f i j ∈ S) : Def o S fun ω => (o ω).span f :=
  ⟨Empty, ι, inferInstance, inferInstance, f, 0, hf, by simp, fun ω =>
    ⟨⟨1, one_mem _, fun y _ => by rw [Subsingleton.elim (_ • y) 0]; exact zero_mem _⟩, rfl⟩⟩

omit [Fintype ι] in
theorem bot : Def o S fun _ => (⊥ : AddSubgroup (ι → Univ Λ)) := by
  convert span (o := o) (S := S) (f := (0 : Matrix ι Empty Λ)) (by simp); ext; simp [mem_span, eq_comm]

omit [Fintype ι'] in
theorem push (h : Def o S X) (h' : Def o S Y) (hf : ∀ i j, f i j ∈ S) : Def o S fun ω => (X ω).map (act f) ⊔ Y ω := by
  obtain ⟨μ, κ, _, _, p, s, hp, hs, h⟩ := h; obtain ⟨μ', κ', _, _, p', s', hp', hs', h'⟩ := h'
  have : ∀ i j, (f * p) i j ∈ S := fun i j => sum_mem fun k _ => mul_mem (hf _ _) (hp _ _)
  exact ⟨_, _, inferInstance, inferInstance, fromCols (f * p) p', fromBlocks s 0 0 s', by simp [this, hp'], by simp [hs, hs'],
    fun ω => ⟨thick_push (h ω).1 (h' ω).1 f, by rw [← cut_push, ← (h ω).2, ← (h' ω).2]⟩⟩

theorem pull (h : Def o S X) (h' : Def o S Y) (t : ∀ ω, (o ω).Thick (Y ω)) (hf : ∀ i j, f i j ∈ S) :
    Def o S fun ω => X ω ⊓ (Y ω).comap (act f) := by
  obtain ⟨μ, κ, _, _, p, s, hp, hs, h⟩ := h; obtain ⟨μ', κ', _, _, p', s', hp', hs', h'⟩ := h'
  have : ∀ i j, (f * p) i j ∈ S := fun i j => sum_mem fun k _ => mul_mem (hf _ _) (hp _ _)
  exact ⟨_, _, inferInstance, inferInstance, fromCols p 0, fromRows (fromCols (f * p) p') (fromBlocks s 0 0 s'), by simp [hp],
    by simp [this, hp', hs, hs'],
    fun ω => ⟨thick_pull (h ω).1 (h' ω).1 ((h' ω).2 ▸ t ω) f, by rw [← cut_pull, ← (h ω).2, ← (h' ω).2]⟩⟩

omit [Fintype ι] in
theorem one_mem [DecidableEq ι] (i j : ι) : (1 : Matrix ι ι Λ) i j ∈ S := by rw [one_apply]; split <;> simp

omit [Fintype ι'] in
theorem map (h : Def o S X) (hf : ∀ i j, f i j ∈ S) : Def o S fun ω => (X ω).map (act f) := by simpa using h.push bot hf
theorem sup (h : Def o S X) (h' : Def o S X') : Def o S fun ω => X ω ⊔ X' ω := by classical simpa using h.push h' one_mem
theorem inf (h : Def o S X) (h' : Def o S X') (t : ∀ ω, (o ω).Thick (X' ω)) : Def o S fun ω => X ω ⊓ X' ω := by
  classical simpa using h.pull h' t one_mem

theorem finsetSup {α : Type*} (t : Finset α) {X : α → Ω → AddSubgroup (ι → Univ Λ)} (h : ∀ a, Def o S (X a)) :
    Def o S fun ω => t.sup fun a => X a ω := by
  induction t using Finset.cons_induction with
  | empty => exact bot
  | cons a t _ ih => simpa using (h a).sup ih

omit [Fintype ι] in
theorem one (h : Def o S X) (ω : Ω) : Def (fun _ : Unit => o ω) ⊤ fun _ => X ω := by
  obtain ⟨μ, κ, i, j, p, s, -, -, h⟩ := h; exact ⟨μ, κ, i, j, p, s, by simp, by simp, fun _ => h ω⟩

end Def

/-- Conditions for definable lattices with fields `df`, `thick`. See `Cube.Space.Order.IsLat.sup`. -/
structure Order.IsLat (o : Order Λ) (X : AddSubgroup (ι → Univ Λ)) : Prop where
  df : Def (fun _ : Unit => o) ⊤ fun _ => X
  thick : o.Thick X

namespace Order.IsLat
variable {o : Order Λ} {X X' : AddSubgroup (ι → Univ Λ)} {Y : AddSubgroup (ι' → Univ Λ)} {f : Matrix ι' ι Λ}

omit [Fintype ι'] in
theorem span (h : o.Open f) : o.IsLat (o.span f) := ⟨.span (by simp), h⟩
omit [Fintype ι'] in
theorem push (h : o.IsLat X) (h' : o.IsLat Y) (f : Matrix ι' ι Λ) : o.IsLat (X.map (act f) ⊔ Y) :=
  ⟨h.df.push h'.df (by simp), h'.thick.mono le_sup_right⟩
theorem pull (h : o.IsLat X) (h' : o.IsLat Y) (hf : ∃ z ∈ o.Z, ∀ i j, z * f i j ∈ o.O) : o.IsLat (X ⊓ Y.comap (act f)) :=
  ⟨h.df.pull h'.df (fun _ => h'.thick) (by simp), h.thick.inf (h'.thick.comap hf)⟩
theorem sup (h : o.IsLat X) (h' : o.IsLat X') : o.IsLat (X ⊔ X') := ⟨h.df.sup h'.df, h'.thick.mono le_sup_right⟩
theorem inf (h : o.IsLat X) (h' : o.IsLat X') : o.IsLat (X ⊓ X') := ⟨h.df.inf h'.df fun _ => h'.thick, h.thick.inf h'.thick⟩

theorem isLat_directSum (h : o.IsLat X) (h' : o.IsLat Y) : o.IsLat (directSumSubgroup X Y) := by
  classical
  refine ⟨?_, h.thick.thick_directSum h'.thick⟩
  convert (h.df.map (f := fromRows (1 : Matrix ι ι Λ) (0 : Matrix ι' ι Λ)) (by simp)).sup
    (h'.df.map (f := fromRows (0 : Matrix ι ι' Λ) (1 : Matrix ι' ι' Λ)) (by simp))
  ext x; simp only [mem_directSumSubgroup, AddSubgroup.mem_sup, AddSubgroup.mem_map]; constructor
  · exact fun h => ⟨_, ⟨_, h.1, rfl⟩, _, ⟨_, h.2, rfl⟩, by ext (i | i) <;> simp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; simpa [Function.comp_def] using ⟨hx, hy⟩

omit [Fintype ι] in
theorem form (h : o.IsLat X) : ∃ (μ κ : Type) (_ : Fintype μ) (_ : Fintype κ) (p : Matrix ι κ Λ) (s : Matrix μ κ Λ),
    o.Open (fromRows p s) ∧ X = o.cut p s := by
  obtain ⟨μ, κ, i, j, p, s, -, -, g⟩ := h.df
  have e : X = _ := (g ()).2
  exact ⟨μ, κ, i, j, p, s, open_rows.2 ⟨e ▸ h.thick, (g ()).1⟩, e⟩

end Order.IsLat

/-- Structure for definable lattices with fields including `fn`, `right`, `perm`, `shear`. See `Cube.Space.Measure.split`. -/
structure Measure (o : Order Λ) where
  /-- Field of `Measure` used by `Cube.Space.Measure.split`, `Cube.Space.Measure.vol_cut`. -/
  fn ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] : Matrix ι κ Λ → ℝ
  right {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ Λ) (a : Matrix κ κ' Λ) :
    (∀ i j, a i j ∈ o.O) → o.Open m → o.Open (m * a) → fn (m * a) ≤ fn m
  perm {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (m : Matrix ι κ Λ) (e : ι' ≃ ι) :
    o.Open m → o.Open (m.submatrix e id) → fn (m.submatrix e id) ≤ fn m
  shear {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ] (m : Matrix ι κ Λ) (n : Matrix μ κ Λ) (b : Matrix ι μ Λ) :
    o.Open (fromRows m n) → o.Open (fromRows (m + b * n) n) → fn (fromRows (m + b * n) n) ≤ fn (fromRows m n)
  tri {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ Λ) (x : Matrix ι κ' Λ)
    (b : Matrix ι' κ' Λ) : o.Open a → o.Open b → o.Open (fromBlocks a x 0 b) → fn a + fn b ≤ fn (fromBlocks a x 0 b)
  add {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ Λ) (b : Matrix ι' κ' Λ) :
    o.Open a → o.Open b → fn (fromBlocks a 0 0 b) = fn a + fn b

namespace Measure
variable {o : Order Λ} (v : Measure o) {p m : Matrix ι κ Λ} {s : Matrix μ κ Λ} {s' : Matrix μ' κ' Λ}

theorem congr {m' : Matrix ι' κ' Λ} (h : o.Open m) (e : ι' ≃ ι) (e' : κ' ≃ κ) (he : ∀ i k, m' i k = m (e i) (e' k)) :
    o.Open m' ∧ v.fn m' = v.fn m := by
  classical
  have key {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {m : Matrix ι κ Λ} (h : o.Open m)
      (e : ι' ≃ ι) (e' : κ' ≃ κ) : v.fn (m.submatrix e e') ≤ v.fn m := by
    have h1 := v.perm m e h (h.reindex e (.refl _))
    have h2 := v.right (m.submatrix e id) ((1 : Matrix κ κ Λ).submatrix id e') (fun i j => Def.one_mem i (e' j)) (h.reindex e (.refl _))
    rw [show m.submatrix e id * (1 : Matrix κ κ Λ).submatrix id e' = m.submatrix e e' by ext; simp [mul_apply, one_apply]] at h2
    exact (h2 (h.reindex e e')).trans h1
  obtain rfl : m' = m.submatrix e e' := Matrix.ext he
  exact ⟨h.reindex e e', (key h e e').antisymm (by simpa using key (h.reindex e e') e.symm e'.symm)⟩

theorem split {a : Matrix ι κ Λ} {b : Matrix ι' κ' Λ} {x : Matrix ι κ' Λ} (ha : o.Open a) (hb : o.Open b)
    (h : o.Open (fromBlocks a x 0 b)) (u : Matrix κ κ' Λ) (w : Matrix ι ι' Λ) (hu : ∀ i j, u i j ∈ o.O) (e : x = a * u + w * b) :
    v.fn (fromBlocks a x 0 b) = v.fn a + v.fn b := by
  classical
  refine le_antisymm ?_ (v.tri a x b ha hb h)
  have o1 : o.Open (fromBlocks a (a * u) 0 b) :=
    .of_mul (a := fromBlocks (1 : Matrix κ κ Λ) (-u) 0 1) (by simp [Def.one_mem, hu]) (by simpa [fromBlocks_multiply] using ha.diag hb)
  have h1 := v.right (fromBlocks a 0 0 b) (fromBlocks (1 : Matrix κ κ Λ) u 0 1) (by simp [Def.one_mem, hu]) (ha.diag hb)
  have h2 := v.shear (fromCols a (a * u)) (fromCols 0 b) w
  rw [show fromCols a (a * u) + w * fromCols 0 b = fromCols a x by ext i (k | k) <;> simp [e, mul_apply]] at h2
  simp only [fromRows_fromCols_eq_fromBlocks] at h2
  simp [fromBlocks_multiply, v.add a b ha hb] at h1
  exact (h2 o1 h).trans (h1 o1)

theorem form_mono {p' : Matrix ι κ' Λ} (h : o.Open (fromRows p s)) (h' : o.Open (fromRows p' s')) (l : o.cut p s ≤ o.cut p' s') :
    v.fn (fromRows p s) - v.fn s ≤ v.fn (fromRows p' s') - v.fn s' := by
  obtain ⟨x, hx, e, g⟩ := o.generic s
  obtain ⟨y, hy, e1, e2⟩ := mem_cut.1 (l (mem_cut.2 ⟨x, hx, e, rfl⟩))
  obtain ⟨a, b, ha, e⟩ := g (fromRows p 0) (fromRows p' s') y hy (by simp [e1, e2])
  have o3 : o.Open (fromBlocks (fromRows p' s') (fromRows p 0) 0 s) := (Thick.thick_directSum h' (open_rows.1 h).2).mono fun y hy => by
    obtain ⟨x, h, e⟩ := mem_span.1 hy.1; obtain ⟨x', h'⟩ := mem_cut.1 hy.2
    exact mem_span.2 ⟨Sum.elim x x', by simp [h, h'], by rw [act_fromBlocks, Sum.elim_comp_inl, e]; simp [h']⟩
  obtain ⟨o4, e4⟩ := v.congr (m' := fromBlocks (fromRows p s) (fromRows p' 0) 0 s') o3
    ((Equiv.sumAssoc ..).trans <| ((Equiv.refl _).sumCongr (.sumComm ..)).trans (Equiv.sumAssoc ..).symm) (.sumComm ..)
    (by rintro ((i | i) | i) (k | k) <;> rfl)
  linarith [v.split h' (open_rows.1 h).2.open o3 a b ha e, v.tri _ _ _ h (open_rows.1 h').2.open o4]

/-- Construction for definable lattices used in `Cube.Space.Measure.vol_cut`, `Cube.Space.Measure.vol_mono`. -/
def vol (X : AddSubgroup (ι → Univ Λ)) : ℝ :=
  sSup {r | ∃ (μ κ : Type) (_ : Fintype μ) (_ : Fintype κ) (p : Matrix ι κ Λ) (s : Matrix μ κ Λ),
    o.Open (fromRows p s) ∧ X = o.cut p s ∧ r = v.fn (fromRows p s) - v.fn s}

theorem vol_cut (h : o.Open (fromRows p s)) : v.vol (o.cut p s) = v.fn (fromRows p s) - v.fn s := by
  unfold vol; apply IsGreatest.csSup_eq; constructor
  · exact ⟨μ, κ, inferInstance, inferInstance, p, s, h, rfl, rfl⟩
  · rintro _ ⟨μ', κ', _, _, p', s', h', e, rfl⟩; exact v.form_mono h' h e.ge

variable {X X' : AddSubgroup (ι → Univ Λ)} {Y : AddSubgroup (ι' → Univ Λ)}

theorem vol_mono (hX : o.IsLat X) (hY : o.IsLat X') (l : X ≤ X') : v.vol X ≤ v.vol X' := by
  obtain ⟨μ, κ, _, _, p, s, h, rfl⟩ := hX.form; obtain ⟨μ', κ', _, _, p', s', h', rfl⟩ := hY.form
  rw [v.vol_cut h, v.vol_cut h']; exact v.form_mono h h' l

omit [Fintype ι'] [Fintype μ] [Fintype μ'] in
theorem _root_.GaussianFoundations.Cube.Space.Order.open_push {p' : Matrix ι' κ' Λ} (h : o.Thick (o.cut s p)) (h' : o.Open (fromRows p' s'))
    (f : Matrix ι' ι Λ) : o.Open (fromRows (fromCols (f * p) p') (fromBlocks s 0 0 s')) :=
  open_rows.2 ⟨(open_rows.1 h').1.mono (by rw [← cut_push]; exact le_sup_right), thick_push h (open_rows.1 h').2 f⟩

theorem vol_exact (hX : o.IsLat X) (hY : o.IsLat Y) (f : Matrix ι' ι Λ) (t : o.Thick (X ⊓ Y.comap (act f))) :
    v.vol (X.map (act f) ⊔ Y) + v.vol (X ⊓ Y.comap (act f)) = v.vol X + v.vol Y := by
  obtain ⟨μ, κ, _, _, p, s, h, rfl⟩ := hX.form; obtain ⟨μ', κ', _, _, p', s', h', rfl⟩ := hY.form
  have g := open_rows.1 h; have g' := open_rows.1 h'
  rw [cut_pull] at t
  have o1 := open_rows.2 ⟨t, thick_pull g.2 g'.2 g'.1 f⟩
  rw [cut_push, cut_pull, v.vol_cut h, v.vol_cut h', v.vol_cut o1, v.vol_cut (open_push g.2 h' f), v.add _ _ g.2.open g'.2.open]
  obtain ⟨o2, e⟩ := v.congr (m' := fromBlocks (fromRows p' s') (fromRows (f * p) 0) 0 (fromRows p s)) o1
    ⟨Sum.elim (Sum.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inr)) (Sum.elim .inl (.inr ∘ .inr ∘ .inl)),
      Sum.elim (.inr ∘ .inl) (Sum.elim (.inl ∘ .inl) (Sum.elim (.inr ∘ .inr) (.inl ∘ .inr))),
      by rintro ((_ | _) | _ | _) <;> rfl, by rintro (_ | _ | _ | _) <;> rfl⟩ (.sumComm ..)
    (by rintro ((_ | _) | _ | _) (k | k) <;> rfl)
  linarith [v.split h' h o2 0 (fromBlocks f 0 0 0) (by simp) (by simp [fromBlocks_mul_fromRows])]

theorem vol_modular (h : o.IsLat X) (h' : o.IsLat X') : v.vol (X ⊔ X') + v.vol (X ⊓ X') = v.vol X + v.vol X' := by
  classical simpa using v.vol_exact h h' 1 (by simpa using (h.inf h').thick)

theorem vol_directSum_eq_add (hX : o.IsLat X) (hY : o.IsLat Y) : v.vol (directSumSubgroup X Y) = v.vol X + v.vol Y := by
  obtain ⟨μ, κ, _, _, p, s, h, rfl⟩ := hX.form; obtain ⟨μ', κ', _, _, p', s', h', rfl⟩ := hY.form
  obtain ⟨o1, e⟩ := v.congr (m' := fromRows (fromBlocks p 0 0 p') (fromBlocks s 0 0 s')) (h.diag h') (.sumSumSumComm ..) (.refl _)
    (by rintro ((_ | _) | _ | _) (k | k) <;> rfl)
  rw [directSum_cut_eq_cut_fromBlocks, v.vol_cut h, v.vol_cut h', v.vol_cut o1, e, v.add _ _ h h', v.add _ _ (open_rows.1 h).2.open (open_rows.1 h').2.open]
  ring

theorem vol_span (h : o.Open m) : v.vol (o.span m) = v.fn m := by
  classical
  obtain ⟨o1, e⟩ := v.congr (m' := fromRows m (0 : Matrix Empty κ Λ)) h (.sumEmpty ..) (.refl _) (by simp)
  have z {κ κ' : Type} [Fintype κ] [Fintype κ'] : v.fn (0 : Matrix Empty κ' Λ) ≤ v.fn (0 : Matrix Empty κ Λ) := by
    simpa using v.right (0 : Matrix Empty κ Λ) (0 : Matrix κ κ' Λ) (by simp) open_empty (by simpa using open_empty)
  have a := v.add (0 : Matrix Empty κ Λ) (0 : Matrix Empty κ Λ) open_empty open_empty
  rw [(v.congr (m := (0 : Matrix Empty (κ ⊕ κ) Λ)) open_empty (.sumEmpty ..) (.refl _) (by simp)).2] at a
  rw [span, v.vol_cut o1, e]; linarith [@z κ (κ ⊕ κ) _ _, @z (κ ⊕ κ) κ _ _]

end Measure
end GaussianFoundations.Cube.Space
