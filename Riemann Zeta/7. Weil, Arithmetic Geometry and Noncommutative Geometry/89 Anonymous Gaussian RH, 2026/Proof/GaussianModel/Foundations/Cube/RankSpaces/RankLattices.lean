import GaussianModel.Foundations.Cube.RankSpaces.DefinableLattices
import GaussianModel.Foundations.LinearAlgebra.Lattice

noncomputable section
namespace GaussianFoundations.Cube.Space
open Matrix Space.Order

theorem exists_quotient {β : Type} [Lattice β] [BoundedOrder β] (r : β → ℝ) (h0 : r ⊥ = 0) (hm : Monotone r)
    (hr : ∀ a b, r (a ⊔ b) + r (a ⊓ b) = r a + r b) :
    ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : RankLattice α) (φ : SupBotHom β α), ∀ a, rk (φ a) = r a := by
  let le (a b : β) := r (a ⊔ b) ≤ r b
  have of_le {a b} (h : a ≤ b) : le a b := hm (by order)
  have rle {a b} (h : le a b) : r a ≤ r b := (hm le_sup_left).trans h
  have sub {a b c d : β} (h : c ≤ a ⊔ b) (h' : d ≤ a ⊓ b) : r c + r d ≤ r a + r b := by linarith [hm h, hm h', hr a b]
  have tr {a b c} (h : le a b) (h' : le b c) : le a c := by
    have := @sub (a ⊔ b) (b ⊔ c) (a ⊔ c) b (by order) (by order); simp only [le] at *; linarith
  have sl {a b c} (h : le a c) (h' : le b c) : le (a ⊔ b) c := by
    have := @sub (a ⊔ c) (b ⊔ c) (a ⊔ b ⊔ c) c (by order) (by order); simp only [le] at *; linarith
  have li {a b c} (h : le a b) (h' : le a c) : le a (b ⊓ c) := by
    have := hr (a ⊓ b) (a ⊓ c); rw [← inf_inf_distrib_left] at this
    simp only [le] at *; linarith [hr a b, hr a c, hr a (b ⊓ c), hm (show a ⊓ b ⊔ a ⊓ c ≤ a by order)]
  let s : Setoid β := ⟨fun a b => le a b ∧ le b a, fun _ => ⟨of_le le_rfl, of_le le_rfl⟩, .symm, fun h h' => ⟨tr h.1 h'.1, tr h'.2 h.2⟩⟩
  have out a : le (Quotient.mk s a).out a ∧ le a (Quotient.mk s a).out := Quotient.mk_out (s := s) a
  have rout a : r (Quotient.mk s a).out = r a := (rle (out a).1).antisymm (rle (out a).2)
  let L : Lattice (Quotient s) :=
    { le x y := le x.out y.out
      lt x y := le x.out y.out ∧ ¬ le y.out x.out
      le_refl _ := of_le le_rfl
      le_trans _ _ _ := tr
      le_antisymm _ _ h h' := Quotient.out_equiv_out.1 ⟨h, h'⟩
      sup x y := ⟦x.out ⊔ y.out⟧
      inf x y := ⟦x.out ⊓ y.out⟧
      le_sup_left _ _ := tr (of_le le_sup_left) (out _).2
      le_sup_right _ _ := tr (of_le le_sup_right) (out _).2
      sup_le _ _ _ h h' := tr (out _).1 (sl h h')
      inf_le_left _ _ := tr (out _).1 (of_le inf_le_left)
      inf_le_right _ _ := tr (out _).1 (of_le inf_le_right)
      le_inf _ _ _ h h' := tr (li h h') (out _).2 }
  let _ : LE (Quotient s) := L.toLE
  let B : BoundedOrder (Quotient s) :=
    { top := ⟦⊤⟧, bot := ⟦⊥⟧, le_top _ := tr (of_le le_top) (out _).2, bot_le _ := tr (out _).1 (of_le bot_le) }
  refine ⟨Quotient s, L, B, ⟨fun x => r x.out, (rout _).trans h0, fun x y => ?_, fun x y h => ?_⟩,
    ⟨⟨Quotient.mk s, fun a b => Quotient.sound ⟨?_, ?_⟩⟩, rfl⟩, rout⟩
  · exact (congrArg₂ (· + ·) (rout _) (rout _)).trans (hr ..)
  · have h1 : r (x.out ⊔ y.out) ≤ r y.out := h.1
    have h2 : ¬ r (y.out ⊔ x.out) ≤ r x.out := h.2
    rw [sup_comm] at h2; exact (not_le.1 h2).trans_le h1
  · exact sl (tr (out a).2 (of_le le_sup_left)) (tr (out b).2 (of_le le_sup_right))
  · exact sl (tr (out a).1 (of_le le_sup_left)) (tr (out b).1 (of_le le_sup_right))

variable {Λ : Type} [Ring Λ]

theorem exists_rankLattice (O : Subring Λ) (r : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι κ Λ → ℝ)
    (left : ∀ {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (f : Matrix ι' ι Λ) (m : Matrix ι κ Λ), r (f * m) ≤ r m)
    (right : ∀ {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ Λ) (a : Matrix κ κ' Λ),
      (∀ i j, a i j ∈ O) → r (m * a) ≤ r m)
    (tri : ∀ {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ Λ) (x : Matrix ι κ' Λ)
      (b : Matrix ι' κ' Λ), r a + r b ≤ r (fromBlocks a x 0 b))
    (add : ∀ {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ Λ) (b : Matrix ι' κ' Λ),
      r (fromBlocks a 0 0 b) = r a + r b) {τ : Type} [Fintype τ] (t : τ → Λ) :
    ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : RankLattice α) (φ : Λ → α), ∀ (κ : Type) [Fintype κ] (m : κ → Λ),
      (∀ k, ∃ j, ∃ a ∈ O, m k = t j * a) → rk (Finset.univ.sup fun k => φ (m k)) = r (.of fun (_ : Unit) k => m k) := by
  classical
  let o : Order Λ := ⟨O, O.toSubmonoid ⊓ Submonoid.center Λ, fun _ h => h.1, fun _ h x => (Submonoid.mem_center_iff.1 h.2 x).symm⟩
  have th {ι : Type} (X : AddSubgroup (ι → Univ Λ)) : o.Thick X :=
    ⟨0, ⟨O.zero_mem, Submonoid.mem_center_iff.2 (by simp)⟩, by simp⟩
  let v : Measure o :=
    { fn := r
      right m a h _ _ := right m a h
      perm {ι _ _} _ _ _ m e _ _ := by
        convert left ((1 : Matrix ι ι Λ).submatrix e id) m; ext; simp [mul_apply, one_apply]
      shear {ι μ _} _ _ _ m n b _ _ := by
        simpa [fromBlocks_mul_fromRows] using left (fromBlocks (1 : Matrix ι ι Λ) b 0 (1 : Matrix μ μ Λ)) (fromRows m n)
      tri a x b _ _ _ := tri a x b
      add a b _ _ := add a b }
  let row {κ : Type} [Fintype κ] (m : κ → Λ) := o.span (.of fun (_ : Unit) k => m k)
  have lat {κ : Type} [Fintype κ] (m : κ → Λ) : o.IsLat (row m) := .span (th _)
  have rle {κ : Type} [Fintype κ] (m : κ → Λ) k a (h : a ∈ O) : row (fun _ : Unit => m k * a) ≤ row m := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_span.1 hy
    refine mem_span.2 ⟨Pi.single k (a • x ()), fun j => ?_, by ext; simp [act_apply, Pi.single_apply, mul_smul]⟩
    rw [Pi.single_apply]; split; exacts [o.smul_mem h (hx _), zero_mem _]
  let β : Sublattice (AddSubgroup (Unit → Univ Λ)) := ⟨{X | o.IsLat X ∧ X ≤ row t},
    fun _ h _ h' => ⟨h.1.sup h'.1, sup_le h.2 h'.2⟩, fun _ h _ h' => ⟨h.1.inf h'.1, inf_le_left.trans h.2⟩⟩
  let _ : BoundedOrder β :=
    { top := ⟨row t, lat t, le_rfl⟩, bot := ⟨⊥, ⟨.bot, th _⟩, bot_le⟩, le_top X := X.2.2, bot_le X := bot_le (a := X.1) }
  have h0 : v.vol (⊥ : AddSubgroup (Unit → Univ Λ)) = 0 := by
    rw [show ⊥ = o.span (0 : Matrix Unit Empty Λ) by ext; simp [mem_span, eq_comm], v.vol_span (th _)]
    have z {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] : r (0 : Matrix ι' κ' Λ) ≤ r (0 : Matrix ι κ Λ) := by
      simpa using (left (0 : Matrix ι' ι Λ) _).trans (right (0 : Matrix ι κ Λ) (0 : Matrix κ κ' Λ) (by simp))
    have := add (0 : Matrix Unit Empty Λ) (0 : Matrix Unit Empty Λ)
    rw [fromBlocks_zero, z.antisymm (z (ι' := Unit) (κ' := Empty))] at this
    change r _ = 0; linarith
  obtain ⟨α, i1, i2, i3, φ, hφ⟩ := exists_quotient (fun X : β => v.vol X.1) h0 (fun X Y h => v.vol_mono X.2.1 Y.2.1 h)
    fun X Y => v.vol_modular X.2.1 Y.2.1
  let ψ (x : Λ) : β := ⟨row (fun _ : Unit => x) ⊓ row t, (lat _).inf (lat _), inf_le_right⟩
  refine ⟨α, i1, i2, i3, fun x => φ (ψ x), fun κ _ m hm => ?_⟩
  have e k : (ψ (m k)).1 = row fun _ : Unit => m k := inf_eq_left.2 <| by obtain ⟨j, a, h, e⟩ := hm k; exact e ▸ rle t j a h
  refine ((congrArg rk (map_finset_sup φ .univ fun k => ψ (m k)).symm).trans (hφ _)).trans (.trans ?_ (v.vol_span (th _)))
  rw [Finset.apply_sup_eq_sup_comp (fun X : β => X.1) (fun _ _ => rfl) rfl]; simp only [Function.comp_def, e]
  congr 1
  refine le_antisymm (Finset.sup_le fun k _ => by simpa using rle m k 1 O.one_mem) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_span.1 hy
  rw [show act _ x = ∑ k, fun _ : Unit => m k • x k by ext; simp [act_apply]]
  exact sum_mem fun k h => Finset.le_sup (f := fun k => row fun _ : Unit => m k) h
    (mem_span.2 ⟨fun _ => x k, fun _ => hx k, by ext; simp [act_apply]⟩)

end GaussianFoundations.Cube.Space
